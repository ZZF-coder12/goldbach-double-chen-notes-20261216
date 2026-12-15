import SwitchSlice
import SwitchedRow
import PaymentValue
import BoxCells
import BoxBounds

namespace JointChen.Switch
open Finset DoubleChen.PrimeSieve
noncomputable section
open scoped Classical

def location {j : ℕ} (x : Fin j → ℕ) : Fin j → ℕ := fun i => cell (x i)

def selected {j : ℕ} (N : ℕ) (b : Bool) (a : Fin j → ℕ) :=
  (baseAt (tuples N a) productValue N b).filter fun x =>
    ∀ q : ℕ, q.Prime → 5 ≤ q → q < cut N → ¬q ∣ testAt N b (productValue x)

def boxMass {j : ℕ} (N : ℕ) (b : Bool) (a : Fin j → ℕ) :=
  ∑ x ∈ selected N b a, productWeight x

variable {N p k : ℕ} {b : Bool}

theorem location_ok (hn : 12 ≤ N) (ha : N%6=0 ∨ N%6=4)
    (hp : p ∈ slice N b (k+1)) {x : Fin (k+1) → ℕ}
    (hx : x ∈ orders (k+1) (side N b p)) :
    location x ∈ cells N (k+1) ∧ x ∈ selected N b (location x) := by
  have h := factor_slice ha hp hx
  have he : (∏ i,x i) = side N b p := value_orders (slice_square hp) hx
  obtain ⟨hl,hu⟩ := side_interval (slice_band hp) b
  have hl' : (N:ℝ) ≤ 3*(side N b p:ℝ) := by exact_mod_cast hl
  have hu' : 3*(side N b p:ℝ) ≤ 2*(N:ℝ)+6 := by exact_mod_cast hu
  have ho : x ∈ tuples N (location x) :=
    Fintype.mem_piFinset.mpr fun i => cell_mem (h i).1 (h i).2
  obtain ⟨_,hup,_,h₅⟩ := band_data (slice_band hp)
  constructor
  · apply cells_of_tuple (Nat.succ_pos k) (fun i => (h i).1) (fun i => (h i).2) _ _ hn
    · rw [he]
      linarith only [hl']
    · rw [he]
      linarith only [hu']
  · change productValue x = side N b p at he
    rw [selected,mem_filter,baseAt,mem_filter,he]
    exact ⟨⟨ho,key_side (by omega : p≤N) h₅ b⟩,sifted_test hn ha (slice_band hp) b⟩

theorem box_charge (hn : 12 ≤ N) (hlog : 1001 * Real.log 4 ≤ Real.log N)
    (hr : 1 ≤ first N) (ha : N%6=0 ∨ N%6=4) (b : Bool) (k : ℕ) :
    ((k+1).factorial:ℝ) * logMass (slice N b (k+1)) ≤
      ∑ a ∈ cells N (k+1), payment a * boxMass N b a := by
  unfold boxMass
  simp only [mul_sum]
  apply tuple_charge _ (side N b) (k+1) _ _ (fun a x => payment a * productWeight x)
    location (side_inj N b _) (fun _ hp => (mem_filter.mp hp).2) (fun _ hp => slice_square hp)
  · exact fun a _ x _ => mul_nonneg (payment_nn a) (weight_nonneg x)
  intro p hp x hx
  obtain ⟨hc,hs⟩ := location_ok hn ha hp hx
  refine ⟨hc,hs,?_⟩
  have hu := (band_data (slice_band hp)).2.1
  have hm := (side_interval (slice_band hp) b).1
  have he := value_orders (slice_square hp) hx
  have hN : N ≤ 4 * productValue x := by rw [he]; omega
  have hf := factor_slice ha hp hx
  exact (log_comparison hlog (band_data (slice_band hp)).2.2.1 (by omega) hN).trans
    (payment_log (a:=location x) (fun i => hr.trans ((mem_cells.mp hc).1 i).1)
      (fun i => cell_lo (hf i).1.one_lt))

end
end JointChen.Switch

import SwitchedRoots
import Seven
import TupleCount

namespace JointChen.Switch
open Finset DoubleChen DoubleChen.PrimeSieve
noncomputable section
open scoped Classical

def slice (N : ℕ) (b : Bool) (j : ℕ) :=
  (bandSet N ∩ cleanRough N).filter fun p => (side N b p).primeFactors.card = j

variable {N p j : ℕ} {b : Bool}

theorem slice_band (hp : p ∈ slice N b j) : p ∈ bandSet N :=
  (mem_inter.mp (mem_filter.mp hp).1).1

theorem slice_square (hp : p ∈ slice N b j) : Squarefree (side N b p) := by
  obtain ⟨_,h₁,h₂,_⟩ := mem_filter.mp (mem_inter.mp (mem_filter.mp hp).1).2
  cases b
  · exact h₂
  · exact h₁

theorem side_inj (N : ℕ) (b : Bool) (j : ℕ) : Set.InjOn (side N b) (slice N b j) := by
  intro p hp q hq he
  have hu := (band_data (slice_band hp)).2.1
  have hv := (band_data (slice_band hq)).2.1
  cases b <;> simp only [side,Bool.false_eq_true,↓reduceIte] at he <;> omega

theorem side_interval (h : p ∈ bandSet N) (b : Bool) :
    N ≤ 3*side N b p ∧ 3*side N b p ≤ 2*N+6 := by
  obtain ⟨hl,hu,_,_⟩ := band_data h
  cases b <;> simp only [side,Bool.false_eq_true,↓reduceIte] <;> omega

theorem factor_slice (ha : N%6=0 ∨ N%6=4) (hp : p ∈ slice N b j)
    {x : Fin j → ℕ} (hx : x ∈ orders j (side N b p)) (i : Fin j) :
    (x i).Prime ∧ cut N ≤ x i := by
  obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp (coord_orders hx i)
  exact ⟨hq,le_of_not_gt fun h => (band_side ha (slice_band hp) b _ hq hd).not_ge
    (below_cut_iff.mp h)⟩

theorem sifted_test (hn : 12≤N) (ha : N%6=0 ∨ N%6=4) (hp : p ∈ bandSet N)
    (b : Bool) : ∀ q : ℕ, q.Prime → 5 ≤ q → q < cut N → ¬q ∣ testAt N b (side N b p) := by
  obtain ⟨hl,hu,hpr,_⟩ := band_data hp
  have hbig : N < p^12 := by
    have h3 : N < 3*p := by omega
    have h4 : 3≤p := by omega
    have hsq : 3*p ≤ p^2 := by rw [pow_two]; exact Nat.mul_le_mul_right p h4
    exact h3.trans_le (hsq.trans (Nat.pow_le_pow_right hpr.pos (by decide : 2≤12)))
  intro q hq _ hcut hd
  rw [test_side (by omega : p ≤ N) b] at hd
  have hsmall := below_cut_iff.mp hcut
  rcases hq.dvd_mul.mp hd with h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hq hpr).mp h
    exact hbig.not_ge (eq ▸ hsmall)
  · have H : q ∣ side N (!b) p := by cases b <;> exact h
    exact (band_side ha hp (!b) q hq H).not_ge hsmall

end
end JointChen.Switch

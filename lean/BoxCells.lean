import BoxInterval
import DoubleChenBetaScale

namespace JointChen.Switch
open Finset Filter DoubleChen.PrimeSieve
noncomputable section
open scoped Classical

private theorem exists_cell (m : ℕ) : ∃ n : ℕ, (m:ℝ) ≤ ratio^(n+1) := by
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (m:ℝ) one_lt_ratio
  exact ⟨n, h.le.trans (pow_le_pow_right₀ one_lt_ratio.le (Nat.le_succ _))⟩

def cell (m : ℕ) := Nat.find (exists_cell m)
def first (N : ℕ) := cell (cut N)
def cap (N : ℕ) := 12 * (first N+1)

variable {N m n j : ℕ}

theorem cell_hi (m : ℕ) : (m:ℝ) ≤ ratio^(cell m+1) := Nat.find_spec (exists_cell m)

theorem cell_lo (hm : 1 < m) : ratio^(cell m) < (m:ℝ) := by
  rcases he : cell m with _|b
  · rw [pow_zero]
    exact_mod_cast hm
  · exact lt_of_not_ge fun h => by
      have h' : cell m ≤ b := Nat.find_min' (exists_cell m) h
      omega

theorem cell_mono (h : m ≤ n) : cell m ≤ cell n :=
  Nat.find_min' (exists_cell m) (show (m:ℝ) ≤ ratio^(cell n+1) from
    (Nat.cast_le.mpr h).trans (cell_hi n))

theorem first_ge (k : ℕ) : ∀ᶠ N : ℕ in atTop, k ≤ first N := by
  filter_upwards [cut_ge_eventually (⌊ratio^k⌋₊+1)] with N hn
  have h : ratio^k < (cut N : ℝ) := (Nat.lt_floor_add_one _).trans_le (by
    exact_mod_cast hn)
  exact Nat.le_of_not_lt fun hl => (h.trans_le (cell_hi (cut N))).not_ge
    (pow_le_pow_right₀ one_lt_ratio.le hl)

theorem size_cap (N : ℕ) : (N:ℝ) < ratio^(cap N) := by
  have h : N < cut N ^ 12 :=
    lt_of_not_ge fun h => (lt_irrefl _ (below_cut_iff.mpr h))
  have h' : (N:ℝ) < (cut N:ℝ)^12 := by exact_mod_cast h
  rw [cap,Nat.mul_comm,pow_mul]
  exact h'.trans_le (pow_le_pow_left₀ (Nat.cast_nonneg _) (cell_hi (cut N)) _)

def cells (N j : ℕ) : Finset (Fin j → ℕ) :=
  (Fintype.piFinset (fun _ : Fin j => Icc (first N) (cap N))).filter fun a =>
    ratio^(∑ i,a i) < 2*(N:ℝ)/3+3 ∧ (N:ℝ)/3-2 ≤ ratio^((∑ i,a i)+j)

variable {a : Fin j → ℕ}

theorem mem_cells :
    a ∈ cells N j ↔ (∀ i, first N ≤ a i ∧ a i ≤ cap N) ∧
      ratio^(∑ i,a i) < 2*(N:ℝ)/3+3 ∧ (N:ℝ)/3-2 ≤ ratio^((∑ i,a i)+j) := by
  simp only [cells,mem_filter,Fintype.mem_piFinset,mem_Icc]

theorem coordinate_le_sum (a : Fin j → ℕ) (i : Fin j) : a i ≤ ∑ h,a h :=
  single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem cells_sum_bound (hn : 12≤N) (ha : a ∈ cells N j) : ∑ i,a i < cap N := by
  have hn' : (12:ℝ) ≤ N := by exact_mod_cast hn
  have h : ratio^(∑ i,a i) < N := by linarith only [hn',(mem_cells.mp ha).2.1]
  exact lt_of_not_ge fun h' => (h.trans (size_cap _)).not_ge
    (pow_le_pow_right₀ one_lt_ratio.le h')

theorem cells_sum_approx (hn : 12≤N) (hr : 360 ≤ first N) (ha : a ∈ cells N j) :
    30*∑ i,a i < 361*first N := by
  have h := cells_sum_bound hn ha
  unfold cap at h
  omega

theorem cells_product_bound (hn : 12≤N) (ha : a ∈ cells N j) :
    ratio^(∑ i,a i) ≤ (N:ℝ) ∧ ∀ i, ratio^(a i+1) ≤ (N:ℝ) := by
  have H := (mem_cells.mp ha).2.1
  have hn' : (12:ℝ) ≤ N := by exact_mod_cast hn
  constructor
  · linarith only [hn',H]
  intro i
  rw [pow_succ]
  have h := (pow_le_pow_right₀ one_lt_ratio.le (coordinate_le_sum a i)).trans H.le
  change ratio ^ a i * (1001/1000) ≤ _
  linarith only [h,hn']

theorem cell_mem {p : ℕ} (hp : p.Prime) (h : cut N ≤ p) :
    p ∈ primesAt (cut N) (cell p) :=
  mem_primesAt.mpr ⟨hp,h,cell_lo hp.one_lt,cell_hi p⟩

theorem cells_of_tuple (hj : 0<j) {x : Fin j → ℕ}
    (hp : ∀ i, (x i).Prime) (hs : ∀ i, cut N ≤ x i)
    (hl : (N:ℝ)/3 - 2 ≤ ((∏ i,x i : ℕ):ℝ))
    (hu : ((∏ i,x i : ℕ):ℝ) ≤ 2*(N:ℝ)/3+3)
    (hn : 12 ≤ N) : (fun i => cell (x i)) ∈ cells N j := by
  let a := fun i => cell (x i)
  have h1 : ratio^(∑ i,a i) < 2*(N:ℝ)/3+3 := by
    apply lt_of_lt_of_le _ hu
    rw [←prod_pow_eq_pow_sum,Nat.cast_prod]
    haveI : Nonempty (Fin j) := ⟨⟨0,hj⟩⟩
    exact prod_lt_prod_of_nonempty₀ (fun _ _ => pow_pos ratio_pos _)
      (fun i _ => cell_lo (hp i).one_lt) univ_nonempty
  have h2 : (N:ℝ)/3-2 ≤ ratio^((∑ i,a i)+j) := by
    apply hl.trans
    have he : (∑ i : Fin j, (a i+1)) = (∑ i,a i)+j := by simp [sum_add_distrib]
    rw [←he,←prod_pow_eq_pow_sum,Nat.cast_prod]
    exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => cell_hi (x i))
  have hh : ∑ i,a i < cap N := by
    have hn' : (12:ℝ) ≤ N := by exact_mod_cast hn
    have h : ratio^(∑ i,a i) < N := by linarith only [hn',h1]
    exact lt_of_not_ge fun h' => (h.trans (size_cap _)).not_ge
      (pow_le_pow_right₀ one_lt_ratio.le h')
  exact mem_cells.mpr ⟨fun i => ⟨cell_mono (hs i),(coordinate_le_sum a i).trans hh.le⟩,h1,h2⟩

end
end JointChen.Switch

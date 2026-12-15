import BoxCells
import Mathlib.Algebra.Ring.GeomSum

namespace JointChen.Switch
open Finset
noncomputable section
open scoped Classical

variable {N j k : ℕ}

theorem geom_strip (hn : 20000 ≤ N) (hj : j ≤ 11) (S : Finset ℕ)
    (hh : ∀ t ∈ S, ratio^t < 2*(N:ℝ)/3+3 ∧ (N:ℝ)/3-2 ≤ ratio^(t+j)) :
    (∑ t ∈ S, (1/1000:ℝ)*ratio^t) ≤ (1014/1000)*((N:ℝ)/3) := by
  by_cases hS : S.Nonempty
  · let l := S.min' hS
    let u := S.max' hS
    have h0 : l ≤ u := S.min'_le _ (S.max'_mem _)
    have sub : S ⊆ Ico l (u+1) := fun t ht =>
      mem_Ico.mpr ⟨S.min'_le _ ht,Nat.lt_succ_of_le (S.le_max' _ ht)⟩
    have hhi : ratio^(u+1) ≤ (2*(N:ℝ)/3+3)*(1001/1000) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (hh u (S.max'_mem hS)).1.le ratio_pos.le
    have hj' := (pow_le_pow_right₀ one_lt_ratio.le hj).trans
      (show ratio^11 ≤ 1000/989 by norm_num [ratio])
    have hlo : (N:ℝ)/3-2 ≤ ratio^l*(1000/989) := by
      apply (hh l (S.min'_mem hS)).2.trans
      rw [pow_add]
      exact mul_le_mul_of_nonneg_left hj' (pow_nonneg ratio_pos.le l)
    apply (sum_le_sum_of_subset_of_nonneg sub
      (fun t _ _ => mul_nonneg (by norm_num : 0 ≤ (1/1000:ℝ)) (pow_nonneg ratio_pos.le t))).trans
    rw [←mul_sum,mul_comm,show (1/1000:ℝ) = ratio - 1 by norm_num [ratio],
      geom_sum_Ico_mul ratio (h0.trans (Nat.le_succ _))]
    change ratio^(u+1) - ratio^l ≤ (1014/1000)*((N:ℝ)/3)
    linarith only [hlo,hhi,show (20000:ℝ) ≤ N by exact_mod_cast hn]
  · rw [not_nonempty_iff_eq_empty.mp hS,sum_empty]
    positivity

def stripWeight {j : ℕ} (a : Fin j → ℕ) := (1/1000:ℝ)*ratio^(∑ h,a h)

theorem strip_fiber (hn : 20000 ≤ N) (hk : k ≤ 10) (i : Fin (k+1)) (b : Fin k → ℕ) :
    (∑ a ∈ (cells N (k+1)).filter (fun a => i.removeNth a = b), stripWeight a) ≤
      (1014/1000)*((N:ℝ)/3) := by
  let S := (cells N (k+1)).filter (fun a => i.removeNth a = b)
  let t (a : Fin (k+1) → ℕ) := ∑ i,a i
  have hi : Set.InjOn t S := by
    intro a ha c hc h
    have he : i.removeNth a = i.removeNth c :=
      (mem_filter.mp ha).2.trans (mem_filter.mp hc).2.symm
    have hu : ∀ q, a (i.succAbove q) = c (i.succAbove q) := fun q => congrFun he q
    have hv : a i = c i := by
      unfold t at h
      rw [Fin.sum_univ_succAbove a i,Fin.sum_univ_succAbove c i,
        sum_congr rfl (fun q _ => hu q)] at h
      exact Nat.add_right_cancel h
    exact funext ((Fin.forall_iff_succAbove (P:=fun q => a q = c q) i).mpr ⟨hv,hu⟩)
  have h := geom_strip hn (j:=k+1) (by omega) (S.image t) (by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact (mem_cells.mp (mem_filter.mp ha).1).2)
  rw [sum_image hi] at h
  exact h

end
end JointChen.Switch

import PrimeSimplex
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp

/-! A finite harmonic sum over ordered tuples. Deleting any coordinate on
the boundary of the simplex turns the boundary into a smaller simplex. -/

namespace JointChen.BoxDP
open Finset
noncomputable section

def tuples (k t : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ => Icc 30 t)).filter (fun a => ∑ i, a i ≤ t)

@[simp] theorem mem_tuples {k t : ℕ} {a : Fin k → ℕ} :
    a ∈ tuples k t ↔ (∀ i, 30 ≤ a i) ∧ ∑ i, a i ≤ t := by
  simp only [tuples, mem_filter, Fintype.mem_piFinset, mem_Icc]
  constructor
  · exact fun h => ⟨fun i => (h.1 i).1, h.2⟩
  · exact fun h => ⟨fun i => ⟨h.1 i,
      (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h.2⟩,h.2⟩

def weight {k : ℕ} (a : Fin k → ℕ) : ℝ := ∏ i, (a i : ℝ)⁻¹

def mass (k t : ℕ) : ℝ :=
  (∑ a ∈ tuples k t, weight a) / (k.factorial : ℝ)

theorem mass_nonneg (k t : ℕ) : 0 ≤ mass k t := by
  unfold mass weight
  exact div_nonneg (sum_nonneg fun _ _ => prod_nonneg fun _ _ =>
    inv_nonneg.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

@[simp] theorem mass_zero (t : ℕ) : mass 0 t = 1 := by
  have h : tuples 0 t = {fun _ => 0} := by
    ext a
    rw [mem_tuples,mem_singleton]
    exact iff_of_true ⟨fun i => Fin.elim0 i, by simp⟩ (Subsingleton.elim _ _)
  simp [mass,weight,h]

theorem mass_small (k : ℕ) {t : ℕ} (ht : t < 30) : mass (k+1) t = 0 := by
  have h : tuples (k+1) t = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro a ha
    have ha' := Fintype.mem_piFinset.mp (mem_filter.mp ha).1 0
    exact ht.not_ge ((mem_Icc.mp ha').1.trans (mem_Icc.mp ha').2)
  simp [mass,h]

private def boundary (k s : ℕ) :=
  (tuples (k+1) s).filter (fun a => ∑ i, a i = s)

private theorem boundary_mem {k s : ℕ} {a : Fin (k+1) → ℕ} :
    a ∈ boundary k s ↔ (∀ i, 30 ≤ a i) ∧ ∑ i, a i = s := by
  rw [boundary, mem_filter, mem_tuples]
  exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.le⟩,h.2⟩⟩

private theorem delete_coordinate {k s : ℕ} (hs : 30 ≤ s) (i : Fin (k+1)) :
    (∑ a ∈ boundary k s, (a i : ℝ) * weight a) =
      ∑ b ∈ tuples k (s-30), weight b := by
  refine sum_bij' (fun a _ => i.removeNth a)
    (fun b _ => Fin.insertNth (α := fun _ => ℕ) i (s - ∑ j, b j) b) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨hl,he⟩ := boundary_mem.mp ha
    rw [Fin.sum_univ_succAbove a i] at he
    rw [mem_tuples]
    refine ⟨fun j => hl (i.succAbove j),?_⟩
    simp only [Fin.removeNth_apply]
    have := hl i
    omega
  · intro b hb
    obtain ⟨hl,he⟩ := mem_tuples.mp hb
    rw [boundary_mem,Fin.forall_iff_succAbove i,Fin.sum_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    exact ⟨⟨by omega,hl⟩,by omega⟩
  · intro a ha
    have he := (boundary_mem.mp ha).2
    rw [Fin.sum_univ_succAbove a i] at he
    rw [Fin.insertNth_eq_iff]
    simp only [Fin.removeNth_apply]
    exact ⟨by omega,trivial⟩
  · intro b _
    exact Fin.removeNth_insertNth _ _ _
  · intro a ha
    have hai : (a i : ℝ) ≠ 0 := by
      have := (boundary_mem.mp ha).1 i
      exact_mod_cast (by omega : a i ≠ 0)
    rw [weight,Fin.prod_univ_succAbove _ i,← mul_assoc,mul_inv_cancel₀ hai,one_mul]
    rfl

private theorem boundary_sum {k s : ℕ} (hs : 30 ≤ s) :
    (s : ℝ) * (∑ a ∈ boundary k s, weight a) =
      (k+1 : ℝ) * ∑ b ∈ tuples k (s-30), weight b := by
  calc
    _ = ∑ a ∈ boundary k s, ∑ i, (a i : ℝ) * weight a := by
      rw [mul_sum]
      refine sum_congr rfl fun a ha => ?_
      rw [← sum_mul,← Nat.cast_sum,(boundary_mem.mp ha).2]
    _ = _ := by
      rw [sum_comm]
      simp only [delete_coordinate hs, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

theorem mass_step (k t : ℕ) (ht : 30 ≤ t+1) :
    mass (k+1) (t+1) = mass (k+1) t + mass k (t+1-30) / ((t+1 : ℕ) : ℝ) := by
  have hu : tuples (k+1) (t+1) = tuples (k+1) t ∪ boundary k (t+1) := by
    ext a
    rw [mem_union,boundary_mem,mem_tuples,mem_tuples]
    constructor
    · rintro ⟨hl,hs⟩
      by_cases he : ∑ i, a i = t+1
      · exact Or.inr ⟨hl,he⟩
      · exact Or.inl ⟨hl,by omega⟩
    · rintro (⟨hl,hs⟩|⟨hl,hs⟩) <;> exact ⟨hl,by omega⟩
  have hd : Disjoint (tuples (k+1) t) (boundary k (t+1)) := by
    refine disjoint_left.mpr fun a ha hb => ?_
    have := (mem_tuples.mp ha).2
    have := (boundary_mem.mp hb).2
    omega
  have he := boundary_sum (k := k) ht
  unfold mass
  rw [hu,sum_union hd,add_div,Nat.factorial_succ,Nat.cast_mul]
  congr 1
  simp only [Nat.cast_add,Nat.cast_one] at he ⊢
  have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos _
  field_simp
  linarith only [he]

end
end JointChen.BoxDP

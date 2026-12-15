import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A discrete simplex estimate for products of distinct factors.

The hypotheses are finite cumulative inequalities. We do not pass to
integrals and need no uniform version of the prime number theorem.
-/

namespace JointChen.Simplex
open Finset
noncomputable section
open scoped Classical

theorem power_step (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^(k+1) + (k+1:ℝ)*y*x^k ≤ (x+y)^(k+1) := by
  induction k with
  | zero => simp
  | succ k h =>
    have h₁ := mul_le_mul_of_nonneg_right h (add_nonneg hx hy)
    have h₂ := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ k+1 by positivity)
        (sq_nonneg y)) (pow_nonneg hx k)
    push_cast
    rw [pow_succ (x+y) (k+1)]
    apply le_trans _ h₁
    rw [pow_succ x (k+1),pow_succ x k]
    linarith only [h₂]

def prefixMass (F : Finset ℕ) (w : ℕ → ℝ) (q : ℕ) :=
  ∑ p ∈ F.filter (fun p => p ≤ q), w p

theorem step_sum (F : Finset ℕ) (w U : ℕ → ℝ)
    (hw : ∀ p ∈ F, 0 ≤ w p) (hu : ∀ p ∈ F, prefixMass F w p ≤ U p)
    {B : ℝ} (hB : 0 ≤ B) (k : ℕ) :
    (∑ p ∈ F.filter (fun p => U p ≤ B), (k+1:ℝ) * w p * (B-U p)^k) ≤ B^(k+1) := by
  let A := F.filter (fun p => U p ≤ B)
  have H (S : Finset ℕ) (hS : S ⊆ A) :
      0 ≤ B - ∑ p ∈ S, w p ∧
      (∑ p ∈ S, (k+1:ℝ)*w p*(B-U p)^k)+(B-∑ p ∈ S, w p)^(k+1) ≤ B^(k+1) := by
    induction S using Finset.induction_on_max with
    | empty => simpa using hB
    | insert a S hm ih =>
      have hsa : a ∉ S := fun h => (hm a h).false
      have has := hS (mem_insert_self a S)
      obtain ⟨ha,hba⟩ := mem_filter.mp has
      have hS' : S ⊆ A := fun _ h => hS (mem_insert_of_mem h)
      obtain ⟨hpos,ht⟩ := ih hS'
      have hub : (∑ p ∈ insert a S,w p) ≤ U a := by
        apply le_trans _ (hu a ha)
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          refine mem_filter.mpr ⟨(mem_filter.mp (hS hp)).1,?_⟩
          rcases mem_insert.mp hp with rfl|h
          · exact le_rfl
          · exact (hm p h).le
        · exact fun i hi _ => hw i (mem_filter.mp hi).1
      rw [sum_insert hsa] at hub
      rw [sum_insert hsa,sum_insert hsa]
      have hx := sub_nonneg.mpr (hub.trans hba)
      have hwa := hw a ha
      have hstep := power_step k hx hwa
      rw [show B - (w a + ∑ p ∈ S,w p) + w a = B - ∑ p ∈ S,w p by ring] at hstep
      have hlo := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hba)
        (sub_le_sub_left hub B) k) (mul_nonneg (by positivity : 0≤(k+1:ℝ)) hwa)
      exact ⟨hx,by linarith only [ht,hstep,hlo]⟩
  obtain ⟨h₁,h₂⟩ := H A (by exact Subset.rfl)
  exact (le_add_of_nonneg_right (pow_nonneg h₁ (k+1))).trans h₂

def admissible (F : Finset ℕ) (U : ℕ → ℝ) (k : ℕ) (B : ℝ) :=
  (F.powersetCard k).filter fun s => (∑ q ∈ s, U q) ≤ B

def mass (F : Finset ℕ) (w U : ℕ → ℝ) (k : ℕ) (B : ℝ) : ℝ :=
  ∑ s ∈ admissible F U k B, ∏ q ∈ s, w q

theorem erase_bound (F : Finset ℕ) (w U : ℕ → ℝ) (hw : ∀ p ∈ F, 0 ≤ w p)
    (hU : ∀ p ∈ F, 0 ≤ U p) (B : ℝ) (k : ℕ) :
    (k+1:ℝ)*mass F w U (k+1) B ≤
      ∑ p ∈ F.filter (fun p => U p ≤ B), w p * mass F w U k (B-U p) := by
  let A := admissible F U (k+1) B
  let T := F.filter fun p => U p ≤ B
  let cost (s : Finset ℕ) := ∏ q ∈ s, w q
  have hsub (s) (hs : s ∈ A) : s ⊆ T := by
    obtain ⟨hs,hle⟩ := mem_filter.mp hs
    have h := (mem_powersetCard.mp hs).1
    intro q hq
    exact mem_filter.mpr ⟨h hq,
      (single_le_sum (f := U) (fun i hi => hU i (h hi)) hq).trans hle⟩
  have he : (k+1:ℝ)*mass F w U (k+1) B =
      ∑ p ∈ T, ∑ s ∈ A.filter (fun s => p ∈ s), cost s := by
    simp only [sum_filter]
    rw [sum_comm,mass,mul_sum]
    apply sum_congr rfl
    intro s hs
    have hcard := (mem_powersetCard.mp (mem_filter.mp hs).1).2
    have hf : T.filter (fun p => p ∈ s) = s := by
      ext x
      rw [mem_filter]
      exact ⟨fun h => h.2,fun hx => ⟨hsub s hs hx,hx⟩⟩
    rw [←sum_filter,hf,sum_const,nsmul_eq_mul,hcard,Nat.cast_add,Nat.cast_one]
  rw [he]
  apply sum_le_sum
  intro p hp
  let E := A.filter (fun s => p ∈ s)
  let eraseP (s : Finset ℕ) := s.erase p
  have hinj : Set.InjOn eraseP E := by
    intro s hs t ht heq
    exact (erase_injOn' p) (mem_filter.mp hs).2 (mem_filter.mp ht).2 heq
  have hmap : E.image eraseP ⊆ admissible F U k (B-U p) := by
    intro s hs
    obtain ⟨s,hse,rfl⟩ := mem_image.mp hs
    obtain ⟨hs,hps⟩ := mem_filter.mp hse
    obtain ⟨hs,hb⟩ := mem_filter.mp hs
    obtain ⟨hfs,hk⟩ := mem_powersetCard.mp hs
    change s.erase p ∈ admissible F U k (B-U p)
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hfs,?_⟩,?_⟩
    · rw [card_erase_of_mem hps,hk,Nat.add_sub_cancel]
    · exact le_sub_iff_add_le.mpr ((sum_erase_add s U hps).trans_le hb)
  have heq : (∑ s ∈ E, cost s) = w p * ∑ s ∈ E.image eraseP, cost s := by
    rw [sum_image hinj,mul_sum]
    exact sum_congr rfl fun s hs => (mul_prod_erase s w (mem_filter.mp hs).2).symm
  apply heq.trans_le
  apply mul_le_mul_of_nonneg_left _ (hw p (mem_filter.mp hp).1)
  exact sum_le_sum_of_subset_of_nonneg hmap fun s hs _ =>
    prod_nonneg fun i hi => hw _ ((mem_powersetCard.mp (mem_filter.mp hs).1).1 hi)

theorem mass_bound (F : Finset ℕ) (w U : ℕ → ℝ)
    (hw : ∀ p ∈ F, 0 ≤ w p) (hu : ∀ p ∈ F, prefixMass F w p ≤ U p)
    (k : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    (k.factorial : ℝ)^2 * mass F w U k B ≤ B^k := by
  have hU : ∀ p ∈ F, 0 ≤ U p := by
    intro p hp
    exact (sum_nonneg (fun q hq => hw q (mem_filter.mp hq).1)).trans (hu p hp)
  induction k generalizing B with
  | zero => simp [mass,admissible,sum_filter,hB]
  | succ k ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    let A := F.filter fun p => U p ≤ B
    calc
      _ = ((k+1:ℝ) * (k.factorial:ℝ)^2) * ((k+1:ℝ)*mass F w U (k+1) B) := by ring
      _ ≤ ((k+1:ℝ) * (k.factorial:ℝ)^2) *
           (∑ p ∈ A, w p * mass F w U k (B-U p)) :=
        mul_le_mul_of_nonneg_left (erase_bound F w U hw hU B k) (by positivity)
      _ ≤ ∑ p ∈ A, (k+1:ℝ)*w p*(B-U p)^k := by
        rw [mul_sum]
        apply sum_le_sum
        intro p hp
        obtain ⟨hp,hp'⟩ := mem_filter.mp hp
        have ht := mul_le_mul_of_nonneg_left (ih (sub_nonneg.mpr hp'))
          (mul_nonneg (by positivity : (0:ℝ) ≤ k+1) (hw p hp))
        exact le_trans (by apply le_of_eq; ring) ht
      _ ≤ _ := step_sum F w U hw hu hB k

end
end JointChen.Simplex

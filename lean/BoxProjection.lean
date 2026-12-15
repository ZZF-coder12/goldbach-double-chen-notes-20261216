import DoubleChenPrimeRows
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Algebra.BigOperators.Ring.Finset

/- A finite weighted version of the character projection used in
   Conjectures.Goldbach.GrhProgressionError. -/
namespace JointChen.Switch
open Finset
noncomputable section
open scoped Classical

variable {α : Type*} {Q a : ℕ} [NeZero Q]

def characterSum (F : Finset α) (value : α → ℕ) (w : α → ℝ)
    (χ : DirichletCharacter ℂ Q) : ℂ :=
  ∑ x ∈ F, χ (value x : ZMod Q) * (w x : ℂ)

def restricted (F : Finset α) (value : α → ℕ) (w : α → ℝ) (Q a : ℕ) : ℝ :=
  ∑ x ∈ F.filter (fun x => Nat.ModEq Q (value x) a), w x

theorem projected (F : Finset α) (value : α → ℕ) (w : α → ℝ)
    (ha : Nat.Coprime a Q) :
    ∑ χ : DirichletCharacter ℂ Q, χ ((a : ZMod Q)⁻¹) * characterSum F value w χ =
      (Q.totient:ℂ) * (restricted F value w Q a:ℂ) := by
  have ha' := (ZMod.isUnit_iff_coprime a Q).mpr ha
  simp only [characterSum,mul_sum,←mul_assoc]
  rw [sum_comm,restricted,sum_filter,Complex.ofReal_sum,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [←sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha']
  by_cases hm : Nat.ModEq Q (value x) a
  · rw [ite_eq_left ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hm.symm),ite_eq_left hm]
  · rw [ite_eq_right (fun h => hm ((ZMod.natCast_eq_natCast_iff _ _ _).mp h.symm)),
      ite_eq_right hm,Complex.ofReal_zero,mul_zero,zero_mul]

theorem character_projection (F : Finset α) (value : α → ℕ) (w : α → ℝ)
    (ha : Nat.Coprime a Q) (hv : ∀ x ∈ F, (value x).Coprime Q)
    {E : ℝ} (hE : 0 ≤ E)
    (ht : ∀ χ : DirichletCharacter ℂ Q, χ ≠ 1 → ‖characterSum F value w χ‖ ≤ E) :
    |restricted F value w Q a - (∑ x ∈ F, w x)/Q.totient| ≤ E := by
  have haU := (ZMod.isUnit_iff_coprime a Q).mpr ha
  have haI : IsUnit ((a : ZMod Q)⁻¹) :=
    isUnit_of_dvd_one ⟨(a:ZMod Q), (ZMod.inv_mul_of_unit _ haU).symm⟩
  have hq : (0:ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos Q)
  have hqC : (Q.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos Q)).ne'
  have hCount : Fintype.card (DirichletCharacter ℂ Q) = Q.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ Q
  let B (χ : DirichletCharacter ℂ Q) := χ ((a:ZMod Q)⁻¹) * characterSum F value w χ
  have h1 : B 1 = ((∑ x ∈ F,w x:ℝ):ℂ) := by
    unfold B characterSum
    rw [MulChar.one_apply haI,one_mul,Complex.ofReal_sum]
    apply sum_congr rfl
    intro x hx
    rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ Q).mpr (hv x hx)),one_mul]
  let δ := restricted F value w Q a - (∑ x ∈ F, w x)/Q.totient
  have heq : (Q.totient:ℂ) * (δ:ℂ) =
      ∑ χ : DirichletCharacter ℂ Q, (B χ - if χ=1 then B 1 else 0) := by
    rw [sum_sub_distrib,sum_ite_eq',ite_eq_left (mem_univ _),h1]
    change _ = (∑ χ : DirichletCharacter ℂ Q, χ ((a:ZMod Q)⁻¹) * characterSum F value w χ) - _
    rw [projected F value w ha]
    unfold δ
    rw [Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_natCast,mul_sub,mul_div_cancel₀ _ hqC]
  have hB (χ : DirichletCharacter ℂ Q) (_ : χ ∈ univ) :
      ‖B χ - if χ=1 then B 1 else 0‖ ≤ E := by
    by_cases h : χ=1
    · simp [h,hE]
    rw [ite_eq_right h,sub_zero]
    unfold B
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (ht χ h)
  have h := (norm_sum_le _ _).trans (sum_le_sum hB)
  rw [←heq,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    sum_const,card_univ,hCount,nsmul_eq_mul] at h
  exact (mul_le_mul_iff_right₀ hq).mp h

variable {j : ℕ}

def productValue (x : Fin j → ℕ) := ∏ i, x i
def productWeight (x : Fin j → ℕ) := ∏ i, Real.log (x i)

theorem product_weight_sum (P : Fin j → Finset ℕ) :
    (∑ x ∈ Fintype.piFinset P, productWeight x) = ∏ i, ∑ p ∈ P i, Real.log p :=
  (Finset.prod_univ_sum P (fun _ p => Real.log p)).symm

omit [NeZero Q] in
theorem character_product (P : Fin j → Finset ℕ) (χ : DirichletCharacter ℂ Q) :
    characterSum (Fintype.piFinset P) productValue productWeight χ =
    ∏ i, ∑ p ∈ P i, χ (p:ZMod Q) * (Real.log p:ℂ) := by
  rw [Finset.prod_univ_sum P (fun _ p => χ (p:ZMod Q) * (Real.log p:ℂ))]
  unfold characterSum productValue productWeight
  refine sum_congr rfl fun x _ => ?_
  rw [Nat.cast_prod,map_prod,Complex.ofReal_prod,prod_mul_distrib]

theorem product_error (P : Fin j → Finset ℕ) (ha : Nat.Coprime a Q)
    (hu : ∀ i p, p ∈ P i → p.Coprime Q)
    (E : Fin j → ℝ) (he : ∀ i, 0 ≤ E i)
    (ht : ∀ (χ : DirichletCharacter ℂ Q), χ ≠ 1 → ∀ i,
      ‖∑ p ∈ P i, χ (p:ZMod Q) * (Real.log p:ℂ)‖ ≤ E i) :
    |restricted (Fintype.piFinset P) productValue productWeight Q a -
      (∏ i, ∑ p ∈ P i, Real.log p) / Q.totient| ≤ ∏ i, E i := by
  rw [←product_weight_sum P]
  apply character_projection _ _ _ ha _ (prod_nonneg (fun i _ => he i))
  · intro χ hχ
    rw [character_product,norm_prod]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => ht χ hχ i)
  · intro x hx
    exact Nat.Coprime.prod_left fun i _ => hu i (x i) (Fintype.mem_piFinset.mp hx i)

end
end JointChen.Switch

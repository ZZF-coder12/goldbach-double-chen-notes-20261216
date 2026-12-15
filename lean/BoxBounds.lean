import BoxInterval
import BoxProjection
import DoubleChenBetaScale

/-! Uniform estimates on products of short prime intervals. -/

namespace JointChen.Switch
open DoubleChen.PrimeSieve Finset Filter
noncomputable section

def boxPrimes {j : ℕ} (N : ℕ) (a : Fin j → ℕ) (i : Fin j) : Finset ℕ :=
  primesAt (cut N) (a i)

def tuples {j : ℕ} (N : ℕ) (a : Fin j → ℕ) : Finset (Fin j → ℕ) :=
  Fintype.piFinset (boxPrimes N a)

private theorem coprime_six_of_five {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : p.Coprime 6 := by
  rw [show 6 = 2*3 by decide, Nat.coprime_mul_iff_right]
  constructor
  · apply hp.coprime_iff_not_dvd.mpr
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  · apply hp.coprime_iff_not_dvd.mpr
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 3) h
    omega

private theorem box_twist_product {j N : ℕ} {D : ℝ} (hD : 0 < D)
    (a : Fin j → ℕ) (ha : ratio^(∑ i, a i) ≤ (N : ℝ)) :
    (∏ i, D * Real.sqrt (ratio^(a i)) * (Real.log N)^2) ≤
      D^j * Real.sqrt N * (Real.log N)^(2*j) := by
  have hs : (∏ i, Real.sqrt (ratio^(a i))) = Real.sqrt (ratio^(∑ i, a i)) := by
    rw [← Real.sqrt_prod univ (fun i _ => pow_nonneg ratio_pos.le (a i)), prod_pow_eq_pow_sum]
  rw [prod_mul_distrib, prod_mul_distrib, hs]
  simp only [prod_const, card_univ, Fintype.card_fin, pow_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ha) (pow_nonneg hD.le _)) (by positivity)

/-- Every tuple box has a uniform upper bound on its mass. For moduli
supported below the roughness cutoff, the nonprincipal character
contribution has a square-root saving in the ambient parameter. -/
theorem box_bounds (hGRH : ProgressionGRH) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℕ, ∀ (N : ℕ) (a : Fin j → ℕ),
      5 ≤ cut N → (∀ i, B ≤ a i) → (∀ i, ratio^(a i+1) ≤ (N : ℝ)) →
      ratio^(∑ i, a i) ≤ (N : ℝ) →
      ((∑ x ∈ tuples N a, productWeight x)/2 ≤
        ((100001/100000)*(1/1000))^j * ratio^(∑ i, a i) / 2) ∧
      ∀ d : ℕ, 0 < d → 6*d ≤ N → (∀ q ∈ d.primeFactors, q < cut N) →
        (∀ x ∈ tuples N a, (productValue x).Coprime d) ∧
        ∀ u : ℕ, u.Coprime (6*d) →
          |restricted (tuples N a) productValue productWeight (6*d) u -
            (∑ x ∈ tuples N a, productWeight x)/(6*d).totient| ≤
            C * Real.sqrt N * (Real.log N)^(2*j) := by
  obtain ⟨D, hD, ht⟩ := primesAt_twist hGRH
  obtain ⟨B, hB⟩ := eventually_atTop.1 (primesAt_log_upper hGRH)
  refine ⟨D^j, pow_pos hD _, B, ?_⟩
  intro N a hcut hb hN hprod
  constructor
  · rw [tuples, product_weight_sum]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have hmass (i : Fin j) :
        (∑ p ∈ boxPrimes N a i, Real.log p) ≤
          (100001/100000)*(1/1000)*ratio^(a i) :=
      hB (a i) (hb i) (cut N)
    have hnn (i : Fin j) : 0 ≤ ∑ p ∈ boxPrimes N a i, Real.log p :=
      sum_nonneg (fun p _ => Real.log_natCast_nonneg p)
    apply (prod_le_prod₀ (s := univ) (fun i _ => hnn i) (fun i _ => hmass i)).trans_eq
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum]
  · intro d hd hdN hsmall
    have hcop (i : Fin j) (p : ℕ) (hp : p ∈ boxPrimes N a i) : p.Coprime d := by
      obtain ⟨hpr, hc, _⟩ := mem_primesAt.mp hp
      apply hpr.coprime_iff_not_dvd.mpr
      intro h
      exact (hsmall p (Nat.mem_primeFactors.mpr ⟨hpr, h, hd.ne'⟩)).not_ge hc
    constructor
    · intro x hx
      exact Nat.Coprime.prod_left fun i _ => hcop i (x i) (Fintype.mem_piFinset.mp hx i)
    · intro u hu
      letI : NeZero (6*d) := ⟨by positivity⟩
      have hu' (i : Fin j) (p : ℕ) (hp : p ∈ boxPrimes N a i) : p.Coprime (6*d) := by
        obtain ⟨hpr, hc, _⟩ := mem_primesAt.mp hp
        exact Nat.coprime_mul_iff_right.mpr
          ⟨coprime_six_of_five hpr (hcut.trans hc), hcop i p hp⟩
      rw [tuples, product_weight_sum]
      let E := fun i : Fin j => D * Real.sqrt (ratio^(a i)) * (Real.log N)^2
      have he (i : Fin j) : 0 ≤ E i := by dsimp [E]; positivity
      apply (product_error (boxPrimes N a) hu hu' E he
        (fun χ hχ i => ht N (cut N) (a i) (6*d) χ hχ hdN (hN i))).trans
      exact box_twist_product hD a hprod

end
end JointChen.Switch

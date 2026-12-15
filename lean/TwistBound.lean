import BoundAP

/-!
Uniform character twists on subintervals. The analytic inputs are the
public smoothing and GRH estimates from Conjectures.Goldbach.GrhProgressionError.
The prime-power comparison follows the method in wenan4's DoubleChenLastPrime
(Apache-2.0, https://gist.github.com/wenan4/f180ef8cece99b59eddb858e07cefe4d).
-/

namespace DoubleChen.PrimeSieve
open Finset GoldbachSmoothing

private theorem twist_half_log {N : ℕ} (hN : 2 ≤ N) :
    (1/2 : ℝ) ≤ Real.log N := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num at h
  exact h.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN))

/-- The modulus may exceed the endpoint. Only the logarithm depends on the
ambient bound `N` for both quantities. -/
theorem twisted_mangoldt_prefix (hGRH : ProgressionGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N X q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → q ≤ N → X ≤ N → ∀ Y : ℕ, Y ≤ X →
      ‖∑ n ∈ range (Y+1), χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤
        C * Real.sqrt X * (Real.log N)^2 := by
  obtain ⟨D, hD, hSmooth⟩ := Goldbach.uniform_smoothed_dirichlet_estimate hGRH
  refine ⟨9*D + 6, by positivity, ?_⟩
  intro N X q _ χ hχ hq hX Y hY
  by_cases hy : 2 ≤ Y
  · have hN := hy.trans (hY.trans hX)
    have hlog := twist_half_log hN
    have hlog' : 0 ≤ Real.log (N : ℝ) := by linarith
    have hQ : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    have hYN : (Y : ℝ) ≤ N := by exact_mod_cast hY.trans hX
    have hqN : (q : ℝ) ≤ N := by exact_mod_cast hq
    have h2N : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hYpos : 0 < Y := by omega
    have hLpos : 0 ≤ Real.log (2 * (q : ℝ) * Y) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*q*Y from Nat.one_le_iff_ne_zero.mpr
        (by positivity)))
    have hL : Real.log (2 * (q : ℝ) * Y) ≤ 3 * Real.log N := by
      have hpow : Real.log ((N : ℝ)^3) = 3 * Real.log N := by
        rw [Real.log_pow]; norm_num
      rw [← hpow]
      apply Real.log_le_log (by positivity)
      calc 2 * (q : ℝ) * Y ≤ (N : ℝ) * N * N := by gcongr
           _ = _ := by ring
    have hE : Real.log (2 * (Y : ℝ)) ≤ 6 * (Real.log N)^2 := by
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hQ
      have hcomp : 2 * (Y : ℝ) ≤ 2 * (q : ℝ) * Y :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact (Real.log_le_log (by positivity) hcomp).trans (hL.trans (by
        nlinarith [mul_nonneg hlog' (sub_nonneg.mpr hlog)]))
    let A : ℂ := ∑' n, twistedCoefficient χ n * cutoff (Y : ℝ) (Real.sqrt Y) n
    let S : ℂ := ∑ n ∈ range (Y+1), twistedCoefficient χ n
    have hs : ‖A‖ ≤ D * Real.sqrt Y * (Real.log (2 * (q : ℝ) * Y))^2 := by
      simpa only [A, Goldbach.principalFlag, if_neg hχ, zero_mul, sub_zero]
        using hSmooth q χ Y hy
    have he : ‖S - A‖ ≤ Real.sqrt Y * Real.log (2 * (Y : ℝ)) := by
      rw [norm_sub_rev]
      exact norm_twisted_smoothing_error χ Y hy
    have hYX : Real.sqrt Y ≤ Real.sqrt X :=
      Real.sqrt_le_sqrt (by exact_mod_cast hY)
    change ‖S‖ ≤ _
    calc
      ‖S‖ ≤ ‖S - A‖ + ‖A‖ := norm_le_norm_sub_add _ _
      _ ≤ Real.sqrt Y * (6 * (Real.log N)^2) + D * Real.sqrt Y * (3 * Real.log N)^2 :=
        add_le_add (he.trans (mul_le_mul_of_nonneg_left hE (by positivity)))
          (hs.trans (by gcongr))
      _ = (9*D + 6) * Real.sqrt Y * (Real.log N)^2 := by ring
      _ ≤ _ := by gcongr
  · have hz : Y = 0 ∨ Y = 1 := by omega
    rcases hz with rfl | rfl <;> simp [sum_range_succ] <;> positivity

/-- A sharp-cutoff GRH estimate on every interval `(u,v] ⊆ [0,X]`. -/
theorem twisted_mangoldt_interval (hGRH : ProgressionGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N X q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → q ≤ N → X ≤ N → ∀ u v : ℕ, u ≤ v → v ≤ X →
      ‖∑ n ∈ Ioc u v, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤
        C * Real.sqrt X * (Real.log N)^2 := by
  obtain ⟨C, hC, hprefix⟩ := twisted_mangoldt_prefix hGRH
  refine ⟨2*C, by positivity, ?_⟩
  intro N X q _ χ hχ hq hX u v huv hv
  have h := hprefix N X q χ hχ hq hX
  have hsub : range (u+1) ⊆ range (v+1) := range_mono (by omega)
  have heq : Ioc u v = range (v+1) \ range (u+1) := by
    ext n
    simp only [mem_sdiff, mem_range, mem_Ioc]
    omega
  rw [heq, sum_sdiff_eq_sub hsub]
  exact (norm_sub_le _ _).trans ((add_le_add (h v hv) (h u (huv.trans hv))).trans_eq
    (by ring))

/-- Prime powers can be discarded uniformly, including when `q > X`. -/
theorem twisted_prime_interval (hGRH : ProgressionGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N X q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → q ≤ N → X ≤ N → ∀ u v : ℕ, u ≤ v → v ≤ X →
      ‖∑ p ∈ (Ioc u v).filter Nat.Prime, χ (p : ZMod q) * (Real.log p : ℂ)‖ ≤
        C * Real.sqrt X * (Real.log N)^2 := by
  obtain ⟨C, hC, hψ⟩ := twisted_mangoldt_interval hGRH
  refine ⟨C + 4, by positivity, ?_⟩
  intro N X q _ χ hχ hq hX u v huv hv
  by_cases hx : 2 ≤ X
  · let F := fun n : ℕ => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)
    let S := (Ioc u v).filter (fun n => ¬ n.Prime)
    have ht : ‖∑ n ∈ S, F n‖ ≤ 2 * Real.sqrt X * Real.log X := by
      apply (norm_sum_le _ _).trans
      apply le_trans _ (Chebyshev.psi_sub_theta_le (by exact_mod_cast (show 1 ≤ X by omega)))
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
      apply le_trans (b := ∑ n ∈ S, ArithmeticFunction.vonMangoldt n)
      · apply sum_le_sum
        intro n _
        dsimp [F]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg).trans_eq
          (one_mul _)
      · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        intro n hn
        obtain ⟨hi, np⟩ := mem_filter.mp hn
        obtain ⟨hl, hr⟩ := mem_Ioc.mp hi
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hr.trans hv⟩, np⟩
    have hlog := twist_half_log (hx.trans hX)
    have hl : Real.log (X : ℝ) ≤ 2 * (Real.log N)^2 := by
      apply (Real.log_le_log (by exact_mod_cast (show 0 < X by omega))
        (by exact_mod_cast hX : (X : ℝ) ≤ N)).trans
      nlinarith [mul_nonneg (by linarith : 0 ≤ Real.log N) (sub_nonneg.mpr hlog)]
    have hp : (∑ p ∈ (Ioc u v).filter Nat.Prime, χ (p : ZMod q) * (Real.log p : ℂ)) =
        (∑ n ∈ Ioc u v, F n) - ∑ n ∈ S, F n := by
      rw [← sum_filter_add_sum_filter_not (Ioc u v) Nat.Prime F, add_sub_cancel_right]
      apply sum_congr rfl
      intro p hp
      dsimp [F]
      rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2]
    rw [hp]
    apply (norm_sub_le _ _).trans
    exact (add_le_add (hψ N X q χ hχ hq hX u v huv hv)
      (ht.trans (mul_le_mul_of_nonneg_left hl (by positivity)))).trans_eq (by ring)
  · have hempty : (Ioc u v).filter Nat.Prime = ∅ := by
      apply eq_empty_of_forall_notMem
      intro n hn
      obtain ⟨hi, hp⟩ := mem_filter.mp hn
      exact hx (hp.two_le.trans ((mem_Ioc.mp hi).2.trans hv))
    rw [hempty, sum_empty, norm_zero]
    positivity

end DoubleChen.PrimeSieve

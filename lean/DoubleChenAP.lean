import DoubleChenFixedSieve
import Conjectures.Goldbach.GrhProgressionError

namespace DoubleChen

open Filter Finset
open scoped Topology

def CentralClass (q a N : ℕ) := (Ioc (N/3) (2*(N/3))).filter
  (fun p => p.Prime ∧ Nat.ModEq q p a)

private noncomputable def psiClass (q a Y : ℕ) : ℝ :=
  ∑ k ∈ (range (Y+1)).filter (fun k => Nat.ModEq q k a), ArithmeticFunction.vonMangoldt k

private theorem interval_mass_le (q a N : ℕ) (hN : 2 ≤ N) :
    psiClass q a (2*(N/3)) - psiClass q a (N/3) ≤
    (CentralClass q a N).card * Real.log N + (Chebyshev.psi N - Chebyshev.theta N) := by
  classical
  let L := N/3
  let U := 2*L
  let S := (range (U+1)).filter (fun k => Nat.ModEq q k a)
  let T := (range (L+1)).filter (fun k => Nat.ModEq q k a)
  have hsub : T ⊆ S := by
    intro k hk
    simp only [T,S,mem_filter,mem_range,U] at hk ⊢
    exact ⟨by omega, hk.2⟩
  have hs : psiClass q a U - psiClass q a L = ∑ k ∈ S \ T, ArithmeticFunction.vonMangoldt k := by
    rw [sub_eq_iff_eq_add]
    exact (sum_sdiff hsub).symm
  have interval {k} (hk : k ∈ S \ T) : L < k ∧ k ≤ U ∧ Nat.ModEq q k a := by
    dsimp [S,T] at hk
    grind
  change psiClass q a U - psiClass q a L ≤ _
  rw [hs, ← sum_filter_add_sum_filter_not (S \ T) Nat.Prime, Chebyshev.psi_sub_theta_eq_sum_not_prime,
    Nat.floor_natCast]
  apply add_le_add
  · have he : (S \ T).filter Nat.Prime = CentralClass q a N := by
      ext k
      simp only [S,T,CentralClass,L,U,mem_filter,mem_Ioc]
      grind
    rw [he]
    calc _ ≤ ∑ _p ∈ CentralClass q a N, Real.log N := by
              apply sum_le_sum
              intro p hp
              obtain ⟨hi,hpr,_⟩ := mem_filter.mp hp
              have hu := (mem_Ioc.mp hi).2
              rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
              exact Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast (show p ≤ N by omega))
         _ = _ := by simp
  · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    intro k hk
    have hh := interval (mem_filter.mp hk).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by dsimp [L,U] at hh; omega, by dsimp [L,U] at hh; omega⟩,
      (mem_filter.mp hk).2⟩

/-- A uniform estimate derived from the project's verified progression-error theorem.
    The removal of prime powers uses the global Chebyshev bound. -/
theorem central_class_lower
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∀ᶠ N : ℕ in atTop, ∀ q a : ℕ, 0 < q → a.Coprime q → q^4 ≤ N →
      (N : ℝ) ≤ 8 * q * Real.log N * (CentralClass q a N).card := by
  obtain ⟨C,hC,hAP⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  let D := 18*C+2
  have hD : 0 < D := by dsimp [D]; positivity
  have hsmall : Tendsto (fun x : ℝ => (8*D) * (Real.log x ^ 2 / x ^ (1/4:ℝ)))
      atTop (𝓝 0) := by
    simpa using ((isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1/4)).tendsto_div_nhds_zero.const_mul (8*D))
  filter_upwards [eventually_ge_atTop 12,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    (hsmall.comp tendsto_natCast_atTop_atTop).eventually_lt_const (by norm_num : (0:ℝ)<1)]
    with N hN hlog hsmallN
  intro q a hq ha hq4
  let L := N/3
  let U := 2*L
  have hL : 2 ≤ L := by dsimp [L]; omega
  have hU : 2 ≤ U := by dsimp [U]; omega
  have hUN : U ≤ N := by dsimp [U,L]; omega
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn2 : (2:ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have hqN : q ≤ N := (Nat.le_self_pow (by decide : 4 ≠ 0) q).trans hq4
  change 1 ≤ Real.log (N : ℝ) at hlog
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hφq : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hqr : (q:ℝ) ≤ (N:ℝ) ^ (1/4:ℝ) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) hn.le (by norm_num), Real.rpow_ofNat]
    exact_mod_cast hq4
  have absErr {Y : ℕ} (hy : 2 ≤ Y) (hyN : Y ≤ N) :
      |psiClass q a Y - (Y:ℝ)/q.totient| ≤ 9*C*Real.sqrt N*(Real.log N)^2 := by
    apply (hAP q a Y hq ha hy).trans
    have hyr : (Y:ℝ) ≤ N := by exact_mod_cast hyN
    have hqq : (q:ℝ) ≤ N := by exact_mod_cast hqN
    have hprod : 1 ≤ 2*(q:ℝ)*(Y:ℝ) := by
      have hp : 0 < 2*q*Y := by positivity
      exact_mod_cast hp
    have hl : Real.log (2*(q:ℝ)*(Y:ℝ)) ≤ 3*Real.log N := by
      have hlog3 : Real.log ((N:ℝ)^3) = 3*Real.log N := by rw [Real.log_pow]; norm_num
      rw [← hlog3]
      apply Real.log_le_log (by positivity)
      calc 2*(q:ℝ)*Y ≤ (N:ℝ)*N*N := by gcongr
           _ = _ := by ring
    calc _ ≤ C * Real.sqrt N * (3*Real.log N)^2 := by
              gcongr
              exact Real.log_nonneg hprod
         _ = _ := by ring
  have eL := (abs_le.mp (absErr hL (by dsimp [L]; omega))).2
  have eU := (abs_le.mp (absErr hU hUN)).1
  have pp := Chebyshev.psi_sub_theta_le (show 1 ≤ (N:ℝ) by linarith)
  have hlsq : Real.log N ≤ (Real.log N)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ Real.log N by linarith) (show 0 ≤ Real.log N - 1 by linarith)]
  have pp' := pp.trans (mul_le_mul_of_nonneg_left hlsq (show 0 ≤ 2 * Real.sqrt N by positivity))
  have mass := interval_mass_le q a N (by omega)
  change psiClass q a U - psiClass q a L ≤ _ at mass
  have hdiff : ((U:ℝ)-(L:ℝ))/q.totient ≤ (CentralClass q a N).card * Real.log N +
      D*Real.sqrt N*(Real.log N)^2 := by
    rw [sub_div]; dsimp [D]; linarith
  have hwidth : (N:ℝ) ≤ 4*((U:ℝ)-(L:ℝ)) := by
    have hh : (N:ℝ) ≤ 4*(L:ℝ) := by exact_mod_cast (show N ≤ 4*L by dsimp [L]; omega)
    dsimp [U]; push_cast; linarith
  have hr : 0 < (N:ℝ)^(1/4:ℝ) := Real.rpow_pos_of_pos hn _
  change 8*D*((Real.log N)^2/(N:ℝ)^(1/4:ℝ)) < 1 at hsmallN
  rw [← mul_div_assoc] at hsmallN
  have hs := (div_lt_iff₀ hr).mp hsmallN
  have hsc : (N:ℝ)^(1/4:ℝ)*Real.sqrt N*(N:ℝ)^(1/4:ℝ) = N := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn, ← Real.rpow_add hn]
    norm_num
  have habs : 8*(D*Real.sqrt N*(Real.log N)^2)*q.totient ≤ N := by
    calc _ ≤ 8*(D*Real.sqrt N*(Real.log N)^2)*(N:ℝ)^(1/4:ℝ) := by
               exact mul_le_mul_of_nonneg_left (hφq.trans hqr) (by positivity)
         _ = (8*D*Real.log N^2)*Real.sqrt N*(N:ℝ)^(1/4:ℝ) := by ring
         _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : 8*D*Real.log N^2 ≤ (N:ℝ)^(1/4:ℝ))
                   (Real.sqrt_nonneg _)) hr.le).trans hsc.le
  have hm := (div_le_iff₀ hφ).mp hdiff
  have hrep : (CentralClass q a N).card * Real.log N * (q.totient:ℝ) ≤
      (CentralClass q a N).card * Real.log N * (q:ℝ) :=
    mul_le_mul_of_nonneg_left hφq (mul_nonneg (by positivity) (by linarith))
  linarith

end DoubleChen

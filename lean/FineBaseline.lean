import FineBetaWeights
import FineBetaScale
import HitMass

namespace JointChen.Switch
open Finset Filter DoubleChen.PrimeSieve
noncomputable section
open scoped Classical

def localDensity (N : ℕ) := Fine.Vsmall N * Fine.Vbig N (cut N)
def sizeFactor (N : ℕ) := (N:ℝ)/6 * localDensity N

theorem localDensity_nn (N : ℕ) : 0 ≤ localDensity N :=
  mul_nonneg ((show (0:ℝ) ≤ (1/3:ℝ)^Fine.smallPrimes.card by positivity).trans
    (Fine.Vsmall_ge_const N)) (Fine.Vbig_pos _ _).le

theorem sizeFactor_nn (N : ℕ) : 0 ≤ sizeFactor N :=
  mul_nonneg (by positivity) (localDensity_nn N)

theorem fine_cost_pos : 0 < Fine.smallCost := by
  have hc : 0 < (Fine.smallPrimes.powerset.card:ℝ) := by
    rw [card_powerset]
    positivity
  exact mul_pos hc (by positivity)

theorem sizeFactor_lower {N : ℕ} (hy : Fine.w0Const ≤ cut N) (hyN : cut N ≤ N) :
    Fine.smallMain/2 * normalizer N ≤ sizeFactor N := by
  have h₂ : 1 < cut N := (show 1 < 11 by decide).trans_le (Fine.w0Const_ge.trans hy)
  have hL := Real.log_pos (by exact_mod_cast h₂ : (1:ℝ)<cut N)
  have hLN := Real.log_le_log (by exact_mod_cast (show 0<cut N by omega))
    (by exact_mod_cast hyN : (cut N:ℝ) ≤ N)
  have hq := div_le_div_of_nonneg_left Fine.smallMain_pos.le
    (sq_pos_of_pos hL) (pow_le_pow_left₀ hL.le hLN 2)
  have hm := mul_le_mul_of_nonneg_left (hq.trans (Fine.euler_lower N _ hy))
    (show 0 ≤ (N:ℝ)/2 by positivity)
  unfold normalizer sizeFactor localDensity
  convert hm using 1 <;> ring

theorem mass_floor {N : ℕ} (hn : 3000 ≤ N) :
    (N:ℝ)/6 * (723/1000) ≤ mainMass N * (724216/1000000) := by
  have h : 999*N + 3000*(N/3) ≤ 3000*(2*N/3) := by omega
  have h' : 999*(N:ℝ) + 3000*((N/3:ℕ):ℝ) ≤ 3000*((2*N/3:ℕ):ℝ) := by exact_mod_cast h
  unfold mainMass
  linarith only [h',Nat.cast_nonneg (α:=ℝ) N]

theorem fine_baseline (hGRH : ProgressionGRH) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, Fine.smallMain/2 * normalizer N ≤ sizeFactor N ∧
      sizeFactor N * (723/1000) ≤ logMass (bandSet N) + ε * normalizer N := by
  obtain ⟨C,hC,hbound⟩ := Fine.combined_lower_precise hGRH
  filter_upwards [eventually_ge_atTop 3000,cut_ge_eventually Fine.w0Const,
    Fine.usable_scale Fine.P0Const (mul_pos fine_cost_pos hC) he,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with N hn hy hs hlog
  change 1 ≤ Real.log N at hlog
  obtain ⟨_,hyN,hD,hr,hZ,hP,herr⟩ := hs
  have hbase := hbound N _ _ _ (by omega) hlog hy hD hr hZ hP
  have he' : Fine.smallCost*Fine.level N*(1+Real.log (Fine.level N))^2*
      (C*Real.sqrt N*(Real.log N)^2) ≤ ε * normalizer N := by
    rw [normalizer,←mul_div_assoc,le_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hlog))]
    exact le_trans (le_of_eq (by ring)) herr
  refine ⟨sizeFactor_lower hy hyN,?_⟩
  have h₁ := mul_le_mul_of_nonneg_right (mass_floor hn) (localDensity_nn N)
  have h₂ := hbase.trans (add_le_add le_rfl he')
  change _ ≤ siftedMass N (cut N) + _
  unfold sizeFactor localDensity
  unfold localDensity at h₁
  linarith only [h₁,h₂]

end
end JointChen.Switch

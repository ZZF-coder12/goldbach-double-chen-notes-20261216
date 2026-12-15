import ModLevel

namespace JointChen
open DoubleChen.PrimeSieve Finset Filter
open scoped Topology
noncomputable section

def fraction (N d : ℕ) := modWeight d / scale N^3
def normalizer (N : ℕ) := (N:ℝ)/(Real.log N)^2

theorem fraction_nn (N d : ℕ) : 0 ≤ fraction N d :=
  div_nonneg (modWeight_nn _) (pow_nonneg (div_nonneg (Real.log_natCast_nonneg _) (by norm_num)) _)

theorem normalizer_nn (N : ℕ) : 0 ≤ normalizer N := by unfold normalizer; positivity

variable {N d W P : ℕ}

theorem total_fraction (hc : logControl) (h : Spacious N W P) :
    ∑ d ∈ tripleModuli N, fraction N d ≤ 28/125 := by
  have hL := h.minL
  have he : 0<N := lt_of_lt_of_le (by decide) h.minN
  have hv := moduli_total hc he
  have hw := pow_le_pow_left₀ (by linarith only [hL] : 0 ≤ 2*scale N+24)
    (show 2*scale N+24 ≤ 2003/1000 * scale N by linarith only [h.logcap]) 3
  unfold fraction
  rw [←sum_div,div_le_iff₀ (pow_pos hL 3)]
  linarith only [hv,hw,pow_pos hL 3]

theorem fraction_level (h : Spacious N W P) (hd : d ∈ tripleModuli N) :
    (levelZ N d:ℝ) ≤ fraction N d * (N:ℝ)^(599/1200:ℝ) := by
  have he : 0<N := lt_of_lt_of_le (by decide) h.minN
  have hd0 : 0<(d:ℝ) := by exact_mod_cast (triple_mod_props hd).1
  have hf : 1 ≤ fraction N d * d := by
    rw [fraction,div_mul_eq_mul_div,le_div_iff₀ (pow_pos h.minL 3),one_mul]
    exact (log_prod_lower he hd).1
  calc
    _ ≤ fraction N d * d * levelZ N d := le_mul_of_one_le_left (Nat.cast_nonneg _) hf
    _ = _ := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (level_prod h hd) (fraction_nn _ _)

/-- Any fixed log-power is absorbed by a fixed power saving. -/
theorem eventually_log_saving {C ε a : ℝ} (hC : 0 < C) (he : 0 < ε) (ha : a < 1) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, C*(N:ℝ)^a*(Real.log N)^k ≤ ε*N := by
  have ht : Tendsto (fun x : ℝ => Real.log x^(k:ℝ)/x^(1-a)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop (k:ℝ) (by linarith : 0<1-a)).tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop 1,
    (ht.comp tendsto_natCast_atTop_atTop).eventually_lt_const (div_pos he hC)] with N hN hv
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  change (Real.log N)^(k:ℝ)/(N:ℝ)^(1-a) < ε/C at hv
  rw [Real.rpow_natCast,div_lt_iff₀ (Real.rpow_pos_of_pos hn _)] at hv
  have hm := mul_le_mul_of_nonneg_right hv.le (Real.rpow_pos_of_pos hn a).le
  rw [mul_assoc,←Real.rpow_add hn,sub_add_cancel,Real.rpow_one] at hm
  have hp := mul_le_mul_of_nonneg_left hm hC.le
  rw [←mul_assoc C (ε/C),mul_div_cancel₀ _ hC.ne'] at hp
  exact le_trans (le_of_eq (by ring)) hp

theorem class_error_eventual (W P : ℕ) {S C ε : ℝ} (hS : 0 < S) (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ d ∈ tripleModuli N,
      S*levelZ N d*(1+Real.log (levelZ N d))^2*(C*Real.sqrt N*(Real.log N)^2)
        ≤ fraction N d * (ε * normalizer N) := by
  filter_upwards [spacious_eventually W P,
    eventually_log_saving (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) hS) hC)
      he (by norm_num : (1199/1200:ℝ)<1) 6] with N h hsmall
  intro d hd
  have hn : 0 < (N:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide) h.minN : 0<N)
  have hlog : 0 < Real.log N := zero_lt_one.trans_le h.minLog
  have hZ : 0 < (levelZ N d:ℝ) := zero_lt_one.trans ((budget_gt h d).trans_le (Nat.le_ceil _))
  have hlZ := Real.log_le_log hZ (by exact_mod_cast (level_support h hd).2.2 : (levelZ N d:ℝ) ≤ N)
  have hl := pow_le_pow_left₀ (show 0 ≤ 1+Real.log (levelZ N d) by
    linarith only [Real.log_natCast_nonneg (levelZ N d)])
    (show 1+Real.log (levelZ N d) ≤ 2*Real.log N by linarith only [hlZ,h.minLog]) 2
  have hf := fraction_nn N d
  have hp : (N:ℝ)^(599/1200:ℝ)*Real.sqrt N=(N:ℝ)^(1199/1200:ℝ) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_add hn]; norm_num
  have hm : 4*S*C*(N:ℝ)^(1199/1200:ℝ)*(Real.log N)^4 ≤ ε * normalizer N := by
    rw [normalizer,←mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hlog)]
    exact le_trans (le_of_eq (by ring)) hsmall
  calc
    _ ≤ S*(fraction N d*(N:ℝ)^(599/1200:ℝ))*(2*Real.log N)^2*(C*Real.sqrt N*(Real.log N)^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left (fraction_level h hd) hS.le)
        hl (sq_nonneg _) (by positivity)) (by positivity)
    _ = fraction N d * (4*S*C*((N:ℝ)^(599/1200:ℝ)*Real.sqrt N)*(Real.log N)^4) := by ring
    _ ≤ _ := by rw [hp]; exact mul_le_mul_of_nonneg_left hm hf

end
end JointChen

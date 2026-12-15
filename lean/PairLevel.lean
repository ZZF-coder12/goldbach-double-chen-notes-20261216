import PairCDF
import ModError

namespace JointChen.Pair
open DoubleChen.PrimeSieve Finset Filter
noncomputable section

def width (N d : ℕ) : ℝ := (999/1000)*(199/100+slack N d)/(9/2)

variable {N W P d : ℕ}

theorem width_bounds (h : Spacious N W P) (hd : d ∈ moduli N) :
    2/5 ≤ width N d ∧ width N d ≤ 9/10 := by
  have hn : 0 < N := lt_of_lt_of_le (by decide) h.minN
  unfold width
  constructor <;> linarith only [slack_nn h.minL hd,slack_le hn h.minL hd]

def height (N d : ℕ) := ⌈Real.exp (width N d * scale N)⌉₊
def budget (N d : ℕ) := Real.exp (9/2 * Real.log (height N d))
def levelZ (N d : ℕ) := ⌈budget N d⌉₊

theorem height_bounds (h : Spacious N W P) (hd : d ∈ moduli N) :
    W ≤ height N d ∧ height N d ≤ cut N ∧
    width N d * scale N ≤ Real.log (height N d) ∧
    Real.log (height N d) ≤ width N d * scale N + 1 := by
  have hL := h.minL
  have lw := mul_le_mul_of_nonneg_right (width_bounds h hd).1 hL.le
  have uw := mul_le_mul_of_nonneg_right (width_bounds h hd).2 hL.le
  have hY : 1 ≤ Real.exp (width N d * scale N) :=
    Real.one_le_exp_iff.mpr (by linarith only [lw,hL])
  have hy : Real.exp (width N d * scale N) ≤ (height N d : ℝ) := Nat.le_ceil _
  have hm : (height N d : ℝ) < Real.exp (width N d * scale N) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hl := Real.log_le_log (Real.exp_pos _) hy
  have hu := plus_one_log hY (lt_of_lt_of_le (Real.exp_pos _) hy) hm.le
  rw [Real.log_exp] at hl hu
  refine ⟨?_,?_,hl,hu⟩
  · by_cases hw : W=0
    · simp [hw]
    have hle : (W:ℝ) ≤ Real.exp (width N d * scale N) := by
      rw [←Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_exp]
      linarith only [h.fixed,lw,hL]
    exact_mod_cast hle.trans hy
  · apply Nat.ceil_le.mpr
    have hcut : 0 < (cut N:ℝ) := by unfold cut; positivity
    rw [←Real.log_le_log_iff (Real.exp_pos _) hcut,Real.log_exp]
    linarith only [(cut_log h).1,uw,hL]

theorem height_log_pos (h : Spacious N W P) (hd : d ∈ moduli N) : 0 < Real.log (height N d) := by
  have hw := (width_bounds h hd).1
  exact lt_of_lt_of_le (mul_pos (by linarith only [hw]) h.minL) (height_bounds h hd).2.2.1

theorem ratio_height (h : Spacious N W P) (hd : d ∈ moduli N) :
    Real.log (cut N) / Real.log (height N d) ≤ 1001/1000 / width N d := by
  have hw : 0 < width N d := by linarith only [(width_bounds h hd).1]
  apply (div_le_div_iff₀ (height_log_pos h hd) hw).mpr
  linarith only [mul_le_mul_of_nonneg_right (cut_log h).2 hw.le,(height_bounds h hd).2.2.1]

theorem budget_gt (h : Spacious N W P) (hd : d ∈ moduli N) : 1 < budget N d :=
  Real.one_lt_exp_iff.mpr (mul_pos (by norm_num) (height_log_pos h hd))

theorem budget_ratio (h : Spacious N W P) (hd : d ∈ moduli N) :
    9/2 ≤ Real.log (budget N d) / Real.log (height N d) := by
  unfold budget
  rw [Real.log_exp,mul_div_cancel_right₀ _ (height_log_pos h hd).ne']

theorem level_prod (h : Spacious N W P) (hd : d ∈ moduli N) :
    (d:ℝ)*levelZ N d ≤ (N:ℝ)^(599/1200:ℝ) := by
  have hn : 0 < N := lt_of_lt_of_le (by decide) h.minN
  have hd0 : 0 < d := (properties hd).1
  have hb := budget_gt h hd
  have hz : budget N d ≤ (levelZ N d:ℝ) := Nat.le_ceil _
  have hz' : (levelZ N d:ℝ) ≤ budget N d+1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hzp : 0 < (levelZ N d:ℝ) := by linarith
  have hzlog := plus_one_log hb.le hzp hz'
  unfold budget at hzlog
  rw [Real.log_exp] at hzlog
  rw [←Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_rpow (by positivity)]
  have hs := (height_bounds h hd).2.2.2
  have heq : Real.log N = 12 * scale N := by unfold scale; ring
  have hs0 : 0 ≤ slack N d * scale N := mul_nonneg (slack_nn h.minL hd) h.minL.le
  have hsl : slack N d * scale N = 4*scale N - Real.log d := by
    rw [slack,sub_mul,div_mul_cancel₀ _ h.minL.ne']
  unfold width at hs
  linarith only [hzlog,hs,hsl,hs0,h.logcap,heq]

theorem level_support (h : Spacious N W P) (hd : d ∈ moduli N) :
    6*d*(P*levelZ N d) ≤ N ∧ 6*d ≤ N ∧ levelZ N d ≤ N := by
  have hn : 0<N := lt_of_lt_of_le (by decide) h.minN
  have hd0 : 1 ≤ d := (properties hd).1
  have hz : 1 ≤ levelZ N d := by
    exact_mod_cast ((budget_gt h hd).le.trans (Nat.le_ceil _))
  have hcap : (6*(P:ℝ)+1)*((d:ℝ)*levelZ N d) ≤ N := calc
    _ ≤ (N:ℝ)^(601/1200:ℝ)*(N:ℝ)^(599/1200:ℝ) :=
      mul_le_mul h.supp (level_prod h hd) (by positivity) (by positivity)
    _ = _ := by rw [←Real.rpow_add (by positivity)]; norm_num
  have hn' : (6*P+1)*(d*levelZ N d) ≤ N := by exact_mod_cast hcap
  have hm : 6*d*(P*levelZ N d) ≤ N := by nlinarith only [hn',Nat.zero_le (d*levelZ N d)]
  have hv : levelZ N d ≤ N :=
    (Nat.le_mul_of_pos_left _ hd0).trans ((Nat.le_mul_of_pos_left _ (by omega : 0<6*P+1)).trans hn')
  have h6 : 6*d ≤ N := by
    have ht : 6*d ≤ (d:ℕ)*levelZ N d := by
      have h6z : (6:ℝ) ≤ levelZ N d := by
        have h1 := (height_bounds h hd).2.2.1
        have h2 := mul_le_mul_of_nonneg_right (width_bounds h hd).1 h.minL.le
        apply le_trans _ (Nat.le_ceil (budget N d))
        exact le_trans (by linarith only [h1,h2,h.logcap])
          (Real.add_one_le_exp (9/2 * Real.log (height N d)))
      rw [mul_comm 6]
      exact Nat.mul_le_mul_left d (by exact_mod_cast h6z)
    exact ht.trans ((Nat.le_mul_of_pos_left _ (by omega : 0<6*P+1)).trans hn')
  exact ⟨hm,h6,hv⟩
theorem mass_level (h : Spacious N W P) (hd : d ∈ moduli N) :
    (levelZ N d:ℝ) ≤ mass N d * (N:ℝ)^(599/1200:ℝ) := by
  have he : 0<N := lt_of_lt_of_le (by decide) h.minN
  have hd0 : 0<(d:ℝ) := by exact_mod_cast (properties hd).1
  have hf : 1 ≤ mass N d * d := by
    linarith only [mass_times he h.minL hd,slack_le he h.minL hd]
  calc
    _ ≤ mass N d * d * levelZ N d := le_mul_of_one_le_left (Nat.cast_nonneg _) hf
    _ = _ := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (level_prod h hd) (mass_nn _ _)

theorem class_error_eventual (W P : ℕ) {S C ε : ℝ} (hS : 0 < S) (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ d ∈ moduli N,
      S*levelZ N d*(1+Real.log (levelZ N d))^2*(C*Real.sqrt N*(Real.log N)^2)
        ≤ mass N d * (ε * normalizer N) := by
  filter_upwards [spacious_eventually W P,
    eventually_log_saving (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) hS) hC)
      he (by norm_num : (1199/1200:ℝ)<1) 6] with N h hsmall
  intro d hd
  have hn : 0 < (N:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide) h.minN : 0<N)
  have hlog : 0 < Real.log N := zero_lt_one.trans_le h.minLog
  have hZ : 0 < (levelZ N d:ℝ) := zero_lt_one.trans ((budget_gt h hd).trans_le (Nat.le_ceil _))
  have hlZ := Real.log_le_log hZ (by exact_mod_cast (level_support h hd).2.2 : (levelZ N d:ℝ) ≤ N)
  have hl := pow_le_pow_left₀ (show 0 ≤ 1+Real.log (levelZ N d) by
    linarith only [Real.log_natCast_nonneg (levelZ N d)])
    (show 1+Real.log (levelZ N d) ≤ 2*Real.log N by linarith only [hlZ,h.minLog]) 2
  have hf := mass_nn N d
  have hp : (N:ℝ)^(599/1200:ℝ)*Real.sqrt N=(N:ℝ)^(1199/1200:ℝ) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_add hn]; norm_num
  have hm : 4*S*C*(N:ℝ)^(1199/1200:ℝ)*(Real.log N)^4 ≤ ε * normalizer N := by
    rw [normalizer,←mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hlog)]
    exact le_trans (le_of_eq (by ring)) hsmall
  calc
    _ ≤ S*(mass N d*(N:ℝ)^(599/1200:ℝ))*(2*Real.log N)^2*(C*Real.sqrt N*(Real.log N)^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left (mass_level h hd) hS.le)
        hl (sq_nonneg _) (by positivity)) (by positivity)
    _ = mass N d * (4*S*C*((N:ℝ)^(599/1200:ℝ)*Real.sqrt N)*(Real.log N)^4) := by ring
    _ ≤ _ := by rw [hp]; exact mul_le_mul_of_nonneg_left hm hf


theorem price (h : Spacious N W P) (hd : d ∈ moduli N) :
    slack N d * (137/50 * (101/100) * (1001/1000 / width N d)^2 / d.totient) ≤
      mass N d * Grid.rate (slack N d) := by
  have he : 0<N := lt_of_lt_of_le (by decide) h.minN
  have hm := mass_nn N d
  have hp : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (properties hd).1
  have hx := slack_nn h.minL hd
  have hr : 0 < 3-slack N d := by linarith only [slack_le he h.minL hd]
  have hs : 0 < 199/100+slack N d := by positivity
  have hc := mul_le_mul_of_nonneg_left (totient_upper h.huge hd) hm
  have hu := (mass_times he h.minL hd).trans hc
  have hw := mul_le_mul_of_nonneg_left hu hx
  have hpos := mul_nonneg hx (mul_nonneg hm hp.le)
  unfold width Grid.rate
  field_simp
  linarith only [hw,hpos]

end
end JointChen.Pair

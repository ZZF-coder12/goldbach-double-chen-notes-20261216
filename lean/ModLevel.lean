import ModPrice
import DoubleChenBetaScale

namespace JointChen
open DoubleChen.PrimeSieve Finset Filter
noncomputable section

def height (N d : ℕ) := ⌈Real.exp (width N d * scale N)⌉₊
def budget (N d : ℕ) := Real.exp (9/2 * Real.log (height N d))
def levelZ (N d : ℕ) := ⌈budget N d⌉₊

structure Spacious (N W P : ℕ) : Prop where
  huge : 1000^12 ≤ N
  logcap : 10000 ≤ scale N
  fixed : 5*Real.log W ≤ scale N
  supp : 6*(P:ℝ)+1 ≤ (N:ℝ)^(601/1200:ℝ)

theorem spacious_eventually (W P : ℕ) : ∀ᶠ N : ℕ in atTop, Spacious N W P := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<601/1200)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1000^12),hlog.eventually_ge_atTop 120000,
    hlog.eventually_ge_atTop (60*Real.log W),hpow.eventually_ge_atTop (6*(P:ℝ)+1)] with N h1 h2 h3 h4
  change 120000 ≤ Real.log N at h2
  change 60*Real.log W ≤ Real.log N at h3
  exact ⟨h1,by unfold scale; linarith,by unfold scale; linarith,h4⟩

variable {N W P d : ℕ}

theorem Spacious.minN (h : Spacious N W P) : 12 ≤ N := by
  exact le_trans (by norm_num : 12 ≤ 1000^12) h.huge

theorem Spacious.minL (h : Spacious N W P) : 0 < scale N := by linarith only [h.logcap]
theorem Spacious.minLog (h : Spacious N W P) : 1 ≤ Real.log N := by
  have := h.logcap
  unfold scale at this
  linarith

theorem scale_exp (h : 0<N) : Real.exp (scale N) = (N:ℝ)^(1/12:ℝ) := by
  rw [Real.rpow_def_of_pos (by positivity)]
  unfold scale
  congr 1
  ring

theorem plus_one_log {a b : ℝ} (ha : 1 ≤ a) (hb : 0 < b) (h : b ≤ a+1) :
    Real.log b ≤ Real.log a + 1 := by
  have he := Real.log_le_log hb (show b ≤ a * 2 by linarith)
  rw [Real.log_mul (by linarith) (by norm_num)] at he
  linarith only [he,Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]

theorem cut_log (h : Spacious N W P) :
    scale N ≤ Real.log (cut N) ∧ Real.log (cut N) ≤ 1001/1000 * scale N := by
  have hn : 0<N := lt_of_lt_of_le (by decide) h.minN
  have hu : 1 ≤ Real.exp (scale N) := Real.one_le_exp_iff.mpr h.minL.le
  have he : Real.exp (scale N) < (cut N:ℝ) := by
    rw [scale_exp hn]
    unfold cut
    push_cast
    exact Nat.lt_floor_add_one _
  have hf : (cut N:ℝ) ≤ Real.exp (scale N)+1 := by
    rw [scale_exp hn]
    unfold cut
    push_cast
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  have h1 := Real.log_le_log (Real.exp_pos _) he.le
  have h2 := plus_one_log hu (lt_of_lt_of_le (Real.exp_pos _) he.le) hf
  rw [Real.log_exp] at h1 h2
  exact ⟨h1,by linarith only [h2,h.logcap]⟩

theorem height_bounds (h : Spacious N W P) (d : ℕ) :
    W ≤ height N d ∧ height N d ≤ cut N ∧
    width N d * scale N ≤ Real.log (height N d) ∧
    Real.log (height N d) ≤ width N d * scale N + 1 := by
  have hL := h.minL
  have lw := mul_le_mul_of_nonneg_right (width_bounds N d).1 hL.le
  have uw := mul_le_mul_of_nonneg_right (width_bounds N d).2 hL.le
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

theorem height_log_pos (h : Spacious N W P) (d : ℕ) : 0 < Real.log (height N d) := by
  have hw := (width_bounds N d).1
  exact lt_of_lt_of_le (mul_pos (by linarith only [hw]) h.minL) (height_bounds h d).2.2.1

theorem ratio_height (h : Spacious N W P) (d : ℕ) :
    Real.log (cut N) / Real.log (height N d) ≤ 1001/1000 / width N d := by
  have hw : 0 < width N d := by linarith only [(width_bounds N d).1]
  apply (div_le_div_iff₀ (height_log_pos h d) hw).mpr
  linarith only [mul_le_mul_of_nonneg_right (cut_log h).2 hw.le,(height_bounds h d).2.2.1]

theorem budget_gt (h : Spacious N W P) (d : ℕ) : 1 < budget N d :=
  Real.one_lt_exp_iff.mpr (mul_pos (by norm_num) (height_log_pos h d))

theorem budget_ratio (h : Spacious N W P) (d : ℕ) :
    9/2 ≤ Real.log (budget N d) / Real.log (height N d) := by
  unfold budget
  rw [Real.log_exp,mul_div_cancel_right₀ _ (height_log_pos h d).ne']

theorem level_prod (h : Spacious N W P) (hd : d ∈ tripleModuli N) :
    (d:ℝ)*levelZ N d ≤ (N:ℝ)^(599/1200:ℝ) := by
  have hn : 0 < N := lt_of_lt_of_le (by decide) h.minN
  have hd0 : 0 < d := (triple_mod_props hd).1
  have hb := budget_gt h d
  have hz : budget N d ≤ (levelZ N d:ℝ) := Nat.le_ceil _
  have hz' : (levelZ N d:ℝ) ≤ budget N d+1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hzp : 0 < (levelZ N d:ℝ) := by linarith
  have hzlog := plus_one_log hb.le hzp hz'
  unfold budget at hzlog
  rw [Real.log_exp] at hzlog
  rw [←Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_rpow (by positivity)]
  have hs := (height_bounds h d).2.2.2
  have heq : Real.log N = 12 * scale N := by unfold scale; ring
  unfold width at hs
  split at hs
  · next hw => linarith only [hzlog,hs,hw,h.logcap,heq]
  · linarith only [hzlog,hs,log_le_five hd,h.logcap,heq]

theorem level_support (h : Spacious N W P) (hd : d ∈ tripleModuli N) :
    6*d*(P*levelZ N d) ≤ N ∧ 6*d ≤ N ∧ levelZ N d ≤ N := by
  have hn : 0<N := lt_of_lt_of_le (by decide) h.minN
  have hd0 : 1 ≤ d := (triple_mod_props hd).1
  have hz : 1 ≤ levelZ N d := by
    exact_mod_cast ((budget_gt h d).le.trans (Nat.le_ceil _))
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
        have h1 := (height_bounds h d).2.2.1
        have h2 := mul_le_mul_of_nonneg_right (width_bounds N d).1 h.minL.le
        apply le_trans _ (Nat.le_ceil (budget N d))
        exact le_trans (by linarith only [h1,h2,h.logcap])
          (Real.add_one_le_exp (9/2 * Real.log (height N d)))
      rw [mul_comm 6]
      exact Nat.mul_le_mul_left d (by exact_mod_cast h6z)
    exact ht.trans ((Nat.le_mul_of_pos_left _ (by omega : 0<6*P+1)).trans hn')
  exact ⟨hm,h6,hv⟩

end
end JointChen

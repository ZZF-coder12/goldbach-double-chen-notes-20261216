import PairHits
import MassBridge

namespace JointChen.Pair
open DoubleChen.PrimeSieve Finset Filter
noncomputable section
open scoped Classical

variable {N d : ℕ}

theorem height_factors (h : Spacious N w0Const P0Const) (hd : d ∈ moduli N) :
    ∀ q ∈ d.primeFactors, height N d ≤ q := by
  intro q hq
  have hp := (mem_filter.mp (pool hd hq)).2.2
  exact (height_bounds h hd).2.1.trans (le_of_not_gt fun hlt => hp.not_ge (below_cut_iff.mp hlt))

theorem ratio_euler (h : Spacious N w0Const P0Const) (hd : d ∈ moduli N) :
    Vbig N (height N d) ≤ (101/100 * (1001/1000 / width N d)^2) * Vbig N (cut N) := by
  obtain ⟨hw,hy,_,_⟩ := height_bounds h hd
  have hr := Vbig_ratio_le (n:=N) hw hy
  have hs := pow_le_pow_left₀ (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))
    (ratio_height h hd) 2
  exact (div_le_iff₀ (Vbig_pos N (cut N))).mp (hr.trans (mul_le_mul_of_nonneg_left hs (by norm_num)))

theorem price_principal (h : Spacious N w0Const P0Const) (hd : d ∈ moduli N) :
    slack N d * (mainMass N/d.totient * (Vsmall N*Vbig N (height N d)*(137/50))) ≤
      principal N * (mass N d * Grid.rate (slack N d)) := by
  have hr := mul_le_mul_of_nonneg_left (ratio_euler h hd)
    (show 0 ≤ slack N d * (mainMass N/d.totient * Vsmall N * (137/50)) from
      mul_nonneg (slack_nn h.minL hd)
        (mul_nonneg (mul_nonneg (div_nonneg (mainMass_nn N) (Nat.cast_nonneg _))
          (Vsmall_nn N)) (by norm_num)))
  have hb := mul_le_mul_of_nonneg_left (price h hd) (principal_nn N)
  unfold principal at hb ⊢
  simp only [div_eq_mul_inv] at hr hb ⊢
  linarith only [hr,hb]

theorem row_subset (h : Spacious N w0Const P0Const) (hd : d ∈ moduli N)
    {b : Bool} {a : ℕ} (ha : a ∈ rowHits N b d) :
    logMass (rowHits N b d) ≤ Upper.siftedMass N d a (height N d) := by
  apply mass_mono
  intro p hp
  obtain ⟨hb,hs⟩ := mem_filter.mp (mem_filter.mp hp).1
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hb,row_congruent hp ha⟩,fun q hq h5 hy =>
    hs q hq h5 (hy.trans_le (height_bounds h hd).2.1)⟩

theorem weighted_rows (hGRH : ProgressionGRH) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ b : Bool, ∀ d ∈ moduli N,
      slack N d * logMass (rowHits N b d) ≤
        principal N * (mass N d * Grid.rate (slack N d)) + mass N d * (2 * ε * normalizer N) := by
  obtain ⟨C,hC,hbound⟩ := Upper.combined_upper hGRH
  filter_upwards [spacious_eventually w0Const P0Const,
    class_error_eventual w0Const P0Const factorCost_pos hC he] with N h herr
  intro b d hd
  have hn : 0<N := lt_of_lt_of_le (by decide) h.minN
  have hs := slack_nn h.minL hd
  have hs2 := slack_le hn h.minL hd
  have hmn := mass_nn N d
  have hnc := normalizer_nn N
  by_cases hne : (rowHits N b d).Nonempty
  · obtain ⟨a,ha⟩ := hne
    obtain ⟨hP,h6,_⟩ := level_support h hd
    have hb := hbound N d a (height N d) (levelZ N d) (budget N d) h.minN h.minLog
      (height_bounds h hd).1 (budget_gt h hd) (budget_ratio h hd) (Nat.le_ceil _) hP
      (properties hd).1 (six_coprime hd h.huge) (prime_coprime ha hd h6) (height_factors h hd)
    have hl := mul_le_mul_of_nonneg_left ((row_subset h hd ha).trans hb) hs
    rw [mul_add] at hl
    apply hl.trans
    apply add_le_add (price_principal h hd)
    exact (mul_le_mul_of_nonneg_left (herr d hd) hs).trans
      ((mul_le_mul_of_nonneg_right hs2 (mul_nonneg hmn (mul_nonneg he.le hnc))).trans_eq (by ring))
  · rw [not_nonempty_iff_eq_empty.mp hne,logMass,sum_empty,mul_zero]
    have h0 : 0 ≤ Grid.rate (slack N d) := by
      simpa [Grid.rate] using Grid.rate_increasing (le_refl 0) hs2 hs
    exact add_nonneg (mul_nonneg (principal_nn N) (mul_nonneg hmn h0)) (by positivity)

theorem heavy_six_le (hGRH : ProgressionGRH) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (N%6=0 ∨ N%6=4) → ∀ b : Bool,
      12 * logMass (heavySix N b) ≤ principal N * (113/50) + 4 * ε * normalizer N := by
  filter_upwards [weighted_rows hGRH he, spacious_eventually w0Const P0Const,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1200000]
    with N hrow h hlog
  intro ha b
  change 1200000 ≤ Real.log N at hlog
  have hl : 100000 ≤ scale N := by unfold scale; linarith only [hlog]
  have hn : 0<N := lt_of_lt_of_le (by decide) h.minN
  have hq := (weighted_heavy h.minN h.minL ha b).trans (sum_le_sum (hrow b))
  rw [sum_add_distrib,←mul_sum,←sum_mul] at hq
  have hu := mul_le_mul_of_nonneg_left (total_price mass_control hn hl) (principal_nn N)
  have ht := mul_le_mul_of_nonneg_right (total_mass mass_control hn hl)
    (mul_nonneg (by positivity : 0 ≤ 2*ε) (normalizer_nn N))
  linarith only [hq,hu,ht]

theorem base_tight (hGRH : ProgressionGRH) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, smallMain / 8 * normalizer N ≤ principal N/3 ∧
      236/625 * principal N ≤ logMass (bandSet N) + ε * normalizer N := by
  obtain ⟨C,hC,hbound⟩ := combined_lower_tight hGRH
  filter_upwards [spacious_eventually w0Const P0Const, cut_ge_eventually w0Const,
    usable_scale P0Const (mul_pos factorCost_pos hC) he] with N h hy hs
  obtain ⟨_,hyN,hD,hr,hZ,hP,herr⟩ := hs
  have hbase := hbound N _ _ _ h.minN h.minLog hy hD hr hZ hP
  have hl := sq_pos_of_pos (zero_lt_one.trans_le h.minLog)
  have he' : smallCost*level N*(1+Real.log (level N))^2*(C*Real.sqrt N*(Real.log N)^2)
      ≤ ε * normalizer N := by
    rw [normalizer,←mul_div_assoc,le_div_iff₀ hl]
    exact le_trans (le_of_eq (by ring)) herr
  refine ⟨principal_size h.minN hy hyN,?_⟩
  have heq : logMass (bandSet N) = siftedMass N (cut N) := rfl
  rw [heq,principal]
  linarith only [he',hbase]

theorem retained_six_lower (hGRH : ProgressionGRH) :
    ∀ᶠ N : ℕ in atTop, (N%6=0 ∨ N%6=4) →
      smallMain / 4000 * normalizer N ≤ logMass (retainedSix N) := by
  have he : 0 < smallMain/100000 := div_pos smallMain_pos (by norm_num)
  filter_upwards [base_tight hGRH he, heavy_six_le hGRH he] with N hbase hh
  intro ha
  linarith only [hbase.1,hbase.2,retained_six_split N,hh ha true,hh ha false,
    mul_nonneg smallMain_pos.le (normalizer_nn N)]

end
end JointChen.Pair

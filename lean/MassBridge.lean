import HitMass
import BoundUpper

namespace JointChen
open DoubleChen.PrimeSieve Finset Filter
noncomputable section
open scoped Classical

def principal (N : ℕ) := mainMass N * (Vsmall N * Vbig N (cut N))

theorem mass_control : logControl :=
  fun n hn => ⟨mertensM1_ge n hn,mertensM1_le n hn⟩

theorem factorCost_pos : 0 < smallCost := by
  have hc : 0 < (DoubleChen.PrimeSieve.smallPrimes.powerset.card:ℝ) := by
    rw [card_powerset]; positivity
  exact mul_pos hc (by positivity)

theorem mainMass_nn (N : ℕ) : 0 ≤ mainMass N := by
  exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast (show N/3≤2*N/3 by omega))) (by norm_num)

theorem Vsmall_nn (N : ℕ) : 0 ≤ Vsmall N :=
  (show (0:ℝ) ≤ (1/3:ℝ)^DoubleChen.PrimeSieve.smallPrimes.card by positivity).trans (Vsmall_ge_const N)

theorem principal_nn (N : ℕ) : 0 ≤ principal N :=
  mul_nonneg (mainMass_nn N) (mul_nonneg (Vsmall_nn N) (Vbig_pos N _).le)

theorem principal_size {N : ℕ} (hN : 12 ≤ N) (hy : w0Const ≤ cut N) (hyN : cut N ≤ N) :
    smallMain / 8 * normalizer N ≤ principal N / 3 := by
  have hM : (N:ℝ)/8 ≤ mainMass N := by
    have hnat : N + 4*(N/3) ≤ 4*(2*N/3) := by omega
    have hr : (N:ℝ)+4*((N/3:ℕ):ℝ) ≤ 4*((2*N/3:ℕ):ℝ) := by exact_mod_cast hnat
    unfold mainMass; linarith only [hr]
  have hL : 0<Real.log (cut N:ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < cut N by have := w0Const_ge; omega))
  have hLN := Real.log_le_log (by exact_mod_cast (show 0<cut N by have := w0Const_ge; omega))
    (by exact_mod_cast hyN : (cut N:ℝ)≤N)
  have hq := div_le_div_of_nonneg_left smallMain_pos.le (sq_pos_of_pos hL) (pow_le_pow_left₀ hL.le hLN 2)
  have hm := mul_le_mul hM (hq.trans (euler_lower N _ hy))
    (div_nonneg smallMain_pos.le (sq_nonneg _)) (mainMass_nn N)
  unfold normalizer principal
  convert hm using 1 <;> ring

theorem base_estimate (hGRH : ProgressionGRH) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, smallMain / 8 * normalizer N ≤ principal N/3 ∧
      principal N/3 ≤ logMass (bandSet N) + ε * normalizer N := by
  obtain ⟨C,hC,hbound⟩ := combined_lower_precise hGRH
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
  rw [heq,principal,mul_div_assoc]
  exact hbase.trans (add_le_add le_rfl he')

variable {N d : ℕ}

theorem mod_coprime (h : Spacious N w0Const P0Const) (hd : d ∈ tripleModuli N) :
    Nat.Coprime 6 d := by
  apply Nat.coprime_of_dvd
  intro r hr h6 hrd
  have hr0 := hr.mem_primeFactors hrd (Nat.ne_of_gt (triple_mod_props hd).1)
  have hbig := factor_large h.huge hd hr0
  have hsmall := Nat.le_of_dvd (by decide : 0<6) h6
  omega

theorem height_factors (h : Spacious N w0Const P0Const) (hd : d ∈ tripleModuli N) :
    ∀ q ∈ d.primeFactors, height N d ≤ q := by
  intro q hq
  have hp := (mem_filter.mp (factors_subset hd hq)).2.2
  exact (height_bounds h d).2.1.trans (le_of_not_gt fun hlt => hp.not_ge (below_cut_iff.mp hlt))

theorem ratio_euler (h : Spacious N w0Const P0Const) (d : ℕ) :
    Vbig N (height N d) ≤ (101/100 * (1001/1000 / width N d)^2) * Vbig N (cut N) := by
  obtain ⟨hw,hy,_,_⟩ := height_bounds h d
  have hr := Vbig_ratio_le (n:=N) hw hy
  have hs := pow_le_pow_left₀ (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))
    (ratio_height h d) 2
  exact (div_le_iff₀ (Vbig_pos N (cut N))).mp (hr.trans (mul_le_mul_of_nonneg_left hs (by norm_num)))

theorem class_principal (h : Spacious N w0Const P0Const) (hd : d ∈ tripleModuli N) :
    mainMass N/d.totient * (Vsmall N*Vbig N (height N d)*(137/50)) ≤
      fraction N d * (25 * principal N) := by
  have hr := mul_le_mul_of_nonneg_left (ratio_euler h d)
    (show 0 ≤ mainMass N/d.totient * Vsmall N * (137/50) from
      mul_nonneg (mul_nonneg (div_nonneg (mainMass_nn N) (Nat.cast_nonneg _)) (Vsmall_nn N)) (by norm_num))
  have hb := mul_le_mul_of_nonneg_left (price_bound h.huge hd h.minL) (principal_nn N)
  unfold principal at hb ⊢
  unfold fraction
  simp only [div_eq_mul_inv] at hr hb ⊢
  linarith only [hr,hb]

theorem row_subset (h : Spacious N w0Const P0Const) {b : Bool} {a : ℕ}
    (ha : a ∈ rowHits N b d) :
    logMass (rowHits N b d) ≤ Upper.siftedMass N d a (height N d) := by
  apply mass_mono
  intro p hp
  obtain ⟨hb,hs⟩ := mem_filter.mp (mem_filter.mp hp).1
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hb,row_congruent hp ha⟩,fun q hq h5 hy =>
    hs q hq h5 (hy.trans_le (height_bounds h d).2.1)⟩

theorem rows_estimate (hGRH : ProgressionGRH) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ b : Bool, ∀ d ∈ tripleModuli N,
      logMass (rowHits N b d) ≤ fraction N d * (25*principal N + ε*normalizer N) := by
  obtain ⟨C,hC,hbound⟩ := Upper.combined_upper hGRH
  filter_upwards [spacious_eventually w0Const P0Const,
    class_error_eventual w0Const P0Const factorCost_pos hC he] with N h herr
  intro b d hd
  by_cases hne : (rowHits N b d).Nonempty
  · obtain ⟨a,ha⟩ := hne
    obtain ⟨hP,h6,_⟩ := level_support h hd
    have hb := hbound N d a (height N d) (levelZ N d) (budget N d) h.minN h.minLog
      (height_bounds h d).1 (budget_gt h d) (budget_ratio h d) (Nat.le_ceil _) hP
      (triple_mod_props hd).1 (mod_coprime h hd) (row_prime_coprime ha hd h6) (height_factors h hd)
    rw [mul_add]
    exact (row_subset h ha).trans (hb.trans (add_le_add (class_principal h hd) (herr d hd)))
  · rw [not_nonempty_iff_eq_empty.mp hne,logMass,sum_empty]
    exact mul_nonneg (fraction_nn N d) (add_nonneg (mul_nonneg (by norm_num) (principal_nn N))
      (mul_nonneg he.le (normalizer_nn N)))

theorem retained_lower (hGRH : ProgressionGRH) :
    ∀ᶠ N : ℕ in atTop, (N%6=0 ∨ N%6=4) →
      smallMain / 400 * normalizer N ≤ logMass (retained N) := by
  have he : 0 < smallMain/1000 := div_pos smallMain_pos (by norm_num)
  filter_upwards [base_estimate hGRH he, rows_estimate hGRH he, spacious_eventually w0Const P0Const]
    with N hbase hrow h
  intro ha
  let B := 25*principal N + smallMain/1000*normalizer N
  have hb : 0 ≤ B := add_nonneg (mul_nonneg (by norm_num) (principal_nn N))
    (mul_nonneg he.le (normalizer_nn N))
  have hu (b : Bool) : 35 * logMass (heavy N b) ≤ 28/125 * B := by
    have hs := (heavy_dominated h.minN ha b).trans (sum_le_sum (hrow b))
    rw [←sum_mul] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right (total_fraction mass_control h) hb)
  have hu₁ := hu true
  have hu₂ := hu false
  dsimp [B] at hu₁ hu₂
  linarith only [hbase.1,hbase.2,retained_split N,hu₁,hu₂,mul_nonneg smallMain_pos.le (normalizer_nn N)]

end
end JointChen

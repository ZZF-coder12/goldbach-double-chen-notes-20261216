import FourToTwo

namespace JointChen
open Finset Filter DoubleChen.PrimeSieve
noncomputable section
open scoped Classical

namespace Switch

theorem band_log_lower {N : ℕ} (hN : 12 ≤ N)
    (hn : 1001 * Real.log 4 ≤ Real.log N) :
    (bandSet N).card * Real.log N ≤ (1001 / 1000 : ℝ) * logMass (bandSet N) := by
  have H (p) (hp : p ∈ bandSet N) :
      Real.log N ≤ (1001 / 1000 : ℝ) * Real.log p := by
    obtain ⟨hl,_,hpr,_⟩ := band_data hp
    have h : N ≤ 4*p := by omega
    have hh := Real.log_le_log (by exact_mod_cast (show 0<N by omega) : (0:ℝ)<N)
      (show (N:ℝ) ≤ 4*p by exact_mod_cast h)
    rw [Real.log_mul (by norm_num) (by exact_mod_cast hpr.pos.ne')] at hh
    linarith only [hn,hh]
  have h := sum_le_sum H
  rw [sum_const,nsmul_eq_mul,←mul_sum] at h
  exact h

theorem four_surplus (hGRH : ProgressionGRH) :
    ∀ᶠ N : ℕ in atTop, (N%6=0 ∨ N%6=4) →
      3/200 * ((bandSet N).card:ℝ) * Real.log N +
        Fine.smallMain/20000 * normalizer N ≤ logMass (keep N) := by
  have he : 0 < Fine.smallMain/1000000 := div_pos Fine.smallMain_pos (by norm_num)
  filter_upwards [fine_baseline hGRH he,many_upper hGRH he,eventually_ge_atTop 12,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (1001 * Real.log 4)] with N hb hu h12 hlog
  intro ha
  linarith only [hb.1,hb.2,keep_split N,hu ha true,hu ha false,band_log_lower h12 hlog,
    mul_nonneg Fine.smallMain_pos.le (normalizer_nn N)]

open DoubleChen in
theorem keep_within {N : ℕ} (hn : 12 ≤ N) (ha : N%6=0 ∨ N%6=4) :
    ((keep N).card:ℝ) ≤ ((bandSet N ∩ cleanAt 4 N).card:ℝ) + 28*(N:ℝ)^(11/12:ℝ) := by
  have hs : keep N ∪ cleanRough N ⊆ candidates rough N := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · exact band_rough hn ha (keep_sub N h)
    · exact (mem_filter.mp h).1
  have hc : keep N ∩ cleanRough N ⊆ bandSet N ∩ cleanAt 4 N := by
    intro p hp
    exact mem_inter.mpr ⟨keep_sub N (mem_inter.mp hp).1,keep_clean N hp⟩
  have hcard : (keep N).card + (cleanRough N).card ≤
      (candidates rough N).card + (bandSet N ∩ cleanAt 4 N).card := by
    rw [←card_union_add_card_inter]
    exact Nat.add_le_add (card_le_card hs) (card_le_card hc)
  have hb := (Nat.cast_le (α:=ℝ)).mpr hcard
  push_cast at hb
  linarith only [hb,clean_loss hn]

end Switch

/-- After discarding all the exceptional square and gcd cases, the four-factor
points still outnumber three in every two hundred primes of the sifted band,
with a positive surplus on the scale of the target. -/
theorem four_proportion (hGRH : ProgressionGRH) :
    ∀ᶠ N : ℕ in atTop, (N%6=0 ∨ N%6=4) →
      3/200 * ((bandSet N).card:ℝ) + Fine.smallMain/40000 * N / (Real.log N)^3 ≤
        ((bandSet N ∩ cleanAt 4 N).card:ℝ) := by
  have he : 0 < Fine.smallMain/40000 := div_pos Fine.smallMain_pos (by norm_num)
  filter_upwards [Switch.four_surplus hGRH,eventually_ge_atTop 12,
    eventually_log_saving (by norm_num : (0:ℝ)<28) he (by norm_num : (11/12:ℝ)<1) 3]
    with N H h12 herr
  intro ha
  have hl := Real.log_pos (by exact_mod_cast (show 1<N by omega) : 1 < (N:ℝ))
  have h := (H ha).trans ((Transfer.log_le (Switch.keep_sub N)).trans
    (mul_le_mul_of_nonneg_right
      (Switch.keep_within h12 ha) hl.le))
  have h' := mul_le_mul_of_nonneg_right h (sq_pos_of_pos hl).le
  rw [normalizer,add_mul,mul_assoc (Fine.smallMain/20000),
    div_mul_cancel₀ _ (sq_pos_of_pos hl).ne'] at h'
  rw [add_comm,←le_sub_iff_add_le,div_le_iff₀ (pow_pos hl 3)]
  linarith only [h',herr]

end
end JointChen

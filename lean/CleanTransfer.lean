import Seven

namespace JointChen.Transfer
open Finset Filter DoubleChen
noncomputable section
open scoped Classical

theorem card_bound {N : ℕ} {k : ℕ} {T : Finset ℕ}
    (hsub : T ⊆ bandSet N) (hclean : T ∩ cleanRough N ⊆ cleanAt k N) (hN : 12 ≤ N) (ha : N%6=0 ∨ N%6=4) :
    T.card ≤ ((cleanAt k N).card:ℝ) + 28*(N:ℝ)^(11/12:ℝ) := by
  have hs : T ∪ cleanRough N ⊆ candidates rough N := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · exact band_rough hN ha (hsub h)
    · exact (mem_filter.mp h).1
  have hcard : T.card + (cleanRough N).card ≤
      (candidates rough N).card + (cleanAt k N).card := by
    rw [←card_union_add_card_inter]
    exact Nat.add_le_add (card_le_card hs) (card_le_card hclean)
  have hb := (Nat.cast_le (α:=ℝ)).mpr hcard
  push_cast at hb
  linarith only [hb,clean_loss hN]

theorem log_le {N : ℕ} {T : Finset ℕ} (hsub : T ⊆ bandSet N) :
    logMass T ≤ T.card * Real.log N := by
  have hm (p) (hp : p ∈ T) : Real.log p ≤ Real.log N := by
    obtain ⟨_,hu,hpr,_⟩ := band_data (hsub hp)
    exact Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast (by omega : p≤N))
  exact (sum_le_sum hm).trans_eq (by rw [sum_const,nsmul_eq_mul])

theorem from_weight (k : ℕ) (T : ℕ → Finset ℕ)
    (hsub : ∀ N, T N ⊆ bandSet N)
    (hclean : ∀ N, T N ∩ cleanRough N ⊆ cleanAt k N)
    {c : ℝ} (hc : 0 < c)
    (hs : ∀ᶠ N : ℕ in atTop, (N%6=0 ∨ N%6=4) →
      c * normalizer N ≤ logMass (T N)) :
    lower (fun N => (cleanAt k N).card) := by
  have he : 0 < c/2 := half_pos hc
  have hh := eventually_log_saving (by norm_num : (0:ℝ)<28) he (by norm_num : (11/12:ℝ)<1) 3
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (hs.and (hh.and (eventually_ge_atTop 12)))
  refine ⟨c/2,he,N₀,(hN₀ N₀ le_rfl).2.2,?_⟩
  intro N hN ha
  obtain ⟨hl,herr,h₁₂⟩ := hN₀ N hN
  have hlog := Real.log_pos (by exact_mod_cast (show 1<N by omega) : 1 < (N:ℝ))
  have hb := ((hl ha).trans (log_le (hsub N))).trans
    (mul_le_mul_of_nonneg_right (card_bound (hsub N) (hclean N) h₁₂ ha) hlog.le)
  rw [normalizer,←mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hlog)] at hb
  rw [div_le_iff₀ (pow_pos hlog 3)]
  linarith only [hb,herr]

end
end JointChen.Transfer

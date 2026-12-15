import HitMass
import DoubleChenCleanRough

namespace JointChen
open Finset DoubleChen Filter
noncomputable section
open scoped Classical

/-- Clean candidates with at most k prime factors on each side. -/
def cleanAt (k N : ℕ) := (cleanRough N).filter fun p =>
  (p+2).primeFactorsList.length ≤ k ∧ (N-p).primeFactorsList.length ≤ k

theorem cleanAt_iff {p k N : ℕ} (hk : k ≤ 11) :
    p ∈ cleanAt k N ↔
      p ∈ Icc (N/3) (2*N/3) ∧ p.Prime ∧
      (1 < p+2 ∧ N < (p+2).minFac^12) ∧ (1 < N-p ∧ N < (N-p).minFac^12) ∧
      Squarefree (p+2) ∧ Squarefree (N-p) ∧ (p+2).Coprime (N-p) ∧
      (p+2).primeFactorsList.length ≤ k ∧ (N-p).primeFactorsList.length ≤ k := by
  constructor
  · intro h
    obtain ⟨h,ha,hb⟩ := mem_filter.mp h
    obtain ⟨h,hs,ht,hc,_,_⟩ := mem_filter.mp h
    obtain ⟨hi,hp,hl,hr⟩ := mem_filter.mp h
    exact ⟨hi,hp,hl,hr,hs,ht,hc,ha,hb⟩
  · rintro ⟨hi,hp,hl,hr,hs,ht,hc,ha,hb⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hi,hp,hl,hr⟩,
      hs,ht,hc,ha.trans hk,hb.trans hk⟩,ha,hb⟩

theorem retained_subset {N : ℕ} : retained N ∩ cleanRough N ⊆ cleanAt 7 N := by
  intro p hp
  obtain ⟨hs,hc⟩ := mem_inter.mp hp
  obtain ⟨hb,hx⟩ := mem_sdiff.mp hs
  obtain ⟨_,hl,hr,_,_,_⟩ := mem_filter.mp hc
  have hcard (b : Bool) : (side N b p).primeFactors.card ≤ 7 := by
    by_contra! h
    have hh : p ∈ heavy N b := mem_filter.mpr ⟨hb,h⟩
    apply hx
    cases b
    · exact mem_union.mpr (Or.inr hh)
    · exact mem_union.mpr (Or.inl hh)
  have he {m : ℕ} (h : Squarefree m) : m.primeFactors.card = m.primeFactorsList.length :=
    List.toFinset_card_of_nodup h.nodup_primeFactorsList
  exact mem_filter.mpr ⟨hc,by rw [←he hl]; exact hcard true,by rw [←he hr]; exact hcard false⟩

theorem retained_to_card {N : ℕ} (hN : 12 ≤ N) (ha : N%6=0 ∨ N%6=4) :
    (retained N).card ≤ ((cleanAt 7 N).card:ℝ) + 28*(N:ℝ)^(11/12:ℝ) := by
  have hs : retained N ∪ cleanRough N ⊆ candidates rough N := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · exact band_rough hN ha (mem_sdiff.mp h).1
    · exact (mem_filter.mp h).1
  have hcard : (retained N).card + (cleanRough N).card ≤
      (candidates rough N).card + (cleanAt 7 N).card := by
    rw [←card_union_add_card_inter]
    exact Nat.add_le_add (card_le_card hs) (card_le_card retained_subset)
  have hb := (Nat.cast_le (α:=ℝ)).mpr hcard
  push_cast at hb
  linarith only [hb,clean_loss hN]

theorem retained_log_le (N : ℕ) :
    logMass (retained N) ≤ (retained N).card * Real.log N := by
  have hm (p) (hp : p ∈ retained N) : Real.log p ≤ Real.log N := by
    obtain ⟨_,hu,hpr,_⟩ := band_data (mem_sdiff.mp hp).1
    exact Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast (by omega : p≤N))
  exact (sum_le_sum hm).trans_eq (by rw [sum_const,nsmul_eq_mul])

theorem seven_from_weight {c : ℝ} (hc : 0 < c)
    (hs : ∀ᶠ N : ℕ in atTop, (N%6=0 ∨ N%6=4) →
      c * normalizer N ≤ logMass (retained N)) :
    lower (fun N => (cleanAt 7 N).card) := by
  have he : 0 < c/2 := half_pos hc
  have hh := eventually_log_saving (by norm_num : (0:ℝ)<28) he (by norm_num : (11/12:ℝ)<1) 3
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (hs.and (hh.and (eventually_ge_atTop 12)))
  refine ⟨c/2,he,N₀,(hN₀ N₀ le_rfl).2.2,?_⟩
  intro N hN ha
  obtain ⟨hl,herr,h₁₂⟩ := hN₀ N hN
  have hlog := Real.log_pos (by exact_mod_cast (show 1<N by omega) : 1 < (N:ℝ))
  have hb := ((hl ha).trans (retained_log_le N)).trans
    (mul_le_mul_of_nonneg_right (retained_to_card h₁₂ ha) hlog.le)
  rw [normalizer,←mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hlog)] at hb
  rw [div_le_iff₀ (pow_pos hlog 3)]
  linarith only [hb,herr]

end
end JointChen

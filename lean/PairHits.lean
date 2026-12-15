import PairLevel
import Seven

namespace JointChen.Pair
open Finset DoubleChen DoubleChen.PrimeSieve
noncomputable section
open scoped Classical

def heavySix (N : ℕ) (b : Bool) :=
  (bandSet N).filter fun p => 7 ≤ (side N b p).primeFactors.card
def retainedSix (N : ℕ) := bandSet N \ (heavySix N true ∪ heavySix N false)

theorem weighted_heavy {N : ℕ} (hN : 12 ≤ N) (hL : 0 < scale N)
    (ha : N%6=0 ∨ N%6=4) (b : Bool) :
    12 * logMass (heavySix N b) ≤
      ∑ d ∈ moduli N, slack N d * logMass (rowHits N b d) := by
  let cost (p d : ℕ) := if d ∣ side N b p then slack N d * Real.log p else 0
  have hc (p : ℕ) (hp : p ∈ heavySix N b) :
      12*Real.log p ≤ ∑ d ∈ moduli N, cost p d := by
    obtain ⟨hp,hh⟩ := mem_filter.mp hp
    obtain ⟨hl,hu,_,_⟩ := band_data hp
    have hs : 0 < side N b p ∧ side N b p ≤ N := by cases b <;> simp [side] <;> omega
    have hn := divisor_count hL hs.1 hs.2 (band_side ha hp b) hh
    simp only [cost,←sum_filter,←sum_mul]
    exact mul_le_mul_of_nonneg_right hn (Real.log_natCast_nonneg _)
  unfold logMass
  rw [mul_sum]
  apply (sum_le_sum hc).trans
  rw [sum_comm]
  apply sum_le_sum
  intro d hd
  simp only [cost,←sum_filter,mul_sum]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
    (fun i _ _ => mul_nonneg (slack_nn hL hd) (Real.log_natCast_nonneg i))

theorem retained_six_split (N : ℕ) :
    logMass (bandSet N) ≤ logMass (retainedSix N) +
      logMass (heavySix N true) + logMass (heavySix N false) := by
  have hs : bandSet N ⊆ retainedSix N ∪ (heavySix N true ∪ heavySix N false) := by
    intro p hp
    by_cases h : p ∈ heavySix N true ∪ heavySix N false
    · exact mem_union.mpr (Or.inr h)
    · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hp,h⟩))
  have hu (A B : Finset ℕ) : logMass (A ∪ B) ≤ logMass A + logMass B := by
    have he : logMass (A ∪ B) + logMass (A ∩ B) = logMass A + logMass B := sum_union_inter
    linarith only [he,JointChen.mass_nn (A ∩ B)]
  linarith only [mass_mono hs,hu (retainedSix N) (heavySix N true ∪ heavySix N false),
    hu (heavySix N true) (heavySix N false)]

theorem six_subset {N : ℕ} : retainedSix N ∩ cleanRough N ⊆ cleanAt 6 N := by
  intro p hp
  obtain ⟨hs,hc⟩ := mem_inter.mp hp
  obtain ⟨hb,hx⟩ := mem_sdiff.mp hs
  obtain ⟨_,hl,hr,_,_,_⟩ := mem_filter.mp hc
  have hcard (b : Bool) : (side N b p).primeFactors.card ≤ 6 := by
    by_contra! h
    have hh : p ∈ heavySix N b := mem_filter.mpr ⟨hb,h⟩
    apply hx
    cases b
    · exact mem_union.mpr (Or.inr hh)
    · exact mem_union.mpr (Or.inl hh)
  have he {m : ℕ} (h : Squarefree m) : m.primeFactors.card = m.primeFactorsList.length :=
    List.toFinset_card_of_nodup h.nodup_primeFactorsList
  exact mem_filter.mpr ⟨hc,by rw [←he hl]; exact hcard true,by rw [←he hr]; exact hcard false⟩

theorem prime_coprime {N p d : ℕ} {b : Bool} (hp : p ∈ rowHits N b d)
    (hd : d ∈ moduli N) (h6 : 6*d≤N) : p.Coprime d := by
  obtain ⟨hl,_,hpr,_⟩ := band_data (mem_filter.mp hp).1
  apply hpr.coprime_iff_not_dvd.mpr
  intro h
  have := Nat.le_of_dvd (properties hd).1 h
  omega

theorem six_coprime {N d : ℕ} (hd : d ∈ moduli N) (hN : 1000^12 ≤ N) :
    Nat.Coprime 6 d := by
  apply Nat.coprime_of_dvd
  intro q hq h6 hqd
  have hb := Nat.le_of_dvd (by decide : 0<6) h6
  have hp := (properties hd).2.2.2.2.1 q hq hqd
  exact hp.not_ge ((Nat.pow_le_pow_left (by omega : q ≤ 1000) 12).trans hN)

end
end JointChen.Pair

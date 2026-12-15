import SwitchSlice

namespace JointChen.Switch
open Finset DoubleChen
noncomputable section
open scoped Classical

def many (N : ℕ) (b : Bool) := (Icc 4 10).biUnion fun k => slice N b (k+1)
def keep (N : ℕ) := bandSet N \ (many N true ∪ many N false)

theorem many_mass (N : ℕ) (b : Bool) :
    logMass (many N b) = ∑ k ∈ Icc 4 10, logMass (slice N b (k+1)) := by
  unfold many logMass
  rw [sum_biUnion]
  intro i _ j _ hi
  change Disjoint (slice N b (i+1)) (slice N b (j+1))
  rw [disjoint_left]
  intro p h₁ h₂
  have h₃ := (mem_filter.mp h₁).2
  have h₄ := (mem_filter.mp h₂).2
  omega

theorem keep_sub (N : ℕ) : keep N ⊆ bandSet N := sdiff_subset

theorem keep_clean (N : ℕ) : keep N ∩ cleanRough N ⊆ cleanAt 4 N := by
  intro p hp
  obtain ⟨hk,hc⟩ := mem_inter.mp hp
  obtain ⟨hb,hx⟩ := mem_sdiff.mp hk
  obtain ⟨_,h₁,h₂,_,h₃,h₄⟩ := mem_filter.mp hc
  have side_bound (b : Bool) : (side N b p).primeFactorsList.length ≤ 4 := by
    have hsq : Squarefree (side N b p) := by cases b; exact h₂; exact h₁
    have hu : (side N b p).primeFactorsList.length ≤ 11 := by cases b; exact h₄; exact h₃
    have he : (side N b p).primeFactors.card = (side N b p).primeFactorsList.length :=
      List.toFinset_card_of_nodup hsq.nodup_primeFactorsList
    by_contra! hl
    have hh : p ∈ many N b := by
      exact mem_biUnion.mpr ⟨(side N b p).primeFactors.card-1,mem_Icc.mpr ⟨by omega,by omega⟩,
        mem_filter.mpr ⟨mem_inter.mpr ⟨hb,hc⟩,by omega⟩⟩
    apply hx
    cases b
    · exact mem_union.mpr (Or.inr hh)
    · exact mem_union.mpr (Or.inl hh)
  exact mem_filter.mpr ⟨hc,side_bound true,side_bound false⟩

theorem keep_split (N : ℕ) :
    logMass (bandSet N) ≤ logMass (keep N) + logMass (many N true) + logMass (many N false) := by
  have hs : bandSet N ⊆ keep N ∪ (many N true ∪ many N false) := by
    intro p hp
    by_cases h : p ∈ many N true ∪ many N false
    · exact mem_union.mpr (Or.inr h)
    · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hp,h⟩))
  have hu (A B : Finset ℕ) : logMass (A ∪ B) ≤ logMass A + logMass B := by
    have he : logMass (A ∪ B) + logMass (A ∩ B) = logMass A + logMass B := sum_union_inter
    linarith only [he,JointChen.mass_nn (A ∩ B)]
  linarith only [mass_mono hs,hu (keep N) (many N true ∪ many N false),hu (many N true) (many N false)]

end
end JointChen.Switch

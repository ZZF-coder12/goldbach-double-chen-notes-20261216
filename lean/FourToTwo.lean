import FourResult
import CleanEquiv

namespace JointChen
open Filter DoubleChen.PrimeSieve
noncomputable section

/-- A sufficient estimate on the two exceptional layers, counted as a union. -/
def exceptionalBound : Prop :=
  ∃ ρ : ℝ, ρ < 1 ∧ ∀ᶠ N : ℕ in atTop, (N%6=0 ∨ N%6=4) →
    ((excess N).card:ℝ) ≤ ρ * ((cleanAt 4 N).card:ℝ)

theorem frozen_of_exceptional_bound (hGRH : ProgressionGRH) (hx : exceptionalBound) : Frozen := by
  obtain ⟨ρ,hρ,hx⟩ := hx
  obtain ⟨K,hK⟩ := eventually_atTop.1 hx
  obtain ⟨c,hc,T,hT,h⟩ := four_uniform hGRH
  apply frozen_iff_four_gap.mpr
  have hpos : 0 < 1 - ρ := sub_pos.mpr hρ
  refine ⟨(1-ρ)*c,mul_pos hpos hc,max T K,hT.trans (le_max_left _ _),?_⟩
  intro N hN ha
  have h₁ := mul_le_mul_of_nonneg_left (h N ((le_max_left _ _).trans hN) ha) hpos.le
  have h₂ := hK N ((le_max_right _ _).trans hN) ha
  rw [mul_assoc (1-ρ),mul_div_assoc (1-ρ)]
  linarith only [h₁,h₂]

end
end JointChen

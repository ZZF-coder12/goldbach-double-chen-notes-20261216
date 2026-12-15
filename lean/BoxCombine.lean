import BoxPayment

namespace JointChen.Switch
open Finset
noncomputable section

/-- Sum the upper sieve estimates and remove the multiplicity of the orderings. -/
theorem sum_boxes {k : ℕ} (T : Finset (Fin (k+1) → ℕ)) (M Y : (Fin (k+1) → ℕ) → ℝ)
    {W B L E δ : ℝ} (hW : 0 ≤ W) (hδ : 0 ≤ δ)
    (ha : ∀ a ∈ T, ∀ i, 1 ≤ a i)
    (hc : ((k+1).factorial:ℝ) * L ≤ ∑ a ∈ T, payment a * Y a)
    (hrow : ∀ a ∈ T, Y a ≤ M a * W + E)
    (he : 0 ≤ E)
    (he' : (T.card:ℝ) * (payMax k * E) ≤ δ)
    (hmain : (∑ a ∈ T, payment a * M a) / ((k+1).factorial:ℝ) ≤ B) :
    L ≤ B * W + δ := by
  have hF : (1:ℝ) ≤ (k+1).factorial := by exact_mod_cast Nat.factorial_pos (k+1)
  have hbound (a) (h : a ∈ T) :
      payment a * Y a ≤ payment a * M a * W + payMax k * E := by
    have hu := mul_le_mul_of_nonneg_left (hrow a h) (payment_nn a)
    rw [mul_add,←mul_assoc] at hu
    exact hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (payment_le (ha a h)) he))
  have hh := hc.trans (sum_le_sum hbound)
  rw [sum_add_distrib,←sum_mul,sum_const,nsmul_eq_mul] at hh
  have hpos := zero_lt_one.trans_le hF
  have hmain' := mul_le_mul_of_nonneg_right ((div_le_iff₀ hpos).mp hmain) hW
  have hδ' := he'.trans (le_mul_of_one_le_left hδ hF)
  apply (mul_le_mul_iff_right₀ hpos).mp
  exact (hh.trans (add_le_add hmain' hδ')).trans_eq (by ring)

end
end JointChen.Switch

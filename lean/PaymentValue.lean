import BoxPayment
import BoxProjection

namespace JointChen.Switch
open Finset
noncomputable section

theorem weight_nonneg {j : ℕ} (x : Fin j → ℕ) : 0 ≤ productWeight x :=
  prod_nonneg fun _ _ => Real.log_natCast_nonneg _

theorem one_coordinate {a x : ℕ} (ha : 1 ≤ a) (hx : ratio^a < (x:ℝ)) :
    1 ≤ (Real.log ratio)⁻¹ * (a:ℝ)⁻¹ * Real.log x := by
  have h := Real.log_lt_log (pow_pos ratio_pos _) hx
  rw [Real.log_pow] at h
  rw [←mul_inv_rev]
  exact (one_le_inv_mul₀ (mul_pos (by exact_mod_cast (show 0<a by omega))
    (Real.log_pos one_lt_ratio))).mpr h.le

theorem payment_log {k : ℕ} {a x : Fin (k+1) → ℕ} (ha : ∀ i, 1 ≤ a i)
    (hx : ∀ i, ratio^(a i) < (x i:ℝ)) :
    (1001/1000:ℝ) * Real.log (productValue x) ≤ payment a * productWeight x := by
  have hx0 (i : Fin (k+1)) : 0 < (x i : ℝ) := (pow_pos ratio_pos _).trans (hx i)
  have h1 (i : Fin (k+1)) :
      1 ≤ ((Real.log ratio)⁻¹)^k * (∏ t, (a (i.succAbove t) : ℝ)⁻¹) *
        (∏ t, Real.log (x (i.succAbove t))) := by
    have h := one_le_prod₀ (s := univ) (fun t _ => one_coordinate
      (ha (i.succAbove t)) (hx (i.succAbove t)))
    rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at h
    exact h
  have h2 (i : Fin (k+1)) (_ : i ∈ univ) :
      Real.log (x i) ≤ ((Real.log ratio)⁻¹)^k *
        (∏ t, (a (i.succAbove t) : ℝ)⁻¹) * productWeight x := by
    have h := mul_le_mul_of_nonneg_left (h1 i) (Real.log_natCast_nonneg (x i))
    rw [mul_one] at h
    unfold productWeight
    rw [Fin.prod_univ_succAbove (fun t => Real.log (x t)) i]
    exact h.trans_eq (by ring)
  unfold payment productValue
  rw [Nat.cast_prod,Real.log_prod (fun i _ => (hx0 i).ne'),mul_assoc (1001/1000:ℝ),
    mul_assoc (1001/1000:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_sum,sum_mul]
  exact sum_le_sum h2

theorem log_comparison {N p m : ℕ} (hn : 1001 * Real.log 4 ≤ Real.log N) (hp : p.Prime)
    (hu : p ≤ N) (hm : N ≤ 4*m) : Real.log p ≤ (1001/1000:ℝ) * Real.log m := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hN : (0:ℝ) < N := hp'.trans_le (by exact_mod_cast hu)
  have hm' : 0<m := by have := hp.pos; omega
  have hpm := Real.log_le_log hp' (show (p:ℝ)≤N by exact_mod_cast hu)
  have hnm := Real.log_le_log hN (show (N:ℝ) ≤ 4*m by exact_mod_cast hm)
  rw [Real.log_mul (by norm_num) (by exact_mod_cast hm'.ne')] at hnm
  linarith only [hn,hpm,hnm]

end
end JointChen.Switch

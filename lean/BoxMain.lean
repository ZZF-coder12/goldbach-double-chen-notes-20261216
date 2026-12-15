import BoxDPBins
import BoxFibres
import BoxPayment

/-! The total main-term cost of the geometric boxes. -/
namespace JointChen.Switch
open Finset Filter
noncomputable section

private def coefficient (k : ℕ) : ℝ :=
  (1001/1000) * (100001/100000)^(k+1) * ((Real.log ratio)⁻¹ * (1/1000))^k

private theorem inflation {k r : ℕ} (hk : k ≤ 10) (hr : 300000 ≤ r) :
    coefficient k * (1014/1000) * (1 + 30/(r:ℝ))^k ≤ 103/100 := by
  have hl := Real.log_pos one_lt_ratio
  have ht : 1/1001 ≤ Real.log ratio := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos ratio_pos)
    norm_num [ratio]
  have he : (Real.log ratio)⁻¹ * (1/1000) ≤ 1001/1000 := by
    rw [inv_mul_le_iff₀ hl]
    linarith only [ht]
  have hu : 1 + 30/(r:ℝ) ≤ 10001/10000 := by
    have hr' : (300000:ℝ) ≤ r := by exact_mod_cast hr
    rw [← le_sub_iff_add_le',div_le_iff₀ (by linarith only [hr'] : 0 < (r:ℝ))]
    linarith only [hr']
  have h₁ : (100001/100000:ℝ)^(k+1) ≤ (100001/100000:ℝ)^11 :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h₂ : ((Real.log ratio)⁻¹ * (1/1000))^k ≤ (1001/1000:ℝ)^10 :=
    (pow_le_pow_left₀ (by positivity) he k).trans (pow_le_pow_right₀ (by norm_num) hk)
  have h₃ : (1 + 30/(r:ℝ))^k ≤ (10001/10000:ℝ)^10 :=
    (pow_le_pow_left₀ (by positivity) hu k).trans (pow_le_pow_right₀ (by norm_num) hk)
  unfold coefficient
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 1001/1000))
      h₂ (by positivity) (by positivity)) (by norm_num : (0:ℝ) ≤ 1014/1000))
      h₃ (by positivity) (by positivity)).trans ?_
  norm_num

theorem payment_bound {k : ℕ} (hk : k ≤ 10) :
    ∀ᶠ N : ℕ in atTop,
      (∑ a ∈ cells N (k+1), payment a * (((100001/100000 : ℝ)*(1/1000))^(k+1) *
        ratio^(∑ i,a i) / 2)) / ((k+1).factorial : ℝ) ≤
        ((N:ℝ)/6) * (103/100) * BoxDP.mass k 330 := by
  filter_upwards [eventually_ge_atTop 20000,first_ge 300000] with N hn hr
  have h := BoxDP.deleted_bound (r := first N) (by omega) (cells N (k+1)) stripWeight
    (by positivity : (0:ℝ) ≤ (1014/1000)*((N:ℝ)/3))
    (fun _ ha i => ((mem_cells.mp ha).1 i).1)
    (fun _ ha => cells_sum_approx (by omega) (by omega) ha) (strip_fiber hn hk)
  have he (a : Fin (k+1) → ℕ) :
      payment a * (((100001/100000 : ℝ)*(1/1000))^(k+1) * ratio^(∑ i,a i) / 2) =
        (coefficient k / 2) * (stripWeight a *
          (∑ i : Fin (k+1), ∏ j : Fin k, (a (i.succAbove j) : ℝ)⁻¹)) := by
    unfold payment coefficient stripWeight
    rw [mul_pow, mul_pow, pow_succ (1/1000:ℝ)]
    ring
  have hc : 0 ≤ coefficient k / 2 := by
    have := Real.log_pos one_lt_ratio
    unfold coefficient
    positivity
  simp_rw [he]
  rw [← mul_sum,mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left h hc).trans ?_
  calc
    _ = (N:ℝ)/6 * (coefficient k * (1014/1000) * (1 + 30/(first N:ℝ))^k) *
          BoxDP.mass k 330 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (inflation hk hr) (by positivity)) (BoxDP.mass_nonneg _ _)

end
end JointChen.Switch

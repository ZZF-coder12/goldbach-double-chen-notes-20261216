import BoxInterval
import Mathlib.Algebra.BigOperators.Fin

namespace JointChen.Switch
open Finset
noncomputable section

def payment {k : ℕ} (a : Fin (k+1) → ℕ) :=
  (1001/1000:ℝ) * ((Real.log ratio)⁻¹)^k *
    (∑ i : Fin (k+1), ∏ j : Fin k, (a (i.succAbove j) : ℝ)⁻¹)

def payMax (k : ℕ) :=
  (1001/1000:ℝ) * ((Real.log ratio)⁻¹)^k * ((k:ℝ)+1)

theorem payMax_pos (k : ℕ) : 0 < payMax k := by
  have h := Real.log_pos one_lt_ratio
  unfold payMax
  positivity

theorem payment_nn {k : ℕ} (a : Fin (k+1) → ℕ) : 0 ≤ payment a :=
  mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (inv_nonneg.mpr
    (Real.log_pos one_lt_ratio).le) _))
    (sum_nonneg fun _ _ => prod_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))

theorem payment_le {k : ℕ} {a : Fin (k+1) → ℕ} (ha : ∀ i, 1 ≤ a i) :
    payment a ≤ payMax k := by
  have h := Real.log_pos one_lt_ratio
  unfold payment payMax
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h1 (i : Fin (k+1)) : (a i : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast ha i)
  have hp (i : Fin (k+1)) (_ : i ∈ univ) :
      (∏ j : Fin k, (a (i.succAbove j) : ℝ)⁻¹) ≤ 1 :=
    prod_le_one₀ (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)) (fun _ _ => h1 _)
  simpa using sum_le_sum hp

end
end JointChen.Switch

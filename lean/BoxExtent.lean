import BoxCells
import BoxPayment
import FineBetaScale
import ModError

namespace JointChen.Switch
open Finset Filter DoubleChen.PrimeSieve
noncomputable section
open scoped Classical

def countCost := 12 / Real.log ratio + 13
theorem countCost_pos : 0 < countCost := by
  have := Real.log_pos one_lt_ratio
  unfold countCost
  positivity

theorem count_cells {N : ℕ} (hy : 2 ≤ cut N) (hyN : cut N ≤ N)
    (hlog : 1 ≤ Real.log N) (j : ℕ) :
    ((cells N j).card : ℝ) ≤ countCost^j * (Real.log N)^j := by
  have hr : ratio^(first N) < (N:ℝ) := (cell_lo (show 1 < cut N from hy)).trans_le
    (Nat.cast_le.mpr hyN)
  have h := Real.log_lt_log (pow_pos ratio_pos _) hr
  rw [Real.log_pow] at h
  have hf := (lt_div_iff₀ (Real.log_pos one_lt_ratio)).mpr h
  have hu : ((cap N + 1 : ℕ) : ℝ) ≤ countCost * Real.log N := by
    unfold countCost cap
    push_cast
    rw [show (12 / Real.log ratio + 13) * Real.log N =
      12 * (Real.log N / Real.log ratio) + 13 * Real.log N by ring]
    linarith only [hf,hlog]
  have hs : (cells N j).card ≤ (cap N+1)^j := by
    unfold cells
    refine (card_filter_le _ _).trans ?_
    rw [Fintype.card_piFinset_const]
    apply Nat.pow_le_pow_left
    rw [Nat.card_Icc]
    omega
  rw [←mul_pow]
  exact (show ((cells N j).card : ℝ) ≤ ((cap N+1:ℕ):ℝ)^j by exact_mod_cast hs).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hu j)

def aggregateCost (k : ℕ) (C S : ℝ) :=
  countCost^(k+1) * payMax k * S * C

def boxError (k N : ℕ) (C S : ℝ) :=
  S*Fine.level N*(1+Real.log (Fine.level N))^2*
    (C*Real.sqrt N*(Real.log N)^(2*(k+1)))

theorem error_nonneg (k N : ℕ) {C S : ℝ} (hC : 0 < C) (hS : 0 < S) :
    0 ≤ boxError k N C S := by
  have h := Real.log_natCast_nonneg N
  unfold boxError
  positivity

theorem aggregate_pos (k : ℕ) {C S : ℝ} (hC : 0<C) (hS : 0<S) :
    0 < aggregateCost k C S :=
  mul_pos (mul_pos (mul_pos (pow_pos countCost_pos _) (payMax_pos k)) hS) hC

theorem error_total {N k : ℕ} {C S ε : ℝ} (hC : 0<C) (hS : 0<S)
    (hy : 2 ≤ cut N) (hyN : cut N ≤ N) (hlog : 1 ≤ Real.log N)
    (hs : aggregateCost k C S * (Fine.level N:ℝ) * (1+Real.log (Fine.level N))^2 *
      Real.sqrt N * (Real.log N)^(3*(k+1)+2) ≤ ε*N) :
    ((cells N (k+1)).card:ℝ) * (payMax k * boxError k N C S) ≤ ε*normalizer N := by
  apply (mul_le_mul_of_nonneg_right (count_cells hy hyN hlog _)
    (mul_nonneg (payMax_pos _).le (error_nonneg _ _ hC hS))).trans
  rw [normalizer,←mul_div_assoc,le_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hlog))]
  unfold boxError
  unfold aggregateCost at hs
  apply le_trans _ hs
  rw [show 3*(k+1)+2 = (k+1)+2*(k+1)+2 by omega,
    pow_add (Real.log N) ((k+1)+2*(k+1)) 2,pow_add (Real.log N) (k+1) (2*(k+1))]
  exact le_of_eq (by ring)

end
end JointChen.Switch

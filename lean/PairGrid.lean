import PrimeSimplex
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Cast.Order

namespace JointChen.Grid
open Finset
noncomputable section
open scoped Classical

/-- Here x = 4 - log(d)/L. -/
def rate (x : ℝ) := 567/10 * x / ((199/100+x)^2 * (3-x))
def mark (i : ℕ) : ℝ := i/64
def area (i : ℕ) := (2 - mark i + 1/5000)^2 / 4
def stepPrice (i : ℕ) := rate (mark (i+1)) - rate (mark i)
def stepAt (x : ℝ) (i : ℕ) : ℝ := if mark i ≤ x then stepPrice i else 0

theorem rate_increasing {x y : ℝ} (hx : 0 ≤ x) (hy : y≤2) (h : x≤y) :
    rate x ≤ rate y := by
  have hx' : 0 < 3-x := by linarith
  have hy' : 0 < 3-y := by linarith
  have hy0 := hx.trans h
  unfold rate
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have he : 0 ≤ (y-x) * (3*(199/100)^2 + (2*(199/100)-3)*x*y + x*y*(x+y)) :=
    mul_nonneg (sub_nonneg.mpr h) (by
      have hn : (0:ℝ)≤2*(199/100)-3 := by norm_num
      positivity)
  linarith only [he]

theorem mark_nn (i : ℕ) : 0 ≤ mark i := by unfold mark; positivity

theorem mark_le {i j : ℕ} (h : i ≤ j) : mark i ≤ mark j :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

theorem stepPrice_nn {i : ℕ} (hi : i < 128) : 0 ≤ stepPrice i :=
  sub_nonneg.mpr (rate_increasing (mark_nn _) ((mark_le (show i+1≤128 from hi)).trans
    (by norm_num [mark])) (mark_le (Nat.le_succ i)))

theorem rate_grid {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : n ≤ 128) (hx' : x ≤ mark n) :
    rate x ≤ ∑ i ∈ range n, stepAt x i := by
  induction n with
  | zero =>
    have : x=0 := by simp [mark] at hx'; linarith
    simp [this,rate]
  | succ n ih =>
    rw [sum_range_succ]
    have hnn : n < 128 := hn
    by_cases hj : mark n ≤ x
    · have he : (∑ i ∈ range n, stepAt x i) = rate (mark n) := by
        have hc : (∑ i ∈ range n, stepAt x i) = ∑ i ∈ range n, stepPrice i := by
          refine sum_congr rfl fun i hi => ite_eq_left ((mark_le (mem_range.mp hi).le).trans hj)
        rw [hc]
        exact (Finset.sum_range_sub (fun i => rate (mark i)) n).trans (by simp [rate,mark])
      rw [he,stepAt,ite_eq_left hj,stepPrice,add_sub_cancel]
      exact rate_increasing hx ((mark_le hn).trans (by norm_num [mark])) hx'
    · rw [stepAt,ite_eq_right hj,add_zero]
      exact ih (by omega) (le_of_not_ge hj)

def rationalRate (i : ℕ) : ℚ :=
  let x : ℚ := i/64
  567/10 * x / ((199/100+x)^2 * (3-x))
def rationalPiece (i : ℕ) : ℚ :=
  (rationalRate (i+1) - rationalRate i) * ((2 - (i:ℚ)/64 + 1/5000)^2 / 4)
def totalQ : ℕ → ℚ
  | 0 => 0
  | n+1 => totalQ n + rationalPiece n

theorem to_real (n : ℕ) : (totalQ n:ℝ) = ∑ i ∈ range n, stepPrice i * area i := by
  induction n with
  | zero => simp [totalQ]
  | succ n ih =>
    rw [totalQ,Rat.cast_add,ih,sum_range_succ]
    simp only [rationalPiece,rationalRate,stepPrice,area,rate,mark]
    push_cast <;> rfl

set_option maxRecDepth 8192 in
theorem exact_sum_check : totalQ 128 ≤ 113/50 := by
  decide +kernel

theorem grid_value : (∑ i ∈ range 128,stepPrice i * area i) ≤ 113/50 := by
  rw [←to_real]
  simpa using (Rat.cast_mono (K:=ℝ) exact_sum_check)

theorem grid_bound {α : Type*} (S : Finset α) (w x : α → ℝ)
    (hw : ∀ d ∈ S, 0 ≤ w d) (hx : ∀ d ∈ S, 0 ≤ x d ∧ x d ≤ 2)
    (hc : ∀ i : ℕ, i < 128 → ∑ d ∈ S.filter (fun d => mark i ≤ x d), w d ≤ area i) :
    ∑ d ∈ S, w d * rate (x d) ≤ 113/50 := by
  have hrow (d) (hd : d ∈ S) :
      w d * rate (x d) ≤ ∑ i ∈ range 128,w d * stepAt (x d) i := by
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (rate_grid (hx d hd).1 128 le_rfl
      ((hx d hd).2.trans (by norm_num [mark]))) (hw d hd)
  apply (sum_le_sum hrow).trans
  rw [sum_comm]
  apply le_trans _ grid_value
  apply sum_le_sum
  intro i hi
  have hl := mem_range.mp hi
  simp only [stepAt,mul_ite,mul_zero,←sum_filter,←sum_mul]
  rw [mul_comm (stepPrice i)]
  exact mul_le_mul_of_nonneg_right (hc i hl) (stepPrice_nn hl)

end
end JointChen.Grid

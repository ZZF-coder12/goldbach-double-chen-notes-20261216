/- Adapted under Apache-2.0 from wenan4,
   https://gist.github.com/wenan4/f180ef8cece99b59eddb858e07cefe4d
   and Goldbach-Proofs Conjectures/Cuts/Task53315ea94d81272b7a2b7e5e.lean.
   This variant uses beta 5, a finer Euler bound and new step certificates. -/
import FineBetaBasis
import FineBetaNumbers

open scoped BigOperators
namespace DoubleChen.PrimeSieve.Fine

noncomputable def majorFun (steps : List (ℕ × ℕ)) (u : ℝ) : ℝ :=
  16 * expTail u + (steps.map fun p => if u ≤ (p.1 : ℝ) / 32 then (p.2 : ℝ) / 10000 else 0).sum


lemma exp_neg_ge_cubic {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
  let g : ℝ → ℝ := fun t => Real.exp t * (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
  have hderiv : ∀ t ∈ Set.Icc 0 x, HasDerivAt g (-(Real.exp t * t ^ 3 / 6)) t := by
    intro t _
    have h1 := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2 - t ^ 3 / 6)
        (-1 + t - t ^ 2 / 2) t := by
      have hp2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) (2 * t ^ (2 - 1) / 2) t :=
        ((hasDerivAt_pow 2 t).div_const 2)
      have hp3 : HasDerivAt (fun t : ℝ => t ^ 3 / 6) (3 * t ^ (3 - 1) / 6) t :=
        ((hasDerivAt_pow 3 t).div_const 6)
      have hl : HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      convert (hl.add hp2).sub hp3 using 1
      ring
    convert h1.mul h2 using 1
    ring
  have hanti : AntitoneOn g (Set.Icc 0 x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t (interior_subset ht)).deriv]
      have ht0 : 0 ≤ t := (interior_subset ht).1
      have : 0 ≤ Real.exp t * t ^ 3 / 6 := by positivity
      linarith
  have hle := hanti (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  dsimp only [g] at hle
  simp only [Real.exp_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, add_zero, mul_one] at hle
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  rw [Real.exp_neg, ← one_div, le_div_iff₀ hexp_pos]
  linarith


lemma op_majorFun_le {n y : ℕ} {D : ℝ} (steps : List (ℕ × ℕ)) (hy : w0Const ≤ y) (hD : 1 < D) :
    let s := Real.log D / Real.log (y : ℝ)
    ∑ p ∈ (Finset.Ico w0Const y).filter Nat.Prime,
      nuVal n p * majorFun steps (Real.log D / Real.log (p : ℝ) - 1) * Vbig n p ≤
      (16 * ((1 / 1000 : ℝ) * expTail (s - 1) + (1001 / 1000 : ℝ) / s ^ 2 * phiTail s (s - 1)) +
        (steps.map fun q => (q.2 : ℝ) / 10000 *
          (if s < (q.1 : ℝ) / 32 + 1 then max 0 ((1001 / 1000 : ℝ) * ((q.1 : ℝ) / 32 + 1) ^ 2 / s ^ 2 - 1) else 0)).sum) *
        Vbig n y := by
  dsimp only
  set s := Real.log D / Real.log (y : ℝ)
  set P := (Finset.Ico w0Const y).filter Nat.Prime
  have hVpos : 0 < Vbig n y := Vbig_pos n y
  have hsplit : ∑ p ∈ P, nuVal n p * majorFun steps (Real.log D / Real.log (p : ℝ) - 1) * Vbig n p =
      16 * (∑ p ∈ P, nuVal n p * expTail (Real.log D / Real.log (p : ℝ) - 1) * Vbig n p) +
        (steps.map fun q => (q.2 : ℝ) / 10000 *
          (∑ p ∈ P, nuVal n p *
            (if Real.log D / Real.log (p : ℝ) - 1 ≤ (q.1 : ℝ) / 32 then (1 : ℝ) else 0) * Vbig n p)).sum := by
    have hinner : ∀ (l : List (ℕ × ℕ)),
        ∑ p ∈ P, nuVal n p * (l.map fun q => if Real.log D / Real.log (p : ℝ) - 1 ≤ (q.1 : ℝ) / 32 then (q.2 : ℝ) / 10000 else 0).sum * Vbig n p =
          (l.map fun q => (q.2 : ℝ) / 10000 *
            ∑ p ∈ P, nuVal n p * (if Real.log D / Real.log (p : ℝ) - 1 ≤ (q.1 : ℝ) / 32 then (1 : ℝ) else 0) * Vbig n p).sum := by
      intro l
      induction l with
      | nil => simp
      | cons q rest ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [← ih, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p _
        split_ifs <;> ring
    have h0 : ∑ p ∈ P, nuVal n p * majorFun steps (Real.log D / Real.log (p : ℝ) - 1) * Vbig n p =
        16 * (∑ p ∈ P, nuVal n p * expTail (Real.log D / Real.log (p : ℝ) - 1) * Vbig n p) +
          ∑ p ∈ P, nuVal n p * (steps.map fun q => if Real.log D / Real.log (p : ℝ) - 1 ≤ (q.1 : ℝ) / 32 then (q.2 : ℝ) / 10000 else 0).sum * Vbig n p := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      unfold majorFun
      ring
    rw [h0, hinner]
  rw [hsplit, add_mul]
  apply add_le_add
  · have h1 := op_expTail_le (n := n) hy hD
    dsimp only at h1
    nlinarith
  · have hlist : ∀ (l : List (ℕ × ℕ)),
        (l.map fun q => (q.2 : ℝ) / 10000 *
          ∑ p ∈ P, nuVal n p * (if Real.log D / Real.log (p : ℝ) - 1 ≤ (q.1 : ℝ) / 32 then (1 : ℝ) else 0) * Vbig n p).sum ≤
        (l.map fun q => (q.2 : ℝ) / 10000 *
          (if s < (q.1 : ℝ) / 32 + 1 then max 0 ((1001 / 1000 : ℝ) * ((q.1 : ℝ) / 32 + 1) ^ 2 / s ^ 2 - 1) else 0)).sum * Vbig n y := by
      intro l
      induction l with
      | nil => simp
      | cons q rest ih =>
        simp only [List.map_cons, List.sum_cons, add_mul]
        apply add_le_add _ ih
        have hs := op_step_le (n := n) (t := (q.1 : ℝ) / 32) hy hD
        dsimp only at hs
        have hqnn : (0 : ℝ) ≤ (q.2 : ℝ) / 10000 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hs hqnn
        linarith
    exact hlist steps


lemma evalLNum_bound {steps : List (ℕ × ℕ)} {s : ℝ} {s16 : ℕ}
    (hs16_pos : 0 < s16) (hs16_lt : s16 < 640) (hlo : (s16 : ℝ) / 64 ≤ s) (hs10 : s < 10) :
    16 * ((1 / 1000 : ℝ) * expTail (s - 1) + (1001 / 1000 : ℝ) / s ^ 2 * phiTail s (s - 1)) +
      (steps.map fun q => (q.2 : ℝ) / 10000 *
        (if s < (q.1 : ℝ) / 32 + 1 then max 0 ((1001 / 1000 : ℝ) * ((q.1 : ℝ) / 32 + 1) ^ 2 / s ^ 2 - 1) else 0)).sum ≤
      (evalLNum steps s16 : ℝ) / ((1000000000 : ℝ) * (s16 : ℝ) ^ 2) := by
  have hs16R : (0 : ℝ) < (s16 : ℝ) := by exact_mod_cast hs16_pos
  have hspos : (0 : ℝ) < s := lt_of_lt_of_le (by positivity) hlo
  have hs16_le_160 : (s16 : ℝ) ≤ 640 := by exact_mod_cast hs16_lt.le
  have h100s : 1000 * s16 * s16 ≤ 500211712 := by nlinarith
  -- Step 1: Bound the expTail + phiTail part
  have hexp_part : 16 * ((1 / 1000 : ℝ) * expTail (s - 1) + (1001 / 1000 : ℝ) / s ^ 2 * phiTail s (s - 1)) ≤
      (1984 * (500211712 - 1000 * (s16 : ℝ) ^ 2)) / ((1000000000 : ℝ) * (s16 : ℝ) ^ 2) := by
    have hsm1 : s - 1 ≤ 9 := by linarith
    have he9 : expTail (s - 1) = Real.exp (-9) := by unfold expTail; rw [max_eq_right hsm1]
    have hp9 : phiTail s (s - 1) = Real.exp (-9) * (122 - s ^ 2) := by unfold phiTail; rw [if_pos hsm1]
    rw [he9, hp9]
    have hs_sq_ge : ((s16 : ℝ) / 64) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
    have hs_sq_lt : s ^ 2 < 100 := by nlinarith
    have h122 : 0 ≤ 122 - s ^ 2 := by linarith
    have hcomb : 16 * ((1 / 1000 : ℝ) * Real.exp (-9) + (1001 / 1000 : ℝ) / s ^ 2 * (Real.exp (-9) * (122 - s ^ 2))) =
        16 * Real.exp (-9) * (1001 * 122 / (1000 * s ^ 2) - 1) := by
      field_simp [hspos.ne']
      ring
    rw [hcomb]
    have hdiv_le : 1001 * 122 / (1000 * s ^ 2) - 1 ≤
        (500211712 - 1000 * (s16 : ℝ) ^ 2) / (1000 * (s16 : ℝ) ^ 2) := by
      have h1 : 1001 * 122 / (1000 * s ^ 2) ≤ 1001 * 122 / (1000 * ((s16 : ℝ) / 64) ^ 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      have h2 : 1001 * 122 / (1000 * ((s16 : ℝ) / 64) ^ 2) - 1 =
          (500211712 - 1000 * (s16 : ℝ) ^ 2) / (1000 * (s16 : ℝ) ^ 2) := by
        field_simp [hs16R.ne']
        ring
      linarith
    have hnn : 0 ≤ (500211712 - 1000 * (s16 : ℝ) ^ 2) / (1000 * (s16 : ℝ) ^ 2) := by
      apply div_nonneg _ (by positivity)
      nlinarith
    have h9hi := exp_neg_nine_bounds.2
    calc
      16 * Real.exp (-9) * (1001 * 122 / (1000 * s ^ 2) - 1)
        ≤ 16 * (124 / 1000000 : ℝ) * ((500211712 - 1000 * (s16 : ℝ) ^ 2) / (1000 * (s16 : ℝ) ^ 2)) := by
          apply mul_le_mul (by linarith) hdiv_le _ (by positivity)
          have : (0 : ℝ) < 1001 * 122 / (1000 * s ^ 2) - 1 := by
            rw [sub_pos, one_lt_div (by positivity)]; nlinarith
          linarith
      _ = (1984 * (500211712 - 1000 * (s16 : ℝ) ^ 2)) / ((1000000000 : ℝ) * (s16 : ℝ) ^ 2) := by
          field_simp [hs16R.ne']
          ring
  -- Step 2: Bound the step sum term-by-term
  have hstep_part : ∀ (l : List (ℕ × ℕ)),
      (l.map fun q => (q.2 : ℝ) / 10000 *
        (if s < (q.1 : ℝ) / 32 + 1 then max 0 ((1001 / 1000 : ℝ) * ((q.1 : ℝ) / 32 + 1) ^ 2 / s ^ 2 - 1) else 0)).sum ≤
      ((l.map fun p =>
        if s16 < 2 * (p.1 + 32) then
          let num := 4004 * (p.1 + 32) * (p.1 + 32)
          let den := 1000 * s16 * s16
          if den ≤ num then 100 * p.2 * (num - den) else 0
        else 0).sum : ℕ) / ((1000000000 : ℝ) * (s16 : ℝ) ^ 2) := by
    intro l
    induction l with
    | nil => simp
    | cons q rest ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
      apply add_le_add _ ih
      by_cases hcond : s < (q.1 : ℝ) / 32 + 1
      · rw [if_pos hcond]
        have hs16_lt_q : s16 < 2 * (q.1 + 32) := by
          have h1 : (s16 : ℝ) / 64 < (q.1 : ℝ) / 32 + 1 := lt_of_le_of_lt hlo hcond
          have h2 : (s16 : ℝ) < 2 * ((q.1 : ℝ) + 32) := by linarith
          exact_mod_cast (show (s16 : ℝ) < ((2 * (q.1 + 32) : ℕ) : ℝ) by push_cast; linarith)
        rw [if_pos hs16_lt_q]
        by_cases hnum : 1000 * s16 * s16 ≤ 4004 * (q.1 + 32) * (q.1 + 32)
        · rw [if_pos hnum]
          have hmax_le : max 0 ((1001 / 1000 : ℝ) * ((q.1 : ℝ) / 32 + 1) ^ 2 / s ^ 2 - 1) ≤
              (4004 * ((q.1 : ℝ) + 32) ^ 2 - 1000 * (s16 : ℝ) ^ 2) / (1000 * (s16 : ℝ) ^ 2) := by
            apply max_le
            · apply div_nonneg _ (by positivity)
              have hnumR : (1000 * (s16 : ℝ) ^ 2) ≤ 4004 * ((q.1 : ℝ) + 32) ^ 2 := by
                have h := (Nat.cast_le (α := ℝ)).mpr hnum
                push_cast at h; nlinarith
              linarith
            · have hs_sq_ge : ((s16 : ℝ) / 64) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
              have h1 : (1001 / 1000 : ℝ) * ((q.1 : ℝ) / 32 + 1) ^ 2 / s ^ 2 ≤
                  (1001 / 1000 : ℝ) * ((q.1 : ℝ) / 32 + 1) ^ 2 / ((s16 : ℝ) / 64) ^ 2 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hs_sq_ge
              have h2 : (1001 / 1000 : ℝ) * ((q.1 : ℝ) / 32 + 1) ^ 2 / ((s16 : ℝ) / 64) ^ 2 - 1 =
                  (4004 * ((q.1 : ℝ) + 32) ^ 2 - 1000 * (s16 : ℝ) ^ 2) / (1000 * (s16 : ℝ) ^ 2) := by
                field_simp [hs16R.ne']
                ring
              linarith
          have hcast_eq : ((100 * q.2 * (4004 * (q.1 + 32) * (q.1 + 32) - 1000 * s16 * s16) : ℕ) : ℝ) /
              ((1000000000 : ℝ) * (s16 : ℝ) ^ 2) =
              (q.2 : ℝ) / 10000 * ((4004 * ((q.1 : ℝ) + 32) ^ 2 - 1000 * (s16 : ℝ) ^ 2) / (1000 * (s16 : ℝ) ^ 2)) := by
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hnum]
            push_cast
            field_simp [hs16R.ne']
            ring
          rw [hcast_eq]
          exact mul_le_mul_of_nonneg_left hmax_le (by positivity)
        · rw [if_neg hnum, Nat.cast_zero, zero_div]
          have hneg : (1001 / 1000 : ℝ) * ((q.1 : ℝ) / 32 + 1) ^ 2 / s ^ 2 - 1 ≤ 0 := by
            have hlt : 4004 * (q.1 + 32) * (q.1 + 32) < 1000 * s16 * s16 := Nat.lt_of_not_ge hnum
            have hltR : 4004 * ((q.1 : ℝ) + 32) ^ 2 < 1000 * (s16 : ℝ) ^ 2 := by
              have h := (Nat.cast_lt (α := ℝ)).mpr hlt
              push_cast at h; nlinarith
            have hs_sq_ge : ((s16 : ℝ) / 64) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
            have h1 : (1001 / 1000 : ℝ) * ((q.1 : ℝ) / 32 + 1) ^ 2 / s ^ 2 ≤
                (1001 / 1000 : ℝ) * ((q.1 : ℝ) / 32 + 1) ^ 2 / ((s16 : ℝ) / 64) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hs_sq_ge
            have h2 : (1001 / 1000 : ℝ) * ((q.1 : ℝ) / 32 + 1) ^ 2 / ((s16 : ℝ) / 64) ^ 2 < 1 := by
              rw [div_lt_one (by positivity)]
              linarith
            linarith
          rw [max_eq_left hneg, mul_zero]
      · rw [if_neg hcond, mul_zero]
        positivity
  unfold evalLNum
  rw [Nat.cast_add, add_div]
  have hcast1 : ((1984 * (500211712 - 1000 * s16 * s16) : ℕ) : ℝ) =
      1984 * (500211712 - 1000 * (s16 : ℝ) ^ 2) := by
    rw [Nat.cast_mul, Nat.cast_sub h100s]
    push_cast
    ring
  rw [hcast1]
  exact add_le_add hexp_part (hstep_part steps)

end DoubleChen.PrimeSieve.Fine

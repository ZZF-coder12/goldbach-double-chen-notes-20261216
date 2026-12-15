/- Adapted under Apache-2.0 from wenan4,
   https://gist.github.com/wenan4/f180ef8cece99b59eddb858e07cefe4d
   and Goldbach-Proofs Conjectures/Cuts/Task53315ea94d81272b7a2b7e5e.lean.
   This variant uses beta 5, a finer Euler bound and new step certificates. -/
import FineBetaOps

open scoped BigOperators
namespace DoubleChen.PrimeSieve.Fine

set_option maxRecDepth 4096
private lemma majorFun_step_bounds :
    (∀ s : ℝ, (4 : ℝ) ≤ s →
      16 * ((1 / 1000 : ℝ) * expTail (s - 1) + (1001 / 1000 : ℝ) / s ^ 2 * phiTail s (s - 1)) +
        (stepsB.map fun q => (q.2 : ℝ) / 10000 *
          (if s < (q.1 : ℝ) / 32 + 1 then max 0 ((1001 / 1000 : ℝ) * ((q.1 : ℝ) / 32 + 1) ^ 2 / s ^ 2 - 1) else 0)).sum ≤
        majorFun stepsA s) ∧
    (∀ s : ℝ, (5 : ℝ) ≤ s →
      16 * ((1 / 1000 : ℝ) * expTail (s - 1) + (1001 / 1000 : ℝ) / s ^ 2 * phiTail s (s - 1)) +
        (stepsA.map fun q => (q.2 : ℝ) / 10000 *
          (if s < (q.1 : ℝ) / 32 + 1 then max 0 ((1001 / 1000 : ℝ) * ((q.1 : ℝ) / 32 + 1) ^ 2 / s ^ 2 - 1) else 0)).sum ≤
        majorFun stepsB s) := by
  have hge10 : ∀ (stepsIn stepsOut : List (ℕ × ℕ)) (hcap : ∀ p ∈ stepsIn, p.1 ≤ 288) (s : ℝ),
      10 ≤ s →
      16 * ((1 / 1000 : ℝ) * expTail (s - 1) + (1001 / 1000 : ℝ) / s ^ 2 * phiTail s (s - 1)) +
        (stepsIn.map fun q => (q.2 : ℝ) / 10000 *
          (if s < (q.1 : ℝ) / 32 + 1 then max 0 ((1001 / 1000 : ℝ) * ((q.1 : ℝ) / 32 + 1) ^ 2 / s ^ 2 - 1) else 0)).sum ≤
        majorFun stepsOut s := by
    intro stepsIn stepsOut hcap s hs10
    have hzero : (stepsIn.map fun q => (q.2 : ℝ) / 10000 *
        (if s < (q.1 : ℝ) / 32 + 1 then max 0 ((1001 / 1000 : ℝ) * ((q.1 : ℝ) / 32 + 1) ^ 2 / s ^ 2 - 1) else 0)).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      have hq72 : (q.1 : ℝ) ≤ 288 := by exact_mod_cast hcap q hq
      have hnot : ¬ (s < (q.1 : ℝ) / 32 + 1) := by linarith
      simp [hnot]
    rw [hzero, add_zero]
    have hexp_sm1 : expTail (s - 1) = Real.exp (-(s - 1)) := by
      unfold expTail; rw [max_eq_left (by linarith)]
    have hphi_sm1 : phiTail s (s - 1) = Real.exp (-(s - 1)) * (2 * (s + 1)) := by
      unfold phiTail
      split_ifs with h9
      · have hs10eq : s = 10 := by linarith
        subst hs10eq; ring_nf
      · ring_nf
    rw [hexp_sm1, hphi_sm1]
    have hsteps_nn : 0 ≤ (stepsOut.map fun p => if s ≤ (p.1 : ℝ) / 32 then (p.2 : ℝ) / 10000 else 0).sum := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
      split_ifs <;> positivity
    have hmaj_ge : 16 * Real.exp (-s) ≤ majorFun stepsOut s := by
      unfold majorFun expTail
      rw [max_eq_left (by linarith)]
      linarith
    refine le_trans ?_ hmaj_ge
    have hsplit_e : Real.exp (-(s - 1)) = Real.exp 1 * Real.exp (-s) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit_e]
    have hehi : Real.exp 1 < 2719 / 1000 := by linarith [Real.exp_one_lt_d9]
    have hspos : 0 < s := by linarith
    have hcoeff : (1 / 1000 : ℝ) * Real.exp 1 + (1001 / 1000 : ℝ) / s ^ 2 * (Real.exp 1 * (2 * (s + 1))) ≤ 1 := by
      have hdiv : 2 * (s + 1) / s ^ 2 ≤ 22 / 100 := by
        rw [div_le_iff₀ (sq_pos_of_pos hspos)]
        nlinarith
      have heq : (1001 / 1000 : ℝ) / s ^ 2 * (Real.exp 1 * (2 * (s + 1))) =
          (1001 / 1000 : ℝ) * Real.exp 1 * (2 * (s + 1) / s ^ 2) := by ring
      rw [heq]
      have h1 : (1001 / 1000 : ℝ) * Real.exp 1 * (2 * (s + 1) / s ^ 2) ≤
          (1001 / 1000 : ℝ) * (2719 / 1000 : ℝ) * (22 / 100 : ℝ) := by
        have hpos1 : 0 ≤ (1001 / 1000 : ℝ) * Real.exp 1 := by positivity
        calc
          _ ≤ (1001 / 1000 : ℝ) * Real.exp 1 * (22 / 100 : ℝ) := mul_le_mul_of_nonneg_left hdiv hpos1
          _ ≤ (1001 / 1000 : ℝ) * (2719 / 1000 : ℝ) * (22 / 100 : ℝ) := by nlinarith
      nlinarith
    have hexp_nn : 0 < Real.exp (-s) := Real.exp_pos _
    have hrew : 16 * ((1 / 1000 : ℝ) * (Real.exp 1 * Real.exp (-s)) +
        (1001 / 1000 : ℝ) / s ^ 2 * (Real.exp 1 * Real.exp (-s) * (2 * (s + 1)))) =
        16 * Real.exp (-s) * ((1 / 1000 : ℝ) * Real.exp 1 + (1001 / 1000 : ℝ) / s ^ 2 * (Real.exp 1 * (2 * (s + 1)))) := by
      ring
    rw [hrew]
    nlinarith
  have htail910 : ∀ (stepsIn stepsOut : List (ℕ × ℕ)) (hchk : checkTail stepsIn = true) (s : ℝ),
      9 ≤ s → s < 10 →
      16 * ((1 / 1000 : ℝ) * expTail (s - 1) + (1001 / 1000 : ℝ) / s ^ 2 * phiTail s (s - 1)) +
        (stepsIn.map fun q => (q.2 : ℝ) / 10000 *
          (if s < (q.1 : ℝ) / 32 + 1 then max 0 ((1001 / 1000 : ℝ) * ((q.1 : ℝ) / 32 + 1) ^ 2 / s ^ 2 - 1) else 0)).sum ≤
        majorFun stepsOut s := by
    intro stepsIn stepsOut hchk s hs9 hs10
    set k : ℕ := Nat.floor (16 * (s - 9)) with hk_def
    have hk_lt : k < 16 := by
      rw [hk_def, Nat.floor_lt (by linarith)]
      push_cast
      linarith
    have hk_lo : (k : ℝ) ≤ 16 * (s - 9) := Nat.floor_le (by linarith)
    have hk_hi : 16 * (s - 9) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    set s16 : ℕ := 4 * (144 + k)
    have hs16_le : (s16 : ℝ) / 64 ≤ s := by
      dsimp only [s16]; push_cast; linarith
    have h1 := evalLNum_bound (steps := stepsIn) (s := s) (s16 := s16) (by omega) (by omega) hs16_le hs10
    have hchk_k : 24576 * evalLNum stepsIn s16 ≤
        1968000 * (24576 + 48 * (k + 1) * (k + 1) - 1536 * (k + 1) - (k + 1) * (k + 1) * (k + 1)) * s16 * s16 := by
      have hall := List.all_eq_true.mp hchk
      simpa [s16] using hall k (List.mem_range.mpr hk_lt)
    have hm_le : k + 1 ≤ 16 := by omega
    have hsub1 : 1536 * (k + 1) + (k + 1) * (k + 1) * (k + 1) ≤ 24576 + 48 * (k + 1) * (k + 1) := by
      nlinarith
    have hpoly_eq : ((24576 + 48 * (k + 1) * (k + 1) - 1536 * (k + 1) - (k + 1) * (k + 1) * (k + 1) : ℕ) : ℝ) / 24576 =
        1 - ((k + 1 : ℕ) : ℝ) / 16 + (((k + 1 : ℕ) : ℝ) / 16) ^ 2 / 2 - (((k + 1 : ℕ) : ℝ) / 16) ^ 3 / 6 := by
      have hsubA : 1536 * (k + 1) ≤ 24576 + 48 * (k + 1) * (k + 1) := by omega
      have hsubB : (k + 1) * (k + 1) * (k + 1) ≤ 24576 + 48 * (k + 1) * (k + 1) - 1536 * (k + 1) := by omega
      rw [Nat.cast_sub hsubB, Nat.cast_sub hsubA]
      push_cast
      ring
    have hchkR : (evalLNum stepsIn s16 : ℝ) / ((1000000000 : ℝ) * (s16 : ℝ) ^ 2) ≤
        16 * (123 / 1000000 : ℝ) *
          (1 - ((k + 1 : ℕ) : ℝ) / 16 + (((k + 1 : ℕ) : ℝ) / 16) ^ 2 / 2 - (((k + 1 : ℕ) : ℝ) / 16) ^ 3 / 6) := by
      rw [← hpoly_eq]
      have hchk' := (Nat.cast_le (α := ℝ)).mpr hchk_k
      push_cast at hchk'
      have hs16R : (0 : ℝ) < (s16 : ℝ) := by exact_mod_cast (show 0 < s16 by omega)
      rw [div_le_iff₀ (by positivity)]
      have heq : 16 * (123 / 1000000 : ℝ) *
          ((24576 + 48 * (k + 1) * (k + 1) - 1536 * (k + 1) - (k + 1) * (k + 1) * (k + 1) : ℕ) : ℝ) / 24576 *
          ((1000000000 : ℝ) * (s16 : ℝ) ^ 2) =
          (1968000 * ((24576 + 48 * (k + 1) * (k + 1) - 1536 * (k + 1) - (k + 1) * (k + 1) * (k + 1) : ℕ) : ℝ) *
            (s16 : ℝ) * (s16 : ℝ)) / 24576 := by
        ring
      have hmul : 16 * (123 / 1000000 : ℝ) *
          (((24576 + 48 * (k + 1) * (k + 1) - 1536 * (k + 1) - (k + 1) * (k + 1) * (k + 1) : ℕ) : ℝ) / 24576) *
          ((1000000000 : ℝ) * (s16 : ℝ) ^ 2) =
          (1968000 * ((24576 + 48 * (k + 1) * (k + 1) - 1536 * (k + 1) - (k + 1) * (k + 1) * (k + 1) : ℕ) : ℝ) *
            (s16 : ℝ) * (s16 : ℝ)) / 24576 := by
        ring
      rw [hmul, le_div_iff₀ (by norm_num)]
      linarith
    have hexp_low : 16 * (123 / 1000000 : ℝ) *
        (1 - ((k + 1 : ℕ) : ℝ) / 16 + (((k + 1 : ℕ) : ℝ) / 16) ^ 2 / 2 - (((k + 1 : ℕ) : ℝ) / 16) ^ 3 / 6) ≤
        16 * Real.exp (-s) := by
      have hcub := exp_neg_ge_cubic (x := ((k + 1 : ℕ) : ℝ) / 16) (by positivity)
      have hs_le : s ≤ 9 + ((k + 1 : ℕ) : ℝ) / 16 := by push_cast; linarith
      have hexp_s : Real.exp (-9) * Real.exp (-(((k + 1 : ℕ) : ℝ) / 16)) ≤ Real.exp (-s) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have h9lo := exp_neg_nine_bounds.1
      have hcub_nn : 0 ≤ Real.exp (-(((k + 1 : ℕ) : ℝ) / 16)) := (Real.exp_pos _).le
      nlinarith
    have hsteps_nn : 0 ≤ (stepsOut.map fun p => if s ≤ (p.1 : ℝ) / 32 then (p.2 : ℝ) / 10000 else 0).sum := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
      split_ifs <;> positivity
    have hmaj_ge : 16 * Real.exp (-s) ≤ majorFun stepsOut s := by
      unfold majorFun expTail
      rw [max_eq_left hs9]
      linarith
    linarith
  have hgrid : ∀ (stepsIn stepsOut : List (ℕ × ℕ)) (base8 : ℕ) (S : List ℕ),
      0 < base8 →
      base8 + S.length = 288 →
      checkGrid stepsIn base8 S = true →
      (∀ i < S.length, ((stepsOut.filter fun p => base8 + i + 1 ≤ p.1).map Prod.snd).sum = S.getD i 0) →
      ∀ s : ℝ, (base8 : ℝ) / 32 ≤ s → s < 9 →
      16 * ((1 / 1000 : ℝ) * expTail (s - 1) + (1001 / 1000 : ℝ) / s ^ 2 * phiTail s (s - 1)) +
        (stepsIn.map fun q => (q.2 : ℝ) / 10000 *
          (if s < (q.1 : ℝ) / 32 + 1 then max 0 ((1001 / 1000 : ℝ) * ((q.1 : ℝ) / 32 + 1) ^ 2 / s ^ 2 - 1) else 0)).sum ≤
        majorFun stepsOut s := by
    intro stepsIn stepsOut base8 S hbase hlen hchk hsumS s hlo hs9
    set i : ℕ := Nat.floor (32 * s - (base8 : ℝ)) with hi_def
    have hi_lt : i < S.length := by
      rw [hi_def, Nat.floor_lt (by linarith)]
      have h72 : (base8 : ℝ) + (S.length : ℝ) = 288 := by exact_mod_cast hlen
      linarith
    have hi_lo : (i : ℝ) ≤ 32 * s - (base8 : ℝ) := Nat.floor_le (by linarith)
    have hi_hi : 32 * s - (base8 : ℝ) < (i : ℝ) + 1 := Nat.lt_floor_add_one _
    set s16 : ℕ := 2 * (base8 + i)
    have hs16_pos : 0 < s16 := by omega
    have hs16_le : (s16 : ℝ) / 64 ≤ s := by dsimp only [s16]; push_cast; linarith
    have hs16_lt : s16 < 640 := by omega
    have h1 := evalLNum_bound (steps := stepsIn) (s := s) (s16 := s16) hs16_pos hs16_lt hs16_le (by linarith)
    have hchk_i : evalLNum stepsIn s16 ≤ (1968000 + 100000 * S.getD i 0) * s16 * s16 := by
      have hall := List.all_eq_true.mp hchk
      simpa [s16] using hall i (List.mem_range.mpr hi_lt)
    have hchkR : (evalLNum stepsIn s16 : ℝ) / ((1000000000 : ℝ) * (s16 : ℝ) ^ 2) ≤
        16 * (123 / 1000000 : ℝ) + (S.getD i 0 : ℝ) / 10000 := by
      have hchk' := (Nat.cast_le (α := ℝ)).mpr hchk_i
      push_cast at hchk'
      have hs16R : (0 : ℝ) < (s16 : ℝ) := by exact_mod_cast hs16_pos
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hmaj_ge : 16 * (123 / 1000000 : ℝ) + (S.getD i 0 : ℝ) / 10000 ≤ majorFun stepsOut s := by
      unfold majorFun expTail
      rw [max_eq_right hs9.le]
      have h9lo := exp_neg_nine_bounds.1
      have hstep_ge : (S.getD i 0 : ℝ) / 10000 ≤
          (stepsOut.map fun p => if s ≤ (p.1 : ℝ) / 32 then (p.2 : ℝ) / 10000 else 0).sum := by
        rw [← hsumS i hi_lt]
        have hlist_ge : ∀ (l : List (ℕ × ℕ)),
            (((l.filter fun p => base8 + i + 1 ≤ p.1).map Prod.snd).sum : ℕ) / (10000 : ℝ) ≤
              (l.map fun p => if s ≤ (p.1 : ℝ) / 32 then (p.2 : ℝ) / 10000 else 0).sum := by
          intro l
          induction l with
          | nil => simp
          | cons p rest ih =>
            simp only [List.filter_cons, List.map_cons, List.sum_cons]
            split_ifs with hdec hsle
            · simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
              linarith
            · exfalso
              have hp1 : (base8 : ℝ) + (i : ℝ) + 1 ≤ (p.1 : ℝ) := by
                have := of_decide_eq_true hdec
                exact_mod_cast this
              exact hsle (by linarith)
            · have : (0 : ℝ) ≤ (p.2 : ℝ) / 10000 := by positivity
              linarith
            · linarith
        exact hlist_ge stepsOut
      linarith
    linarith
  constructor
  · intro s hs
    by_cases h9 : s < 9
    · exact hgrid stepsB stepsA 128 certSA (by omega) rfl cert_gridA_ok cert_stepsA_sum s (by linarith) h9
    · push Not at h9
      by_cases h10 : s < 10
      · exact htail910 stepsB stepsA cert_tailA_ok s h9 h10
      · exact hge10 stepsB stepsA cert_stepsB_le_72 s (not_lt.mp h10)
  · intro s hs
    by_cases h9 : s < 9
    · exact hgrid stepsA stepsB 160 certSB (by omega) rfl cert_gridB_ok cert_stepsB_sum s (by linarith) h9
    · push Not at h9
      by_cases h10 : s < 10
      · exact htail910 stepsA stepsB cert_tailB_ok s h9 h10
      · exact hge10 stepsA stepsB cert_stepsA_le_72 s (not_lt.mp h10)


private lemma majorFun_stepsB_ge_one {u : ℝ} (hu : u ≤ 5) :
    1 ≤ majorFun stepsB u := by
  unfold majorFun expTail
  have hu9 : u ≤ 9 := by linarith
  rw [max_eq_right hu9]
  have h9lo := exp_neg_nine_bounds.1
  have hge : (9981 : ℝ) / 10000 ≤
      (stepsB.map fun p => if u ≤ (p.1 : ℝ) / 32 then (p.2 : ℝ) / 10000 else 0).sum := by
    have hall : ∀ p ∈ stepsB, u ≤ (p.1 : ℝ) / 32 := by
      intro p hp
      have h44 : 160 ≤ p.1 := by
        have hdec : ∀ q ∈ stepsB, 160 ≤ q.1 := by decide
        exact hdec p hp
      have h44R : (160 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast h44
      linarith
    have heq : (stepsB.map fun p => if u ≤ (p.1 : ℝ) / 32 then (p.2 : ℝ) / 10000 else 0).sum =
        ((stepsB.map Prod.snd).sum : ℕ) / (10000 : ℝ) := by
      have hgen : ∀ (l : List (ℕ × ℕ)), (∀ p ∈ l, u ≤ (p.1 : ℝ) / 32) →
          (l.map fun p => if u ≤ (p.1 : ℝ) / 32 then (p.2 : ℝ) / 10000 else 0).sum =
            ((l.map Prod.snd).sum : ℕ) / (10000 : ℝ) := by
        intro l hl
        induction l with
        | nil => simp
        | cons p rest ih =>
          simp only [List.map_cons, List.sum_cons, if_pos (hl p List.mem_cons_self),
            Nat.cast_add, add_div]
          rw [ih (fun q hq => hl q (List.mem_cons_of_mem p hq))]
      exact hgen stepsB hall
    rw [heq, cert_stepsB_all_sum]
    norm_num
  linarith

lemma sieve_main_bound : ∀ (y : ℕ) (n : ℕ) (D : ℝ),
    w0Const ≤ y → 1 < D →
    ((4 : ℝ) ≤ Real.log D / Real.log (y : ℝ) →
      Gbig n true D y - Vbig n y ≤ majorFun stepsA (Real.log D / Real.log (y : ℝ)) * Vbig n y) ∧
    (Vbig n y - Gbig n false D y ≤ majorFun stepsB (Real.log D / Real.log (y : ℝ)) * Vbig n y) := by
  intro y
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    intro n D hy hD
    set s := Real.log D / Real.log (y : ℝ) with hs_def
    have h11 : 11 ≤ y := w0Const_ge.trans hy
    have hlogy : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
    have hlogD : 0 < Real.log D := Real.log_pos hD
    have hVpos : 0 < Vbig n y := Vbig_pos n y
    constructor
    · -- Upper sieve bound (Gbig true - Vbig ≤ majorFun stepsA s * Vbig)
      intro hs92
      rw [Gbig_sub_Vbig_true n D y hy]
      have hterm : ∑ p ∈ (Finset.Ico w0Const y).filter Nat.Prime,
          nuVal n p * (Vbig n p - Gbig n false (D / (p : ℝ)) p) ≤
          ∑ p ∈ (Finset.Ico w0Const y).filter Nat.Prime,
            nuVal n p * majorFun stepsB (Real.log D / Real.log (p : ℝ) - 1) * Vbig n p := by
        apply Finset.sum_le_sum
        intro p hp
        have hpI := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
        have hpP : p.Prime := (Finset.mem_filter.mp hp).2
        have hnu : 0 ≤ nuVal n p := nuVal_nonneg (by have := w0Const_ge; omega)
        have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
        have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpP.one_lt)
        have hDp : 1 < D / (p : ℝ) := by
          rw [one_lt_div hppos]
          have hlp : Real.log (p : ℝ) < Real.log (y : ℝ) :=
            Real.log_lt_log hppos (by exact_mod_cast hpI.2)
          have hld : (4 : ℝ) * Real.log (y : ℝ) ≤ Real.log D :=
            (le_div_iff₀ hlogy).mp hs92
          exact (Real.log_lt_log_iff hppos (by linarith)).mp (by linarith)
        have hih := (ih p hpI.2 n (D / (p : ℝ)) hpI.1 hDp).2
        have harg : Real.log (D / (p : ℝ)) / Real.log (p : ℝ) = Real.log D / Real.log (p : ℝ) - 1 := by
          rw [Real.log_div (by linarith) hppos.ne']
          field_simp [hlogp.ne']
        rw [harg] at hih
        calc
          nuVal n p * (Vbig n p - Gbig n false (D / (p : ℝ)) p)
            ≤ nuVal n p * (majorFun stepsB (Real.log D / Real.log (p : ℝ) - 1) * Vbig n p) :=
              mul_le_mul_of_nonneg_left hih hnu
          _ = nuVal n p * majorFun stepsB (Real.log D / Real.log (p : ℝ) - 1) * Vbig n p := by ring
      refine hterm.trans ((op_majorFun_le stepsB hy hD).trans ?_)
      exact mul_le_mul_of_nonneg_right (majorFun_step_bounds.1 s hs92) hVpos.le
    · -- Lower sieve bound (Vbig - Gbig false ≤ majorFun stepsB s * Vbig)
      by_cases htr : Real.log D ≤ (5 : ℝ) * Real.log (y : ℝ)
      · have hempty : sieveSupp false D y = ∅ := by rw [sieveSupp]; simp [htr]
        have hG0 : Gbig n false D y = 0 := by unfold Gbig; rw [hempty, Finset.sum_empty]
        rw [hG0, sub_zero]
        have hsle : s ≤ 5 := (div_le_iff₀ hlogy).mpr htr
        have hge1 := majorFun_stepsB_ge_one hsle
        nlinarith
      · push_neg at htr
        have hs112 : (5 : ℝ) < s := (lt_div_iff₀ hlogy).mpr htr
        rw [Vbig_sub_Gbig_false n D y hy htr]
        have hterm : ∑ p ∈ (Finset.Ico w0Const y).filter Nat.Prime,
            nuVal n p * (Gbig n true (D / (p : ℝ)) p - Vbig n p) ≤
            ∑ p ∈ (Finset.Ico w0Const y).filter Nat.Prime,
              nuVal n p * majorFun stepsA (Real.log D / Real.log (p : ℝ) - 1) * Vbig n p := by
          apply Finset.sum_le_sum
          intro p hp
          have hpI := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
          have hpP : p.Prime := (Finset.mem_filter.mp hp).2
          have hnu : 0 ≤ nuVal n p := nuVal_nonneg (by have := w0Const_ge; omega)
          have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
          have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpP.one_lt)
          have hlp : Real.log (p : ℝ) < Real.log (y : ℝ) :=
            Real.log_lt_log hppos (by exact_mod_cast hpI.2)
          have hDp : 1 < D / (p : ℝ) := by
            rw [one_lt_div hppos]
            exact (Real.log_lt_log_iff hppos (by linarith)).mp (by linarith)
          have harg : Real.log (D / (p : ℝ)) / Real.log (p : ℝ) = Real.log D / Real.log (p : ℝ) - 1 := by
            rw [Real.log_div (by linarith) hppos.ne']
            field_simp [hlogp.ne']
          have harg_ge : (4 : ℝ) ≤ Real.log (D / (p : ℝ)) / Real.log (p : ℝ) := by
            rw [harg]
            have : Real.log D / Real.log (y : ℝ) < Real.log D / Real.log (p : ℝ) :=
              div_lt_div_of_pos_left hlogD hlogp hlp
            linarith
          have hih := (ih p hpI.2 n (D / (p : ℝ)) hpI.1 hDp).1 harg_ge
          rw [harg] at hih
          calc
            nuVal n p * (Gbig n true (D / (p : ℝ)) p - Vbig n p)
              ≤ nuVal n p * (majorFun stepsA (Real.log D / Real.log (p : ℝ) - 1) * Vbig n p) :=
                mul_le_mul_of_nonneg_left hih hnu
            _ = nuVal n p * majorFun stepsA (Real.log D / Real.log (p : ℝ) - 1) * Vbig n p := by ring
        refine hterm.trans ((op_majorFun_le stepsA hy hD).trans ?_)
        exact mul_le_mul_of_nonneg_right (majorFun_step_bounds.2 s hs112.le) hVpos.le


private lemma final_majorant {s : ℝ} (hs : (191/32 : ℝ) < s)
    (steps : List (ℕ × ℕ)) (v : ℕ)
    (h : ((steps.filter fun p => 192 ≤ p.1).map Prod.snd).sum = v) :
    majorFun steps s ≤ 16 * (124/1000000 : ℝ) + (v:ℝ) / 10000 := by
  have hsum (l : List (ℕ × ℕ)) :
      (l.map fun p => if s ≤ (p.1:ℝ)/32 then (p.2:ℝ)/10000 else 0).sum ≤
        (((l.filter fun p => 192 ≤ p.1).map Prod.snd).sum : ℕ) / (10000:ℝ) := by
    induction l with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons,List.sum_cons,List.filter_cons]
      split_ifs with hsle hc
      · simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div]
        exact add_le_add le_rfl ih
      · exfalso
        have hp : p.1 ≤ 191 := by
          have := of_decide_eq_false (Bool.eq_false_iff.mpr hc)
          omega
        have hr : (p.1 : ℝ) ≤ 191 := by exact_mod_cast hp
        linarith
      · simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div]
        exact add_le_add (by positivity) ih
      · simpa only [zero_add] using ih
  have he : Real.exp (-max s 9) ≤ 124 / 1000000 :=
    (Real.exp_le_exp.mpr (neg_le_neg (le_max_right s 9))).trans exp_neg_nine_bounds.2
  have hv := hsum steps
  rw [h] at hv
  exact add_le_add (mul_le_mul_of_nonneg_left he (by norm_num)) hv

/-- Upper and lower sieve comparisons at the same cutoff. -/
lemma Gbig_upper {n y : ℕ} {D : ℝ} (hy : w0Const ≤ y) (hD : 1 < D)
    (hs : (191/32 : ℝ) < Real.log D / Real.log (y : ℝ)) :
    Gbig n true D y ≤ (1284384/1000000:ℝ) * Vbig n y := by
  have h := (sieve_main_bound y n D hy hD).1 (by linarith)
  have he := mul_le_mul_of_nonneg_right (final_majorant hs stepsA 2824 upper_trunc)
    (Vbig_pos n y).le
  linarith only [h,he]

lemma Gbig_lower {n y : ℕ} {D : ℝ} (hy : w0Const ≤ y) (hD : 1 < D)
    (hs : (191/32 : ℝ) < Real.log D / Real.log (y : ℝ)) :
    (724216/1000000:ℝ) * Vbig n y ≤ Gbig n false D y := by
  have h := (sieve_main_bound y n D hy hD).2
  have he := mul_le_mul_of_nonneg_right (final_majorant hs stepsB 2738 lower_trunc)
    (Vbig_pos n y).le
  linarith only [h,he]

#print axioms Gbig_upper
#print axioms Gbig_lower

end DoubleChen.PrimeSieve.Fine

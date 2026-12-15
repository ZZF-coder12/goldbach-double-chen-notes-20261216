/- Adapted under Apache-2.0 from wenan4,
   https://gist.github.com/wenan4/f180ef8cece99b59eddb858e07cefe4d
   and Goldbach-Proofs Conjectures/Cuts/Task53315ea94d81272b7a2b7e5e.lean.
   This variant uses beta 5, a finer Euler bound and new step certificates. -/
import DoubleChenBetaCore

open scoped BigOperators
namespace DoubleChen.PrimeSieve.Fine

private lemma one_sub_nuVal_ge_third {n r : ℕ} (hr : r.Prime) (h5 : 5 ≤ r) :
    (1 / 3 : ℝ) ≤ 1 - nuVal n r := by
  have hle := nuVal_le_two_div (n := n) hr h5
  have hr5 : (5 : ℝ) ≤ (r : ℝ) := by exact_mod_cast h5
  have h23 : 2 / ((r : ℝ) - 2) ≤ 2 / 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  linarith

/-! ## Section 2b: Mertens product ratio on large primes -/

noncomputable def w0Const : ℕ := Nat.ceil (Real.exp 55000) + 1

lemma w0Const_ge : 11 ≤ w0Const := by
  unfold w0Const
  have h1 : (55001 : ℝ) ≤ Real.exp 55000 := by
    have := Real.add_one_le_exp (55000 : ℝ)
    linarith
  have h2 : (55001 : ℝ) ≤ (Nat.ceil (Real.exp 55000) : ℝ) := h1.trans (Nat.le_ceil _)
  have h3 : 55001 ≤ Nat.ceil (Real.exp 55000) := by exact_mod_cast h2
  omega

private lemma log_w0Const_sub_one_ge : (55000 : ℝ) ≤ Real.log ((w0Const - 1 : ℕ) : ℝ) := by
  have hsub : w0Const - 1 = Nat.ceil (Real.exp 55000) := by
    unfold w0Const
    omega
  rw [hsub]
  have hle : Real.exp 55000 ≤ (Nat.ceil (Real.exp 55000) : ℝ) := Nat.le_ceil _
  have h1 := Real.log_le_log (Real.exp_pos 55000) hle
  rwa [Real.log_exp] at h1

private lemma log_one_sub_ge_neg_quad {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    -(t + 2 * t ^ 2) ≤ Real.log (1 - t) := by
  have h1t : 0 < 1 - t := by linarith
  have h := Real.one_sub_inv_le_log_of_pos h1t
  have hcmp : -(t + 2 * t ^ 2) ≤ 1 - (1 - t)⁻¹ := by
    have heq : 1 - (1 - t)⁻¹ = -t / (1 - t) := by
      field_simp [h1t.ne']
      ring
    rw [heq, le_div_iff₀ h1t]
    nlinarith [sq_nonneg t]
  linarith

private lemma neg_log_one_sub_nuVal_le {n p : ℕ} (hp : p.Prime) (h11 : 11 ≤ p) :
    -Real.log (1 - nuVal n p) ≤ 2 / (p : ℝ) + 24 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hpR : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h11
  have ht0 : 0 ≤ nuVal n p := nuVal_nonneg (by omega)
  have htle : nuVal n p ≤ 2 / ((p : ℝ) - 2) := nuVal_le_two_div hp (by omega)
  have ht1 : nuVal n p ≤ 1 / 2 := by
    have : 2 / ((p : ℝ) - 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hlog := log_one_sub_ge_neg_quad ht0 ht1
  have hsq : nuVal n p ^ 2 ≤ (2 / ((p : ℝ) - 2)) ^ 2 :=
    pow_le_pow_left₀ ht0 htle 2
  have hlin : 2 / ((p : ℝ) - 2) ≤ 2 / (p : ℝ) + 8 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    have hdiff : 2 / ((p : ℝ) - 2) - 2 / (p : ℝ) = 4 / ((p : ℝ) * ((p : ℝ) - 2)) := by
      field_simp [(by linarith : (p : ℝ) - 2 ≠ 0), (by linarith : (p : ℝ) ≠ 0)]
      ring
    have hcmp : 4 / ((p : ℝ) * ((p : ℝ) - 2)) ≤ 8 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
      nlinarith
    linarith
  have hquad : 2 * (2 / ((p : ℝ) - 2)) ^ 2 ≤ 16 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith
  have hcomb : nuVal n p + 2 * nuVal n p ^ 2 ≤ 2 / (p : ℝ) + 24 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    have h24 : 8 / ((p : ℝ) * ((p : ℝ) - 1)) + 16 / ((p : ℝ) * ((p : ℝ) - 1)) =
        24 / ((p : ℝ) * ((p : ℝ) - 1)) := by ring
    linarith
  linarith

private lemma sum_inv_mul_sub_one_le {a b : ℕ} (ha : 2 ≤ a) :
    ∑ m ∈ Finset.Icc a b, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 1 / ((a : ℝ) - 1) := by
  by_cases hab : b < a
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have : (0 : ℝ) < (a : ℝ) - 1 := by linarith
    positivity
  have htele : ∀ k : ℕ, a ≤ k →
      ∑ m ∈ Finset.Icc a k, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) =
        1 / ((a : ℝ) - 1) - 1 / (k : ℝ) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton]
      have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      field_simp [(by linarith : (a : ℝ) ≠ 0), (by linarith : (a : ℝ) - 1 ≠ 0)]
      ring
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega : a ≤ k + 1), ih]
      have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
      push_cast
      rw [add_sub_cancel_right]
      field_simp [(by linarith : (k : ℝ) ≠ 0), (by linarith : (k : ℝ) + 1 ≠ 0)]
      ring
  rw [htele b (by omega)]
  have : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
  linarith

noncomputable def Vbig (n y : ℕ) : ℝ :=
  ∏ p ∈ (Finset.Ico w0Const y).filter Nat.Prime, (1 - nuVal n p)

lemma Vbig_pos (n y : ℕ) : 0 < Vbig n y := by
  unfold Vbig
  apply Finset.prod_pos
  intro p hp
  have hpP : p.Prime := (Finset.mem_filter.mp hp).2
  have hge : 5 ≤ p := by
    have hw := w0Const_ge
    have hp1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
    omega
  linarith [one_sub_nuVal_ge_third (n := n) hpP hge]

lemma Vbig_ratio_le {n w y : ℕ} (hw : w0Const ≤ w) (hwy : w ≤ y) :
    Vbig n w / Vbig n y ≤ (1001 / 1000 : ℝ) * (Real.log (y : ℝ) / Real.log (w : ℝ)) ^ 2 := by
  have hVpos : 0 < Vbig n y := Vbig_pos n y
  have h11 : 11 ≤ w := w0Const_ge.trans hw
  have hwR : (11 : ℝ) ≤ (w : ℝ) := by exact_mod_cast h11
  have hyR : (w : ℝ) ≤ (y : ℝ) := by exact_mod_cast hwy
  have hlogw : 0 < Real.log (w : ℝ) := Real.log_pos (by linarith)
  have hlogy : 0 < Real.log (y : ℝ) := Real.log_pos (by linarith)
  -- Express Vbig n w / Vbig n y as (∏_{p ∈ [w, y), prime} (1 - nuVal n p))⁻¹
  have hprod_split : Vbig n y =
      Vbig n w * ∏ p ∈ (Finset.Ico w y).filter Nat.Prime, (1 - nuVal n p) := by
    unfold Vbig
    rw [← Finset.prod_union]
    · congr 1
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hlt : p < w
        · exact Or.inl ⟨⟨h1, hlt⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, h2.trans_le hwy⟩, hp⟩
        · exact ⟨⟨hw.trans h1, h2⟩, hp⟩
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      have hlt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp1).1).2
      have hge := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp2).1).1
      omega
  set Pmid := ∏ p ∈ (Finset.Ico w y).filter Nat.Prime, (1 - nuVal n p) with hPmid_def
  have hPmid_pos : 0 < Pmid := by
    apply Finset.prod_pos
    intro p hp
    have hpP : p.Prime := (Finset.mem_filter.mp hp).2
    have hge : 5 ≤ p := by have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1; omega
    linarith [one_sub_nuVal_ge_third (n := n) hpP hge]
  have hrat : Vbig n w / Vbig n y = Pmid⁻¹ := by
    rw [hprod_split]
    field_simp [(Vbig_pos n w).ne', hPmid_pos.ne']
  rw [hrat]
  -- Bound -log Pmid = ∑_{p ∈ [w, y), prime} (-log(1 - nuVal n p))
  have hneglog : -Real.log Pmid ≤
      2 * Real.log (Real.log (y : ℝ) / Real.log (w : ℝ)) + 9 / 10000 := by
    have hlogP : Real.log Pmid =
        ∑ p ∈ (Finset.Ico w y).filter Nat.Prime, Real.log (1 - nuVal n p) := by
      rw [hPmid_def, Real.log_prod]
      intro p hp
      have hpP : p.Prime := (Finset.mem_filter.mp hp).2
      have hge : 5 ≤ p := by have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1; omega
      exact (by linarith [one_sub_nuVal_ge_third (n := n) hpP hge] : (0 : ℝ) < 1 - nuVal n p).ne'
    rw [hlogP, ← Finset.sum_neg_distrib]
    have hsum1 : ∑ p ∈ (Finset.Ico w y).filter Nat.Prime, -Real.log (1 - nuVal n p) ≤
        2 * (∑ p ∈ (Finset.Ioc (w - 1) y).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
          24 * (∑ m ∈ Finset.Icc w y, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1))) := by
      have hterm : ∑ p ∈ (Finset.Ico w y).filter Nat.Prime, -Real.log (1 - nuVal n p) ≤
          ∑ p ∈ (Finset.Ico w y).filter Nat.Prime,
            (2 / (p : ℝ) + 24 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpP : p.Prime := (Finset.mem_filter.mp hp).2
        have hge : 11 ≤ p := h11.trans (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
        exact neg_log_one_sub_nuVal_le hpP hge
      refine hterm.trans ?_
      rw [Finset.sum_add_distrib]
      have hpartA : ∑ p ∈ (Finset.Ico w y).filter Nat.Prime, (2 : ℝ) / (p : ℝ) ≤
          2 * ∑ p ∈ (Finset.Ioc (w - 1) y).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]
        have hsub : (Finset.Ico w y).filter Nat.Prime ⊆ (Finset.Ioc (w - 1) y).filter Nat.Prime := by
          intro p hp
          obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hpI
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hpP⟩
        calc
          ∑ p ∈ (Finset.Ico w y).filter Nat.Prime, (2 : ℝ) / (p : ℝ)
            = ∑ p ∈ (Finset.Ico w y).filter Nat.Prime, 2 * ((1 : ℝ) / (p : ℝ)) := by
              apply Finset.sum_congr rfl; intro p _; ring
          _ ≤ ∑ p ∈ (Finset.Ioc (w - 1) y).filter Nat.Prime, 2 * ((1 : ℝ) / (p : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      have hpartB : ∑ p ∈ (Finset.Ico w y).filter Nat.Prime, (24 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
          24 * ∑ m ∈ Finset.Icc w y, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
        rw [Finset.mul_sum]
        have hsub : (Finset.Ico w y).filter Nat.Prime ⊆ Finset.Icc w y := by
          intro p hp
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
          exact Finset.mem_Icc.mpr ⟨h1, h2.le⟩
        calc
          ∑ p ∈ (Finset.Ico w y).filter Nat.Prime, (24 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
            = ∑ p ∈ (Finset.Ico w y).filter Nat.Prime, 24 * ((1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
              apply Finset.sum_congr rfl; intro p _; ring
          _ ≤ ∑ m ∈ Finset.Icc w y, 24 * ((1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1))) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ => by
                have hmR : (11 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (h11.trans (Finset.mem_Icc.mp hm).1)
                have : (0 : ℝ) < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
                positivity)
      linarith
    have hmert := sum_inv_prime_Ioc_le (a := w - 1) (b := y) (by omega) (by omega)
    have htail := sum_inv_mul_sub_one_le (a := w) (b := y) (by omega)
    have hlogwm1_ge : (55000 : ℝ) ≤ Real.log ((w - 1 : ℕ) : ℝ) := by
      refine log_w0Const_sub_one_ge.trans ?_
      apply Real.log_le_log
      · have := w0Const_ge; exact_mod_cast (by omega : 0 < w0Const - 1)
      · exact_mod_cast (by omega : w0Const - 1 ≤ w - 1)
    have hlogwm1_pos : 0 < Real.log ((w - 1 : ℕ) : ℝ) := by linarith
    have hwm1_ge : (55000 : ℝ) ≤ (w : ℝ) - 1 := by
      have hcast : ((w - 1 : ℕ) : ℝ) = (w : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ w), Nat.cast_one]
      have hlogle : Real.log ((w - 1 : ℕ) : ℝ) ≤ ((w - 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by rw [hcast]; linarith)
      linarith
    -- Compare log(log y / log(w-1)) to log(log y / log w)
    have hlogdiff : Real.log (Real.log (y : ℝ) / Real.log ((w - 1 : ℕ) : ℝ)) -
        Real.log (Real.log (y : ℝ) / Real.log (w : ℝ)) ≤ 1 / Real.log ((w - 1 : ℕ) : ℝ) := by
      rw [Real.log_div hlogy.ne' hlogwm1_pos.ne', Real.log_div hlogy.ne' hlogw.ne']
      have heq : Real.log (Real.log (y : ℝ)) - Real.log (Real.log ((w - 1 : ℕ) : ℝ)) -
          (Real.log (Real.log (y : ℝ)) - Real.log (Real.log (w : ℝ))) =
          Real.log (Real.log (w : ℝ) / Real.log ((w - 1 : ℕ) : ℝ)) := by
        rw [Real.log_div hlogw.ne' hlogwm1_pos.ne']
        ring
      rw [heq]
      have h1 : Real.log (Real.log (w : ℝ) / Real.log ((w - 1 : ℕ) : ℝ)) ≤
          Real.log (w : ℝ) / Real.log ((w - 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hlogw hlogwm1_pos)
      have h2 : Real.log (w : ℝ) - Real.log ((w - 1 : ℕ) : ℝ) ≤ 1 := by
        have hcast : ((w - 1 : ℕ) : ℝ) = (w : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ w), Nat.cast_one]
        have hwm1_pos : (0 : ℝ) < ((w - 1 : ℕ) : ℝ) := by rw [hcast]; linarith
        rw [← Real.log_div (by linarith) hwm1_pos.ne']
        have hle := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < (w : ℝ)) hwm1_pos)
        have hdiv : (w : ℝ) / ((w - 1 : ℕ) : ℝ) - 1 = 1 / ((w : ℝ) - 1) := by
          rw [hcast]
          field_simp [(by linarith : (w : ℝ) - 1 ≠ 0)]
          ring
        have h1le : 1 / ((w : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      have h3 : Real.log (w : ℝ) / Real.log ((w - 1 : ℕ) : ℝ) - 1 =
          (Real.log (w : ℝ) - Real.log ((w - 1 : ℕ) : ℝ)) / Real.log ((w - 1 : ℕ) : ℝ) := by
        field_simp [hlogwm1_pos.ne']
      rw [h3] at h1
      exact h1.trans (div_le_div_of_nonneg_right h2 hlogwm1_pos.le)
    have h22 : 22 / Real.log ((w - 1 : ℕ) : ℝ) ≤ 22 / 55000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogwm1_ge
    have h24 : 24 / ((w : ℝ) - 1) ≤ 24 / 55000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hwm1_ge
    have hmul24 : 24 * (1 / ((w : ℝ) - 1)) = 24 / ((w : ℝ) - 1) := by ring
    have hmul22 : 2 * (1 / Real.log ((w - 1 : ℕ) : ℝ)) + 2 * (10 / Real.log ((w - 1 : ℕ) : ℝ)) =
        22 / Real.log ((w - 1 : ℕ) : ℝ) := by ring
    linarith
  -- Exponentiate hneglog!
  have hexp_le := Real.exp_le_exp.mpr hneglog
  rw [Real.exp_neg, Real.exp_log hPmid_pos] at hexp_le
  refine hexp_le.trans ?_
  rw [Real.exp_add]
  have hsq : Real.exp (2 * Real.log (Real.log (y : ℝ) / Real.log (w : ℝ))) =
      (Real.log (y : ℝ) / Real.log (w : ℝ)) ^ 2 := by
    rw [mul_comm, Real.exp_mul, Real.exp_log (div_pos hlogy hlogw), Real.rpow_two]
  rw [hsq]
  have hexp9 : Real.exp (9 / 10000 : ℝ) ≤ 1001 / 1000 := by
    have h1 : (9991 / 10000 : ℝ) ≤ Real.exp (-(9 / 10000 : ℝ)) := by
      have := Real.add_one_le_exp (-(9 / 10000 : ℝ))
      linarith
    rw [Real.exp_neg] at h1
    have h2 : Real.exp (9 / 10000 : ℝ) ≤ (9991 / 10000 : ℝ)⁻¹ :=
      (le_inv_comm₀ (by norm_num : (0 : ℝ) < 9991 / 10000) (Real.exp_pos _)).mp h1
    linarith [h2]
  have hsq_nn : 0 ≤ (Real.log (y : ℝ) / Real.log (w : ℝ)) ^ 2 := sq_nonneg _
  nlinarith

lemma Vbig_ge_inv_log_sq {n y : ℕ} (hy : w0Const ≤ y) :
    1 / (Real.log (y : ℝ)) ^ 2 ≤ Vbig n y := by
  have hrat := Vbig_ratio_le (n := n) (w := w0Const) (y := y) le_rfl hy
  have hV0 : Vbig n w0Const = 1 := by
    unfold Vbig
    simp
  rw [hV0] at hrat
  have hVpos : 0 < Vbig n y := Vbig_pos n y
  have hw0_ge : (55000 : ℝ) ≤ Real.log (w0Const : ℝ) := by
    refine log_w0Const_sub_one_ge.trans ?_
    apply Real.log_le_log
    · have := w0Const_ge; exact_mod_cast (by omega : 0 < w0Const - 1)
    · exact_mod_cast (show w0Const - 1 ≤ w0Const by omega)
  have hlogy : 0 < Real.log (y : ℝ) := by
    have : Real.log (w0Const : ℝ) ≤ Real.log (y : ℝ) :=
      Real.log_le_log (by have := w0Const_ge; exact_mod_cast (by omega : 0 < w0Const))
        (by exact_mod_cast hy)
    linarith
  have h1 : (1001 / 1000 : ℝ) * (Real.log (y : ℝ) / Real.log (w0Const : ℝ)) ^ 2 ≤
      (Real.log (y : ℝ)) ^ 2 := by
    rw [div_pow]
    have hwsq : (1001 / 1000 : ℝ) ≤ (Real.log (w0Const : ℝ)) ^ 2 := by nlinarith
    have hdiv : (Real.log (y : ℝ)) ^ 2 / (Real.log (w0Const : ℝ)) ^ 2 ≤
        (Real.log (y : ℝ)) ^ 2 / (1001 / 1000 : ℝ) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hwsq
    have hmul : (1001 / 1000 : ℝ) * ((Real.log (y : ℝ)) ^ 2 / (1001 / 1000 : ℝ)) =
        (Real.log (y : ℝ)) ^ 2 := by ring
    nlinarith
  have h2 : 1 / Vbig n y ≤ (Real.log (y : ℝ)) ^ 2 := hrat.trans h1
  rw [div_le_iff₀ hVpos] at h2
  rw [div_le_iff₀ (sq_pos_of_pos hlogy)]
  linarith

/-! ## Section 3: Discrete beta-sieve (beta = 5) -/

noncomputable def gVal (n d : ℕ) : ℝ :=
  ∏ r ∈ d.primeFactors, nuVal n r

private lemma gVal_one (n : ℕ) : gVal n 1 = 1 := by
  simp [gVal]

private lemma gVal_mul_prime {n p d : ℕ} (hp : p.Prime) (_hd : d ≠ 0) (hndvd : ¬ (p ∣ d)) :
    gVal n (p * d) = nuVal n p * gVal n d := by
  unfold gVal
  have hcop : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hndvd
  rw [Nat.Coprime.primeFactors_mul hcop, hp.primeFactors, Finset.prod_union]
  · simp
  · rw [Finset.disjoint_singleton_left]
    intro hmem
    exact hndvd (Nat.dvd_of_mem_primeFactors hmem)

private lemma primeFactors_card_mul_prime {p d : ℕ} (hp : p.Prime) (_hd : d ≠ 0) (hndvd : ¬ (p ∣ d)) :
    (p * d).primeFactors.card = d.primeFactors.card + 1 := by
  have hcop : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hndvd
  rw [Nat.Coprime.primeFactors_mul hcop, hp.primeFactors, Finset.card_union_of_disjoint]
  · simp [Nat.add_comm]
  · rw [Finset.disjoint_singleton_left]
    intro hmem
    exact hndvd (Nat.dvd_of_mem_primeFactors hmem)

noncomputable def sieveSupp (isUpper : Bool) (D : ℝ) (y : ℕ) : Finset ℕ :=
  by
    classical
    exact
      if !isUpper ∧ Real.log D ≤ (5 : ℝ) * Real.log (y : ℝ) then ∅
      else insert 1 (((Finset.Ico w0Const y).filter Nat.Prime).attach.biUnion fun ⟨p, hp⟩ =>
        have _hlt : p < y := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2
        (sieveSupp (!isUpper) (D / (p : ℝ)) p).image (fun d => p * d))
termination_by y

lemma sieveSupp_props : ∀ (y : ℕ) (isUpper : Bool) (D : ℝ) (d : ℕ),
    d ∈ sieveSupp isUpper D y →
      1 ≤ d ∧ Squarefree d ∧ ∀ r ∈ d.primeFactors, w0Const ≤ r ∧ r < y := by
  intro y
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    intro isUpper D d hd
    rw [sieveSupp] at hd
    split_ifs at hd with htr
    · simp at hd
    · rw [Finset.mem_insert] at hd
      rcases hd with rfl | hd
      · refine ⟨le_rfl, squarefree_one, ?_⟩
        simp
      · rw [Finset.mem_biUnion] at hd
        obtain ⟨⟨p, hp⟩, _, hmem⟩ := hd
        obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hmem
        have hpI := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
        have hpP : p.Prime := (Finset.mem_filter.mp hp).2
        have ⟨hd1, hdsq, hdpr⟩ := ih p hpI.2 (!isUpper) (D / (p : ℝ)) d' hd'
        have hpndvd : ¬ (p ∣ d') := by
          intro hdvd
          have hpmem : p ∈ d'.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hpP, hdvd, by omega⟩
          exact absurd (hdpr p hpmem).2 (lt_irrefl p)
        have hcop : Nat.Coprime p d' := hpP.coprime_iff_not_dvd.mpr hpndvd
        refine ⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hpP.ne_zero (by omega)), ?_, ?_⟩
        · exact (Nat.squarefree_mul hcop).mpr ⟨hpP.squarefree, hdsq⟩
        · intro r hr
          rw [Nat.Coprime.primeFactors_mul hcop, hpP.primeFactors, Finset.mem_union,
            Finset.mem_singleton] at hr
          rcases hr with rfl | hr'
          · exact ⟨hpI.1, hpI.2⟩
          · have hlt := hdpr r hr'
            exact ⟨hlt.1, hlt.2.trans hpI.2⟩

lemma sieveSupp_lt_D : ∀ (y : ℕ) (D : ℝ),
    (0 < D → ∀ d ∈ sieveSupp false D y, (d : ℝ) < D) ∧
    (1 < D → ∀ d ∈ sieveSupp true D y, (d : ℝ) < D) := by
  intro y
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    intro D
    constructor
    · intro hD d hd
      rw [sieveSupp] at hd
      simp only [Bool.not_false, true_and] at hd
      split_ifs at hd with htr
      · simp at hd
      · push_neg at htr
        have h1ltD : 1 < D := by
          by_cases hy2 : y ≤ 1
          · have hly : Real.log (y : ℝ) = 0 := by
              rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl <;> simp
            rw [hly, mul_zero] at htr
            exact (Real.log_pos_iff hD.le).mp htr
          · have hly : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
            have hld : 0 < Real.log D := by linarith
            exact (Real.log_pos_iff hD.le).mp hld
        rw [Finset.mem_insert] at hd
        rcases hd with rfl | hd
        · simpa using h1ltD
        · rw [Finset.mem_biUnion] at hd
          obtain ⟨⟨p, hp⟩, _, hmem⟩ := hd
          obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hmem
          have hpI := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
          have hpP : p.Prime := (Finset.mem_filter.mp hp).2
          have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
          have hDp1 : 1 < D / (p : ℝ) := by
            rw [one_lt_div hppos]
            have hlp : Real.log (p : ℝ) ≤ Real.log (y : ℝ) :=
              Real.log_le_log hppos (by exact_mod_cast hpI.2.le)
            have hly_pos : 0 < Real.log (y : ℝ) :=
              Real.log_pos (by exact_mod_cast (lt_of_lt_of_le hpP.one_lt hpI.2.le))
            have hlt : Real.log (p : ℝ) < Real.log D := by linarith
            exact (Real.log_lt_log_iff hppos hD).mp hlt
          have hd'lt := (ih p hpI.2 (D / (p : ℝ))).2 hDp1 d' hd'
          rw [Nat.cast_mul]
          have := (lt_div_iff₀ hppos).mp hd'lt
          linarith
    · intro hD d hd
      rw [sieveSupp] at hd
      simp only [Bool.not_true, Bool.false_eq_true, false_and, ↓reduceIte] at hd
      rw [Finset.mem_insert] at hd
      rcases hd with rfl | hd
      · simpa using hD
      · rw [Finset.mem_biUnion] at hd
        obtain ⟨⟨p, hp⟩, _, hmem⟩ := hd
        obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hmem
        have hpI := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
        have hpP : p.Prime := (Finset.mem_filter.mp hp).2
        have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
        have hd'lt := (ih p hpI.2 (D / (p : ℝ))).1 (div_pos (by linarith) hppos) d' hd'
        rw [Nat.cast_mul]
        have := (lt_div_iff₀ hppos).mp hd'lt
        linarith

private lemma sum_sieveSupp_step (isUpper : Bool) (D : ℝ) (y : ℕ) (f : ℕ → ℝ)
    (hnot : ¬ (!isUpper ∧ Real.log D ≤ (5 : ℝ) * Real.log (y : ℝ))) :
    ∑ d ∈ sieveSupp isUpper D y, f d =
      f 1 + ∑ p ∈ (Finset.Ico w0Const y).filter Nat.Prime,
        ∑ d ∈ sieveSupp (!isUpper) (D / (p : ℝ)) p, f (p * d) := by
  classical
  have hunfold : sieveSupp isUpper D y =
      insert 1 (((Finset.Ico w0Const y).filter Nat.Prime).attach.biUnion fun ⟨p, hp⟩ =>
        (sieveSupp (!isUpper) (D / (p : ℝ)) p).image (fun d => p * d)) := by
    conv_lhs => rw [sieveSupp]
    simp only [hnot, ↓reduceIte]
  rw [hunfold]
  have h1not : (1 : ℕ) ∉ ((Finset.Ico w0Const y).filter Nat.Prime).attach.biUnion (fun ⟨p, _⟩ =>
      (sieveSupp (!isUpper) (D / (p : ℝ)) p).image (fun d => p * d)) := by
    rw [Finset.mem_biUnion]
    rintro ⟨⟨p, hp⟩, _, hmem⟩
    obtain ⟨d', _, heq⟩ := Finset.mem_image.mp hmem
    have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
    have h1 : p ∣ 1 := ⟨d', heq.symm⟩
    have := Nat.le_of_dvd (by decide) h1
    omega
  rw [Finset.sum_insert h1not]
  congr 1
  have hdisj : Set.PairwiseDisjoint
      ((((Finset.Ico w0Const y).filter Nat.Prime).attach : Finset _) : Set _)
      (fun x : {p // p ∈ (Finset.Ico w0Const y).filter Nat.Prime} =>
        (sieveSupp (!isUpper) (D / (x.1 : ℝ)) x.1).image (fun d => x.1 * d)) := by
    intro ⟨p₁, hp₁⟩ _ ⟨p₂, hp₂⟩ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp hm₁
    obtain ⟨d₂, hd₂, heq⟩ := Finset.mem_image.mp hm₂
    have hp₁P : p₁.Prime := (Finset.mem_filter.mp hp₁).2
    have hp₂P : p₂.Prime := (Finset.mem_filter.mp hp₂).2
    have hprops₁ := sieveSupp_props p₁ (!isUpper) (D / (p₁ : ℝ)) d₁ hd₁
    have hprops₂ := sieveSupp_props p₂ (!isUpper) (D / (p₂ : ℝ)) d₂ hd₂
    have hp1_ne_p2 : p₁ ≠ p₂ := fun h => hne (Subtype.ext h)
    -- Whichever of p₁, p₂ is larger divides the other's cofactor, contradiction!
    rcases lt_or_gt_of_ne hp1_ne_p2 with hlt | hgt
    · have hp₂dvd : p₂ ∣ p₁ * d₁ := ⟨d₂, heq.symm⟩
      rcases hp₂P.dvd_mul.mp hp₂dvd with h21 | h2d1
      · have := Nat.le_of_dvd hp₁P.pos h21; omega
      · have hmem : p₂ ∈ d₁.primeFactors := Nat.mem_primeFactors.mpr ⟨hp₂P, h2d1, by omega⟩
        have := (hprops₁.2.2 p₂ hmem).2
        omega
    · have hp₁dvd : p₁ ∣ p₂ * d₂ := ⟨d₁, heq⟩
      rcases hp₁P.dvd_mul.mp hp₁dvd with h12 | h1d2
      · have := Nat.le_of_dvd hp₂P.pos h12; omega
      · have hmem : p₁ ∈ d₂.primeFactors := Nat.mem_primeFactors.mpr ⟨hp₁P, h1d2, by omega⟩
        have := (hprops₂.2.2 p₁ hmem).2
        omega
  rw [Finset.sum_biUnion hdisj]
  rw [← Finset.sum_attach ((Finset.Ico w0Const y).filter Nat.Prime)]
  apply Finset.sum_congr rfl
  intro ⟨p, hp⟩ _
  have hpP : p.Prime := (Finset.mem_filter.mp hp).2
  rw [Finset.sum_image]
  intro a _ b _ hab
  exact Nat.eq_of_mul_eq_mul_left hpP.pos hab

def noBigPrime (y m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → w0Const ≤ p → p < y → ¬ (p ∣ m)

open scoped Classical in
lemma sieve_comb_ineq : ∀ (y : ℕ) (D : ℝ) (m : ℕ),
    (∑ d ∈ sieveSupp false D y,
      if d ∣ m then (-1 : ℝ) ^ d.primeFactors.card else 0) ≤
      (if noBigPrime y m then (1 : ℝ) else 0) ∧
    (if noBigPrime y m then (1 : ℝ) else 0) ≤
      (∑ d ∈ sieveSupp true D y,
        if d ∣ m then (-1 : ℝ) ^ d.primeFactors.card else 0) := by
  intro y
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    intro D m
    classical
    let w : ℕ → ℝ := fun d => if d ∣ m then (-1 : ℝ) ^ d.primeFactors.card else 0
    have hstep_gen : ∀ (isUpper : Bool),
        ¬ (!isUpper ∧ Real.log D ≤ (5 : ℝ) * Real.log (y : ℝ)) →
        ∑ d ∈ sieveSupp isUpper D y, w d =
          1 - ∑ p ∈ ((Finset.Ico w0Const y).filter Nat.Prime).filter (fun p => p ∣ m),
            ∑ d ∈ sieveSupp (!isUpper) (D / (p : ℝ)) p, w d := by
      intro isUpper hnot
      rw [sum_sieveSupp_step isUpper D y w hnot]
      have hw1 : w 1 = 1 := by simp [w]
      rw [hw1, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      symm
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p hp
      have hpP : p.Prime := (Finset.mem_filter.mp hp).2
      by_cases hpm : p ∣ m
      · simp only [hpm, ↓reduceIte, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro d hd
        have hprops := sieveSupp_props p (!isUpper) (D / (p : ℝ)) d hd
        have hpndvd : ¬ (p ∣ d) := by
          intro hpd
          have hmem := Nat.mem_primeFactors.mpr ⟨hpP, hpd, by omega⟩
          exact absurd (hprops.2.2 p hmem).2 (lt_irrefl p)
        have hcop : Nat.Coprime p d := hpP.coprime_iff_not_dvd.mpr hpndvd
        have hdvd_iff : p * d ∣ m ↔ d ∣ m := by
          constructor
          · exact fun h => dvd_of_mul_left_dvd h
          · exact fun h => hcop.mul_dvd_of_dvd_of_dvd hpm h
        simp only [w, hdvd_iff]
        split_ifs
        · rw [primeFactors_card_mul_prime hpP (by omega) hpndvd, pow_succ]
          ring
        · ring
      · simp only [hpm, ↓reduceIte]
        symm
        apply Finset.sum_eq_zero
        intro d _
        have hnotdvd : ¬ (p * d ∣ m) := fun h => hpm (dvd_of_mul_right_dvd h)
        simp [w, hnotdvd]
    set Sdiv := ((Finset.Ico w0Const y).filter Nat.Prime).filter (fun p => p ∣ m) with hSdiv
    have hno_iff : noBigPrime y m ↔ Sdiv = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      constructor
      · intro hno p hp
        obtain ⟨hpI, hpm⟩ := Finset.mem_filter.mp hp
        obtain ⟨hIco, hpP⟩ := Finset.mem_filter.mp hpI
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hIco
        exact hno p hpP h1 h2 hpm
      · intro hemp p hpP h1 h2 hpm
        exact hemp p (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2⟩, hpP⟩, hpm⟩)
    constructor
    · -- Lower bound (isUpper = false)
      by_cases htr : Real.log D ≤ (5 : ℝ) * Real.log (y : ℝ)
      · have hempty : sieveSupp false D y = ∅ := by
          rw [sieveSupp]; simp [htr]
        rw [hempty, Finset.sum_empty]
        split_ifs <;> norm_num
      · rw [hstep_gen false (by simp [htr])]
        by_cases hS : Sdiv = ∅
        · rw [hS, Finset.sum_empty, sub_zero, if_pos (hno_iff.mpr hS)]
        · rw [if_neg (fun h => hS (hno_iff.mp h))]
          have hSne : Sdiv.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
          set p₀ := Sdiv.min' hSne with hp₀_def
          have hp₀_mem : p₀ ∈ Sdiv := Finset.min'_mem Sdiv hSne
          have hp₀_lt : p₀ < y := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₀_mem).1).1).2
          have hno_p₀ : noBigPrime p₀ m := by
            intro q hqP hq1 hq2 hqm
            have hqmem : q ∈ Sdiv := Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hq1, hq2.trans hp₀_lt⟩, hqP⟩, hqm⟩
            have hle := Finset.min'_le Sdiv q hqmem
            omega
          have hterm_ge : ∀ p ∈ Sdiv,
              (if p = p₀ then (1 : ℝ) else 0) ≤ ∑ d ∈ sieveSupp true (D / (p : ℝ)) p, w d := by
            intro p hp
            have hplt : p < y := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
            have hih := (ih p hplt (D / (p : ℝ)) m).2
            by_cases hpp : p = p₀
            · subst hpp
              simpa [hno_p₀] using hih
            · rw [if_neg hpp]
              refine le_trans ?_ hih
              split_ifs <;> norm_num
          have hsum_ge : (1 : ℝ) ≤ ∑ p ∈ Sdiv, ∑ d ∈ sieveSupp true (D / (p : ℝ)) p, w d := by
            calc
              (1 : ℝ) = ∑ p ∈ Sdiv, if p = p₀ then (1 : ℝ) else 0 := by
                simp [hp₀_mem]
              _ ≤ ∑ p ∈ Sdiv, ∑ d ∈ sieveSupp true (D / (p : ℝ)) p, w d :=
                Finset.sum_le_sum hterm_ge
          simp only [Bool.not_false]
          linarith
    · -- Upper bound (isUpper = true)
      rw [hstep_gen true (by simp)]
      by_cases hS : Sdiv = ∅
      · rw [hS, Finset.sum_empty, sub_zero, if_pos (hno_iff.mpr hS)]
      · rw [if_neg (fun h => hS (hno_iff.mp h))]
        have hSne : Sdiv.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
        set p₀ := Sdiv.min' hSne with hp₀_def
        have hp₀_mem : p₀ ∈ Sdiv := Finset.min'_mem Sdiv hSne
        have hp₀_lt : p₀ < y := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₀_mem).1).1).2
        have hp₀_ge : w0Const ≤ p₀ := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₀_mem).1).1).1
        have hp₀_P : p₀.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₀_mem).1).2
        have hp₀_dvd : p₀ ∣ m := (Finset.mem_filter.mp hp₀_mem).2
        have hterm_le : ∀ p ∈ Sdiv,
            ∑ d ∈ sieveSupp false (D / (p : ℝ)) p, w d ≤ (if p = p₀ then (1 : ℝ) else 0) := by
          intro p hp
          have hplt : p < y := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
          have hih := (ih p hplt (D / (p : ℝ)) m).1
          by_cases hpp : p = p₀
          · subst hpp
            refine hih.trans ?_
            split_ifs <;> norm_num
          · rw [if_neg hpp]
            have hp0_lt_p : p₀ < p := lt_of_le_of_ne (Finset.min'_le Sdiv p hp) (Ne.symm hpp)
            have hnot_no : ¬ noBigPrime p m := fun hno => hno p₀ hp₀_P hp₀_ge hp0_lt_p hp₀_dvd
            simpa [hnot_no] using hih
        have hsum_le : ∑ p ∈ Sdiv, ∑ d ∈ sieveSupp false (D / (p : ℝ)) p, w d ≤ 1 := by
          calc
            _ ≤ ∑ p ∈ Sdiv, if p = p₀ then (1 : ℝ) else 0 := Finset.sum_le_sum hterm_le
            _ = 1 := by simp [hp₀_mem]
        simp only [Bool.not_true]
        linarith

/-! ## Section 3b: Main term Buchstab recursion and discrete operator bounds -/

noncomputable def Gbig (n : ℕ) (isUpper : Bool) (D : ℝ) (y : ℕ) : ℝ :=
  ∑ d ∈ sieveSupp isUpper D y, (-1 : ℝ) ^ d.primeFactors.card * gVal n d

private lemma sum_nuVal_Vbig_eq (n a b : ℕ) (ha : w0Const ≤ a) (hab : a ≤ b) :
    ∑ p ∈ (Finset.Ico a b).filter Nat.Prime, nuVal n p * Vbig n p = Vbig n a - Vbig n b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIco : Finset.Ico a (k + 1) = insert k (Finset.Ico a k) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : k ∉ Finset.Ico a k := by simp
    have hVstep : Vbig n (k + 1) = if k.Prime then Vbig n k * (1 - nuVal n k) else Vbig n k := by
      unfold Vbig
      have hIco2 : Finset.Ico w0Const (k + 1) = insert k (Finset.Ico w0Const k) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot2 : k ∉ Finset.Ico w0Const k := by simp
      rw [hIco2, Finset.filter_insert]
      split_ifs with hkp
      · rw [Finset.prod_insert (fun h => hnot2 (Finset.mem_filter.mp h).1), mul_comm]
      · rfl
    rw [hIco, Finset.filter_insert, hVstep]
    split_ifs with hkp
    · rw [Finset.sum_insert (fun h => hnot (Finset.mem_filter.mp h).1), ih]
      ring
    · exact ih

private lemma Vbig_buchstab (n y : ℕ) (hy : w0Const ≤ y) :
    Vbig n y = 1 - ∑ p ∈ (Finset.Ico w0Const y).filter Nat.Prime, nuVal n p * Vbig n p := by
  have h := sum_nuVal_Vbig_eq n w0Const y le_rfl hy
  have hV0 : Vbig n w0Const = 1 := by unfold Vbig; simp
  rw [hV0] at h
  linarith

private lemma Gbig_step (n : ℕ) (isUpper : Bool) (D : ℝ) (y : ℕ)
    (hnot : ¬ (!isUpper ∧ Real.log D ≤ (5 : ℝ) * Real.log (y : ℝ))) :
    Gbig n isUpper D y =
      1 - ∑ p ∈ (Finset.Ico w0Const y).filter Nat.Prime,
        nuVal n p * Gbig n (!isUpper) (D / (p : ℝ)) p := by
  unfold Gbig
  rw [sum_sieveSupp_step isUpper D y (fun d => (-1 : ℝ) ^ d.primeFactors.card * gVal n d) hnot]
  simp only [Nat.primeFactors_one, Finset.card_empty, pow_zero, gVal_one, mul_one]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  have hpP : p.Prime := (Finset.mem_filter.mp hp).2
  rw [← neg_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hprops := sieveSupp_props p (!isUpper) (D / (p : ℝ)) d hd
  have hpndvd : ¬ (p ∣ d) := by
    intro hpd
    have hmem := Nat.mem_primeFactors.mpr ⟨hpP, hpd, by omega⟩
    exact absurd (hprops.2.2 p hmem).2 (lt_irrefl p)
  rw [primeFactors_card_mul_prime hpP (by omega) hpndvd,
    gVal_mul_prime hpP (by omega) hpndvd, pow_succ]
  ring

lemma Gbig_sub_Vbig_true (n : ℕ) (D : ℝ) (y : ℕ) (hy : w0Const ≤ y) :
    Gbig n true D y - Vbig n y =
      ∑ p ∈ (Finset.Ico w0Const y).filter Nat.Prime,
        nuVal n p * (Vbig n p - Gbig n false (D / (p : ℝ)) p) := by
  rw [Gbig_step n true D y (by simp), Vbig_buchstab n y hy]
  simp only [Bool.not_true]
  have hsub : (1 - ∑ p ∈ (Finset.Ico w0Const y).filter Nat.Prime, nuVal n p * Gbig n false (D / (p : ℝ)) p) -
      (1 - ∑ p ∈ (Finset.Ico w0Const y).filter Nat.Prime, nuVal n p * Vbig n p) =
      ∑ p ∈ (Finset.Ico w0Const y).filter Nat.Prime,
        (nuVal n p * Vbig n p - nuVal n p * Gbig n false (D / (p : ℝ)) p) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hsub]
  apply Finset.sum_congr rfl
  intro p _; ring

lemma Vbig_sub_Gbig_false (n : ℕ) (D : ℝ) (y : ℕ) (hy : w0Const ≤ y)
    (hgt : (5 : ℝ) * Real.log (y : ℝ) < Real.log D) :
    Vbig n y - Gbig n false D y =
      ∑ p ∈ (Finset.Ico w0Const y).filter Nat.Prime,
        nuVal n p * (Gbig n true (D / (p : ℝ)) p - Vbig n p) := by
  rw [Gbig_step n false D y (by simp; linarith), Vbig_buchstab n y hy]
  simp only [Bool.not_false]
  have hsub : (1 - ∑ p ∈ (Finset.Ico w0Const y).filter Nat.Prime, nuVal n p * Vbig n p) -
      (1 - ∑ p ∈ (Finset.Ico w0Const y).filter Nat.Prime, nuVal n p * Gbig n true (D / (p : ℝ)) p) =
      ∑ p ∈ (Finset.Ico w0Const y).filter Nat.Prime,
        (nuVal n p * Gbig n true (D / (p : ℝ)) p - nuVal n p * Vbig n p) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hsub]
  apply Finset.sum_congr rfl
  intro p _; ring

/-! ## Section 3c: Discrete operator bounds for step functions and exponential tail -/

lemma op_step_le {n y : ℕ} {D t : ℝ} (hy : w0Const ≤ y) (hD : 1 < D) :
    let s := Real.log D / Real.log (y : ℝ)
    ∑ p ∈ (Finset.Ico w0Const y).filter Nat.Prime,
      nuVal n p * (if Real.log D / Real.log (p : ℝ) - 1 ≤ t then (1 : ℝ) else 0) * Vbig n p ≤
      (if s < t + 1 then max 0 ((1001 / 1000 : ℝ) * (t + 1) ^ 2 / s ^ 2 - 1) else 0) * Vbig n y := by
  dsimp only
  set s := Real.log D / Real.log (y : ℝ)
  set P := (Finset.Ico w0Const y).filter Nat.Prime
  set S := P.filter (fun p : ℕ => Real.log D / Real.log (p : ℝ) - 1 ≤ t)
  have hVpos : 0 < Vbig n y := Vbig_pos n y
  have hrew : ∑ p ∈ P, nuVal n p * (if Real.log D / Real.log (p : ℝ) - 1 ≤ t then (1 : ℝ) else 0) * Vbig n p =
      ∑ p ∈ S, nuVal n p * Vbig n p := by
    symm
    dsimp only [S]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _; split_ifs <;> ring
  rw [hrew]
  by_cases hSe : S = ∅
  · rw [hSe, Finset.sum_empty]
    apply mul_nonneg _ hVpos.le
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
    set p₀ := S.min' hSne
    have hp₀S : p₀ ∈ S := Finset.min'_mem S hSne
    have hp₀P : p₀ ∈ P := (Finset.mem_filter.mp hp₀S).1
    have hp₀I := Finset.mem_Ico.mp (Finset.mem_filter.mp hp₀P).1
    have hp₀t : Real.log D / Real.log (p₀ : ℝ) - 1 ≤ t := (Finset.mem_filter.mp hp₀S).2
    have h11 : 11 ≤ p₀ := w0Const_ge.trans hp₀I.1
    have hlogp₀ : 0 < Real.log (p₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p₀))
    have hlogy : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
    have hlogD : 0 < Real.log D := Real.log_pos hD
    have hlog_lt : Real.log (p₀ : ℝ) < Real.log (y : ℝ) :=
      Real.log_lt_log (by exact_mod_cast (by omega : 0 < p₀)) (by exact_mod_cast hp₀I.2)
    have hs_lt : s < t + 1 := by
      have h1 : Real.log D / Real.log (y : ℝ) < Real.log D / Real.log (p₀ : ℝ) :=
        div_lt_div_of_pos_left hlogD hlogp₀ hlog_lt
      linarith
    rw [if_pos hs_lt]
    have hsub : S ⊆ (Finset.Ico p₀ y).filter Nat.Prime := by
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      have hpI := Finset.mem_Ico.mp (Finset.mem_filter.mp hpP).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Finset.min'_le S p hp, hpI.2⟩,
        (Finset.mem_filter.mp hpP).2⟩
    have hsum_le : ∑ p ∈ S, nuVal n p * Vbig n p ≤ Vbig n p₀ - Vbig n y := by
      calc
        ∑ p ∈ S, nuVal n p * Vbig n p
          ≤ ∑ p ∈ (Finset.Ico p₀ y).filter Nat.Prime, nuVal n p * Vbig n p := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro p hp _
            have hge : 5 ≤ p := by
              have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1; omega
            exact mul_nonneg (nuVal_nonneg hge) (Vbig_pos n p).le
        _ = Vbig n p₀ - Vbig n y := sum_nuVal_Vbig_eq n p₀ y hp₀I.1 hp₀I.2.le
    have hrat := Vbig_ratio_le (n := n) hp₀I.1 hp₀I.2.le
    have hVle : Vbig n p₀ ≤ (1001 / 1000 : ℝ) * (Real.log (y : ℝ) / Real.log (p₀ : ℝ)) ^ 2 * Vbig n y := by
      have := (div_le_iff₀ hVpos).mp hrat
      linarith
    have hratio_le : Real.log (y : ℝ) / Real.log (p₀ : ℝ) ≤ (t + 1) / s := by
      have hspos : 0 < s := div_pos hlogD hlogy
      have heq : Real.log (y : ℝ) / Real.log (p₀ : ℝ) = (Real.log D / Real.log (p₀ : ℝ)) / s := by
        dsimp only [s]
        field_simp [hlogp₀.ne', hlogy.ne', hlogD.ne']
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith) hspos.le
    have hsq_le : (Real.log (y : ℝ) / Real.log (p₀ : ℝ)) ^ 2 ≤ (t + 1) ^ 2 / s ^ 2 := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (div_nonneg hlogy.le hlogp₀.le) hratio_le 2
    have hbound : Vbig n p₀ - Vbig n y ≤ ((1001 / 1000 : ℝ) * (t + 1) ^ 2 / s ^ 2 - 1) * Vbig n y := by
      have h1 : (1001 / 1000 : ℝ) * (Real.log (y : ℝ) / Real.log (p₀ : ℝ)) ^ 2 ≤
          (1001 / 1000 : ℝ) * (t + 1) ^ 2 / s ^ 2 := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hsq_le (by norm_num)
      nlinarith
    calc
      ∑ p ∈ S, nuVal n p * Vbig n p ≤ Vbig n p₀ - Vbig n y := hsum_le
      _ ≤ ((1001 / 1000 : ℝ) * (t + 1) ^ 2 / s ^ 2 - 1) * Vbig n y := hbound
      _ ≤ max 0 ((1001 / 1000 : ℝ) * (t + 1) ^ 2 / s ^ 2 - 1) * Vbig n y :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hVpos.le

noncomputable def expTail (u : ℝ) : ℝ := Real.exp (-max u 9)

noncomputable def phiTail (s u : ℝ) : ℝ :=
  if u ≤ 9 then Real.exp (-9) * (122 - s ^ 2)
  else Real.exp (-u) * ((u + 1) ^ 2 - s ^ 2 + 2 * (u + 2))

private lemma phiTail_ge_base {s u : ℝ} (hs : 0 < s) (hsu : s - 1 ≤ u) :
    expTail u * ((u + 1) ^ 2 - s ^ 2) ≤ phiTail s u := by
  unfold expTail phiTail
  split_ifs with h9
  · rw [max_eq_right h9]
    have hsq : (u + 1) ^ 2 ≤ 100 := by nlinarith
    have hexp : 0 < Real.exp (-9) := Real.exp_pos _
    nlinarith
  · push Not at h9
    rw [max_eq_left h9.le]
    have hexp : 0 < Real.exp (-u) := Real.exp_pos _
    nlinarith

private lemma expTail_mvt_step {s b a : ℝ} (hs : 0 < s) (hsb : s - 1 ≤ b) (hba : b ≤ a) :
    (expTail b - expTail a) * ((b + 1) ^ 2 - s ^ 2) ≤ phiTail s b - phiTail s a := by
  have hcore : ∀ {x y : ℝ}, 9 ≤ x → x ≤ y →
      (Real.exp (-x) - Real.exp (-y)) * ((x + 1) ^ 2 - s ^ 2) ≤
        Real.exp (-x) * ((x + 1) ^ 2 - s ^ 2 + 2 * (x + 2)) -
        Real.exp (-y) * ((y + 1) ^ 2 - s ^ 2 + 2 * (y + 2)) := by
    intro x y hx hxy
    let ψ : ℝ → ℝ := fun u =>
      Real.exp (-u) * ((u + 1) ^ 2 - s ^ 2 + 2 * (u + 2)) - ((x + 1) ^ 2 - s ^ 2) * Real.exp (-u)
    have hderiv : ∀ u ∈ Set.Icc x y,
        HasDerivAt ψ (-(Real.exp (-u) * ((u + 1) ^ 2 - (x + 1) ^ 2))) u := by
      intro u _
      have h1 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-u)) u := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
      have h2 : HasDerivAt (fun u : ℝ => (u + 1) ^ 2 - s ^ 2 + 2 * (u + 2)) (2 * (u + 1) + 2) u := by
        have hp : HasDerivAt (fun u : ℝ => (u + 1) ^ 2) (2 * (u + 1) ^ (2 - 1) * 1) u :=
          (hasDerivAt_id u |>.add_const 1).pow 2
        have hlin : HasDerivAt (fun u : ℝ => 2 * (u + 2)) (2 * 1) u := by
          simpa using (hasDerivAt_id u |>.add_const 2).const_mul 2
        convert (hp.sub_const (s ^ 2)).add hlin using 1
        ring
      have hprod := h1.mul h2
      have hconst := h1.const_mul ((x + 1) ^ 2 - s ^ 2)
      convert hprod.sub hconst using 1
      ring
    have hanti : AntitoneOn ψ (Set.Icc x y) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc x y)
      · exact fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
      · exact fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
      · intro u hu
        have huI := interior_subset hu
        rw [(hderiv u huI).deriv]
        have hxu : x ≤ u := huI.1
        have hsq : (x + 1) ^ 2 ≤ (u + 1) ^ 2 := by nlinarith
        have hexp : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
        nlinarith
    have hle := hanti (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy) hxy
    dsimp only [ψ] at hle
    linarith
  by_cases ha9 : a ≤ 9
  · have hb9 : b ≤ 9 := hba.trans ha9
    simp [expTail, phiTail, ha9, hb9, max_eq_right ha9, max_eq_right hb9]
  · push Not at ha9
    by_cases hb9 : 9 ≤ b
    · have ha_not : ¬ (a ≤ 9) := not_le.mpr ha9
      by_cases hbeq : b = 9
      · subst hbeq
        simp only [expTail, phiTail, le_refl, ↓reduceIte, ha_not, max_eq_right le_rfl, max_eq_left ha9.le]
        have h := hcore le_rfl ha9.le
        have h9eq : (9 + 1 : ℝ) ^ 2 - s ^ 2 + 2 * (9 + 2) = 122 - s ^ 2 := by ring
        rw [h9eq] at h
        exact h
      · have hb_not : ¬ (b ≤ 9) := not_le.mpr (lt_of_le_of_ne hb9 (Ne.symm hbeq))
        simp only [expTail, phiTail, hb_not, ha_not, ↓reduceIte, max_eq_left hb9, max_eq_left ha9.le]
        exact hcore hb9 hba
    · push Not at hb9
      have ha_not : ¬ (a ≤ 9) := not_le.mpr ha9
      simp only [expTail, phiTail, hb9.le, ↓reduceIte, ha_not, max_eq_right hb9.le, max_eq_left ha9.le]
      have hdiff_nn : 0 ≤ Real.exp (-9) - Real.exp (-a) := by
        have := Real.exp_le_exp.mpr (show -a ≤ -9 by linarith)
        linarith
      have hsq_le : (b + 1) ^ 2 - s ^ 2 ≤ (9 + 1 : ℝ) ^ 2 - s ^ 2 := by nlinarith
      have h1 : (Real.exp (-9) - Real.exp (-a)) * ((b + 1) ^ 2 - s ^ 2) ≤
          (Real.exp (-9) - Real.exp (-a)) * ((9 + 1 : ℝ) ^ 2 - s ^ 2) :=
        mul_le_mul_of_nonneg_left hsq_le hdiff_nn
      have h2 := hcore le_rfl ha9.le
      have h9eq : (9 + 1 : ℝ) ^ 2 - s ^ 2 + 2 * (9 + 2) = 122 - s ^ 2 := by ring
      rw [h9eq] at h2
      exact h1.trans h2

private lemma phiTail_antitone {s u v : ℝ} (hs : 0 < s) (hsu : s - 1 ≤ u) (huv : u ≤ v) :
    phiTail s v ≤ phiTail s u := by
  have h1 := expTail_mvt_step hs hsu huv
  have hdiff_nn : 0 ≤ expTail u - expTail v := by
    unfold expTail
    have : -max v 9 ≤ -max u 9 := neg_le_neg (max_le_max_right 9 huv)
    linarith [Real.exp_le_exp.mpr this]
  have hsq_nn : 0 ≤ (u + 1) ^ 2 - s ^ 2 := by nlinarith
  nlinarith

lemma op_expTail_le {n y : ℕ} {D : ℝ} (hy : w0Const ≤ y) (hD : 1 < D) :
    let s := Real.log D / Real.log (y : ℝ)
    ∑ p ∈ (Finset.Ico w0Const y).filter Nat.Prime,
      nuVal n p * expTail (Real.log D / Real.log (p : ℝ) - 1) * Vbig n p ≤
      ((1 / 1000 : ℝ) * expTail (s - 1) + (1001 / 1000 : ℝ) / s ^ 2 * phiTail s (s - 1)) * Vbig n y := by
  dsimp only
  set s := Real.log D / Real.log (y : ℝ)
  set P := (Finset.Ico w0Const y).filter Nat.Prime
  have hVpos : 0 < Vbig n y := Vbig_pos n y
  have h11 : 11 ≤ y := w0Const_ge.trans hy
  have hlogy : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hspos : 0 < s := div_pos hlogD hlogy
  -- Sort P in increasing order
  set L : List ℕ := P.sort (· ≤ ·) with hL_def
  have hL_nodup : L.Nodup := P.sort_nodup (· ≤ ·)
  have hL_sorted : L.Pairwise (· < ·) := by
    have hle : L.Pairwise (· ≤ ·) := P.pairwise_sort (· ≤ ·)
    exact (List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      have h1 := List.pairwise_iff_getElem.mp hle i j hi hj hij
      have h2 := List.pairwise_iff_getElem.mp hL_nodup i j hi hj hij
      omega)
  have hL_mem : ∀ p, p ∈ L ↔ p ∈ P := fun p => P.mem_sort (· ≤ ·)
  have hsum_eq : ∑ p ∈ P, nuVal n p * expTail (Real.log D / Real.log (p : ℝ) - 1) * Vbig n p =
      (L.map fun p => nuVal n p * expTail (Real.log D / Real.log (p : ℝ) - 1) * Vbig n p).sum := by
    have hgen : ∀ (l : List ℕ) (f : ℕ → ℝ), l.Nodup →
        ∑ x ∈ l.toFinset, f x = (l.map f).sum := by
      intro l f
      induction l with
      | nil => intro _; simp
      | cons a rest ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        rw [List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1),
          List.map_cons, List.sum_cons, ih hnd.2]
    have hPeq : L.toFinset = P := by ext p; simp [hL_mem]
    rw [← hPeq]
    exact hgen L _ hL_nodup
  rw [hsum_eq]
  -- Define u(p) = log D / log p - 1
  let u : ℕ → ℝ := fun p => Real.log D / Real.log (p : ℝ) - 1
  have hu_gt : ∀ p ∈ L, s - 1 < u p := by
    intro p hp
    have hpI := Finset.mem_Ico.mp (Finset.mem_filter.mp ((hL_mem p).mp hp)).1
    have hlogp : 0 < Real.log (p : ℝ) :=
      Real.log_pos (by exact_mod_cast (by have := w0Const_ge; omega : 1 < p))
    have hlt : Real.log (p : ℝ) < Real.log (y : ℝ) :=
      Real.log_lt_log (by exact_mod_cast (by have := w0Const_ge; omega : 0 < p)) (by exact_mod_cast hpI.2)
    have : Real.log D / Real.log (y : ℝ) < Real.log D / Real.log (p : ℝ) :=
      div_lt_div_of_pos_left hlogD hlogp hlt
    dsimp only [u, s]; linarith
  have hV_diff : ∀ p ∈ L, Vbig n p - Vbig n y ≤
      ((1 / 1000 : ℝ) + (1001 / 1000 : ℝ) / s ^ 2 * ((u p + 1) ^ 2 - s ^ 2)) * Vbig n y := by
    intro p hp
    have hpI := Finset.mem_Ico.mp (Finset.mem_filter.mp ((hL_mem p).mp hp)).1
    have hlogp : 0 < Real.log (p : ℝ) :=
      Real.log_pos (by exact_mod_cast (by have := w0Const_ge; omega : 1 < p))
    have hrat := Vbig_ratio_le (n := n) hpI.1 hpI.2.le
    have hVle := (div_le_iff₀ hVpos).mp hrat
    have hratio : Real.log (y : ℝ) / Real.log (p : ℝ) = (u p + 1) / s := by
      dsimp only [u, s]
      field_simp [hlogp.ne', hlogy.ne', hlogD.ne']
      ring
    rw [hratio, div_pow] at hVle
    have halg : (1001 / 1000 : ℝ) * ((u p + 1) ^ 2 / s ^ 2) - 1 =
        (1 / 1000 : ℝ) + (1001 / 1000 : ℝ) / s ^ 2 * ((u p + 1) ^ 2 - s ^ 2) := by
      field_simp [hspos.ne']
      ring
    nlinarith
  -- Step-by-step induction on strictly increasing lists of primes in P:
  -- Prove for any suffix `l` of primes in P with `l.Pairwise (· < ·)` and no primes of P skipped:
  -- Actually even simpler: for ANY `l` with `l.Pairwise (· < ·)` and `∀ p ∈ l, p ∈ P`:
  -- If `l = []`: sum = 0 ≤ RHS.
  -- If `l = p :: rest`: notice `Vbig n p - Vbig n y` telescopes if `l` contains ALL primes in `[p, y)`.
  -- More directly: for `l = p₀ :: ... :: p_{k-1}` where `l` is a suffix of `L` (so between `p_i` and `p_{i+1}` there are NO primes):
  -- For any `a < b` with `∀ q, a < q → q < b → ¬ q.Prime` and `w0Const ≤ a`, `a.Prime`:
  --   `nuVal n a * Vbig n a = Vbig n a - Vbig n b`!
  have hstep_gap : ∀ {a b : ℕ}, w0Const ≤ a → a < b → a.Prime →
      (∀ q : ℕ, a < q → q < b → ¬ q.Prime) →
      nuVal n a * Vbig n a = Vbig n a - Vbig n b := by
    intro a b ha hab haP hno
    rw [← sum_nuVal_Vbig_eq n a b ha hab.le]
    have hfilt : (Finset.Ico a b).filter Nat.Prime = {a} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, hqP⟩
        by_contra hne
        exact hno q (lt_of_le_of_ne h1 (Ne.symm hne)) h2 hqP
      · rintro rfl
        exact ⟨⟨le_rfl, hab⟩, haP⟩
    rw [hfilt, Finset.sum_singleton]
  -- Prove by induction on any list `l` (representing a suffix of L, i.e., `∀ q ∈ P, l.head ≤ q → q ∈ l`):
  have hmain : ∀ (l : List ℕ), l.Pairwise (· < ·) → (∀ p ∈ l, p ∈ P) →
      (∀ hne : l ≠ [], ∀ q ∈ P, l.head hne ≤ q → q ∈ l) →
      (l.map fun p => nuVal n p * expTail (u p) * Vbig n p).sum ≤
        ((1 / 1000 : ℝ) * expTail (s - 1) + (1001 / 1000 : ℝ) / s ^ 2 * phiTail s (s - 1)) * Vbig n y := by
    intro l
    -- Strengthen the IH to track the head `p`:
    -- If `l = p :: rest`: sum ≤ expTail (u p) * (Vbig n p - Vbig n y) +
    --   ((1/100) * (expTail (s-1) - expTail (u p)) + (101/100)/s^2 * (phiTail s (s-1) - phiTail s (u p))) * Vbig n y
    suffices hstrong : ∀ (l : List ℕ), l.Pairwise (· < ·) → (∀ p ∈ l, p ∈ P) →
        (∀ hne : l ≠ [], ∀ q ∈ P, l.head hne ≤ q → q ∈ l) →
        match l with
        | [] => True
        | p :: _ =>
          (l.map fun q => nuVal n q * expTail (u q) * Vbig n q).sum ≤
            expTail (u p) * (Vbig n p - Vbig n y) +
              ((1 / 1000 : ℝ) * (expTail (s - 1) - expTail (u p)) +
                (1001 / 1000 : ℝ) / s ^ 2 * (phiTail s (s - 1) - phiTail s (u p))) * Vbig n y by
      intro hpw hsub hsuf
      cases l with
      | nil =>
        simp only [List.map_nil, List.sum_nil]
        apply mul_nonneg _ hVpos.le
        have h1 : 0 ≤ expTail (s - 1) := (Real.exp_pos _).le
        have h2 : 0 ≤ phiTail s (s - 1) := by
          have := phiTail_ge_base hspos (u := s - 1) le_rfl
          have h0 : ((s - 1) + 1) ^ 2 - s ^ 2 = 0 := by ring
          rw [h0, mul_zero] at this
          exact this
        positivity
      | cons p rest =>
        have hres := hstrong (p :: rest) hpw hsub hsuf
        dsimp only at hres
        have hpL : p ∈ L := (hL_mem p).mpr (hsub p List.mem_cons_self)
        have hup : s - 1 ≤ u p := (hu_gt p hpL).le
        have hVp := hV_diff p hpL
        have hexp_nn : 0 ≤ expTail (u p) := (Real.exp_pos _).le
        have hphi_ge : expTail (u p) * ((u p + 1) ^ 2 - s ^ 2) ≤ phiTail s (u p) := by
          -- Note: need s > 0 inside phiTail_ge_base! Let's check:
          -- Wait: if u p ≤ 9, (u p + 1)^2 <= 100 since u p >= s - 1 > -1!
          have hu_gt_neg1 : -1 < u p := by linarith
          unfold expTail phiTail
          split_ifs with h9
          · rw [max_eq_right h9]
            have hsq : (u p + 1) ^ 2 ≤ 100 := by nlinarith
            have hexp : 0 < Real.exp (-9) := Real.exp_pos _
            nlinarith
          · push_neg at h9
            rw [max_eq_left h9.le]
            have hexp : 0 < Real.exp (-u p) := Real.exp_pos _
            nlinarith
        have h1 : expTail (u p) * (Vbig n p - Vbig n y) ≤
            ((1 / 1000 : ℝ) * expTail (u p) +
              (1001 / 1000 : ℝ) / s ^ 2 * phiTail s (u p)) * Vbig n y := by
          calc
            expTail (u p) * (Vbig n p - Vbig n y)
              ≤ expTail (u p) * (((1 / 1000 : ℝ) + (1001 / 1000 : ℝ) / s ^ 2 * ((u p + 1) ^ 2 - s ^ 2)) * Vbig n y) :=
                mul_le_mul_of_nonneg_left hVp hexp_nn
            _ = ((1 / 1000 : ℝ) * expTail (u p) +
                (1001 / 1000 : ℝ) / s ^ 2 * (expTail (u p) * ((u p + 1) ^ 2 - s ^ 2))) * Vbig n y := by ring
            _ ≤ ((1 / 1000 : ℝ) * expTail (u p) +
                (1001 / 1000 : ℝ) / s ^ 2 * phiTail s (u p)) * Vbig n y := by
                gcongr
        linarith
    intro l
    induction l with
    | nil => intro _ _ _; trivial
    | cons p rest ih_l =>
      intro hpw hsub hsuf
      have hpP : p ∈ P := hsub p List.mem_cons_self
      have hpI := Finset.mem_Ico.mp (Finset.mem_filter.mp hpP).1
      have hpPr : p.Prime := (Finset.mem_filter.mp hpP).2
      have hpL : p ∈ L := (hL_mem p).mpr hpP
      have hup : s - 1 ≤ u p := (hu_gt p hpL).le
      cases rest with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have hno : ∀ q : ℕ, p < q → q < y → ¬ q.Prime := by
          intro q h1 h2 hqP
          have hqmem : q ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpI.1.trans h1.le, h2⟩, hqP⟩
          have hqin := hsuf (List.cons_ne_nil _ _) q hqmem h1.le
          simp only [List.mem_singleton] at hqin
          omega
        have hgap := hstep_gap hpI.1 hpI.2 hpPr hno
        have hterm : nuVal n p * expTail (u p) * Vbig n p = expTail (u p) * (Vbig n p - Vbig n y) := by
          rw [show nuVal n p * expTail (u p) * Vbig n p = expTail (u p) * (nuVal n p * Vbig n p) by ring, hgap]
        rw [hterm]
        have h1 : 0 ≤ expTail (s - 1) - expTail (u p) := by
          unfold expTail
          linarith [Real.exp_le_exp.mpr (neg_le_neg (max_le_max_right 9 hup))]
        have h2 : 0 ≤ phiTail s (s - 1) - phiTail s (u p) := by
          linarith [phiTail_antitone hspos le_rfl hup]
        have hnn : 0 ≤ ((1 / 1000 : ℝ) * (expTail (s - 1) - expTail (u p)) +
            (1001 / 1000 : ℝ) / s ^ 2 * (phiTail s (s - 1) - phiTail s (u p))) * Vbig n y := by
          positivity
        linarith
      | cons p' tail =>
        have hpw_rest : (p' :: tail).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
        have hsub_rest : ∀ q ∈ p' :: tail, q ∈ P := fun q hq => hsub q (List.mem_cons_of_mem p hq)
        have hlt_pp' : p < p' := (List.pairwise_cons.mp hpw).1 p' List.mem_cons_self
        have hsuf_rest : ∀ hne : p' :: tail ≠ [], ∀ q ∈ P, (p' :: tail).head hne ≤ q → q ∈ p' :: tail := by
          intro hne q hq hle
          simp only [List.head_cons] at hle
          have hqin := hsuf (List.cons_ne_nil _ _) q hq (hlt_pp'.le.trans hle)
          rcases List.mem_cons.mp hqin with rfl | hrest
          · omega
          · exact hrest
        have hih := ih_l hpw_rest hsub_rest hsuf_rest
        dsimp only at hih
        have hno : ∀ q : ℕ, p < q → q < p' → ¬ q.Prime := by
          intro q h1 h2 hqP
          have hp'I := Finset.mem_Ico.mp (Finset.mem_filter.mp (hsub_rest p' List.mem_cons_self)).1
          have hqmem : q ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpI.1.trans h1.le, h2.trans hp'I.2⟩, hqP⟩
          have hqin := hsuf (List.cons_ne_nil _ _) q hqmem h1.le
          rcases List.mem_cons.mp hqin with rfl | hrest
          · omega
          · rcases List.mem_cons.mp hrest with rfl | htail
            · omega
            · have := (List.pairwise_cons.mp hpw_rest).1 q htail
              omega
        have hgap := hstep_gap hpI.1 hlt_pp' hpPr hno
        have hterm : nuVal n p * expTail (u p) * Vbig n p = expTail (u p) * (Vbig n p - Vbig n p') := by
          rw [show nuVal n p * expTail (u p) * Vbig n p = expTail (u p) * (nuVal n p * Vbig n p) by ring, hgap]
        simp only [List.map_cons, List.sum_cons] at hih ⊢
        rw [hterm]
        have hp'L : p' ∈ L := (hL_mem p').mpr (hsub_rest p' List.mem_cons_self)
        have hup' : s - 1 ≤ u p' := (hu_gt p' hp'L).le
        have hu_lt : u p' ≤ u p := by
          have hlogp : 0 < Real.log (p : ℝ) :=
            Real.log_pos (by exact_mod_cast (by have := w0Const_ge; omega : 1 < p))
          have hlogp' : Real.log (p : ℝ) ≤ Real.log (p' : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by have := w0Const_ge; omega : 0 < p)) (by exact_mod_cast hlt_pp'.le)
          have := div_le_div_of_nonneg_left hlogD.le hlogp hlogp'
          dsimp only [u]; linarith
        have hdiff_nn : 0 ≤ expTail (u p') - expTail (u p) := by
          unfold expTail
          linarith [Real.exp_le_exp.mpr (neg_le_neg (max_le_max_right 9 hu_lt))]
        have hVp' := hV_diff p' hp'L
        have hmvt := expTail_mvt_step hspos hup' hu_lt
        have hstep_comb : (expTail (u p') - expTail (u p)) * (Vbig n p' - Vbig n y) ≤
            ((1 / 1000 : ℝ) * (expTail (u p') - expTail (u p)) +
              (1001 / 1000 : ℝ) / s ^ 2 * (phiTail s (u p') - phiTail s (u p))) * Vbig n y := by
          calc
            (expTail (u p') - expTail (u p)) * (Vbig n p' - Vbig n y)
              ≤ (expTail (u p') - expTail (u p)) *
                  (((1 / 1000 : ℝ) + (1001 / 1000 : ℝ) / s ^ 2 * ((u p' + 1) ^ 2 - s ^ 2)) * Vbig n y) :=
                mul_le_mul_of_nonneg_left hVp' hdiff_nn
            _ = ((1 / 1000 : ℝ) * (expTail (u p') - expTail (u p)) +
                (1001 / 1000 : ℝ) / s ^ 2 * ((expTail (u p') - expTail (u p)) * ((u p' + 1) ^ 2 - s ^ 2))) * Vbig n y := by ring
            _ ≤ ((1 / 1000 : ℝ) * (expTail (u p') - expTail (u p)) +
                (1001 / 1000 : ℝ) / s ^ 2 * (phiTail s (u p') - phiTail s (u p))) * Vbig n y := by
                gcongr
        have halg : expTail (u p) * (Vbig n p - Vbig n p') + expTail (u p') * (Vbig n p' - Vbig n y) =
            expTail (u p) * (Vbig n p - Vbig n y) + (expTail (u p') - expTail (u p)) * (Vbig n p' - Vbig n y) := by
          ring
        linarith
  exact hmain L hL_sorted (fun p hp => (hL_mem p).mp hp) (fun _ q hq _ => (hL_mem q).mpr hq)

/-! ## Section 4: Small primes inclusion-exclusion and main theorem assembly -/

noncomputable def smallPrimes : Finset ℕ := (Finset.Ico 5 w0Const).filter Nat.Prime

noncomputable def P0Const : ℕ := ∏ p ∈ smallPrimes, p

lemma P0Const_pos : 0 < P0Const := by
  unfold P0Const
  apply Finset.prod_pos
  intro p hp
  exact (Finset.mem_filter.mp hp).2.pos

lemma prod_subset_smallPrimes_props {s : Finset ℕ} (hs : s ⊆ smallPrimes) :
    1 ≤ (∏ p ∈ s, p) ∧ Squarefree (∏ p ∈ s, p) ∧ (∏ p ∈ s, p).primeFactors = s ∧
      (∏ p ∈ s, p) ≤ P0Const := by
  have hpr : ∀ p ∈ s, p.Prime := fun p hp => (Finset.mem_filter.mp (hs hp)).2
  have hpos : 0 < ∏ p ∈ s, p := Finset.prod_pos (fun p hp => (hpr p hp).pos)
  have hpf : (∏ p ∈ s, p).primeFactors = s := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      have haP : a.Prime := hpr a (Finset.mem_insert_self a t)
      have ht_sub : t ⊆ smallPrimes := (Finset.subset_insert a t).trans hs
      have ht_pr : ∀ p ∈ t, p.Prime := fun p hp => (Finset.mem_filter.mp (ht_sub hp)).2
      have hcop : Nat.Coprime a (∏ p ∈ t, p) := by
        apply Nat.Coprime.prod_right
        intro p hp
        have hne : a ≠ p := fun heq => ha (heq ▸ hp)
        exact (Nat.coprime_primes haP (ht_pr p hp)).mpr hne
      rw [Finset.prod_insert ha, Nat.Coprime.primeFactors_mul hcop, haP.primeFactors,
        ih ht_sub ht_pr (Finset.prod_pos fun p hp => (ht_pr p hp).pos)]
      simp
  have hsq : Squarefree (∏ p ∈ s, p) := by
    clear hpf
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      have haP : a.Prime := hpr a (Finset.mem_insert_self a t)
      have ht_sub : t ⊆ smallPrimes := (Finset.subset_insert a t).trans hs
      have ht_pr : ∀ p ∈ t, p.Prime := fun p hp => (Finset.mem_filter.mp (ht_sub hp)).2
      have hcop : Nat.Coprime a (∏ p ∈ t, p) := by
        apply Nat.Coprime.prod_right
        intro p hp
        have hne : a ≠ p := fun heq => ha (heq ▸ hp)
        exact (Nat.coprime_primes haP (ht_pr p hp)).mpr hne
      rw [Finset.prod_insert ha, Nat.squarefree_mul hcop]
      exact ⟨haP.squarefree, ih ht_sub ht_pr (Finset.prod_pos fun p hp => (ht_pr p hp).pos)⟩
  have hle : (∏ p ∈ s, p) ≤ P0Const := by
    unfold P0Const
    have hdvd : (∏ p ∈ s, p) ∣ (∏ p ∈ smallPrimes, p) := Finset.prod_dvd_prod_of_subset _ _ _ hs
    exact Nat.le_of_dvd P0Const_pos hdvd
  exact ⟨hpos, hsq, hpf, hle⟩

lemma coprime_mul_dvd_iff {a b m : ℕ} (h : Nat.Coprime a b) :
    a * b ∣ m ↔ a ∣ m ∧ b ∣ m :=
  ⟨fun hab => ⟨dvd_trans (dvd_mul_right a b) hab, dvd_trans (dvd_mul_left b a) hab⟩,
   fun ⟨ha, hb⟩ => h.mul_dvd_of_dvd_of_dvd ha hb⟩

private lemma prod_dvd_iff_forall_dvd {s : Finset ℕ} (hs : s ⊆ smallPrimes) (m : ℕ) :
    (∏ p ∈ s, p) ∣ m ↔ ∀ p ∈ s, p ∣ m := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have haP : a.Prime := (Finset.mem_filter.mp (hs (Finset.mem_insert_self a t))).2
    have ht_sub : t ⊆ smallPrimes := (Finset.subset_insert a t).trans hs
    have hcop : Nat.Coprime a (∏ p ∈ t, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      have hpP : p.Prime := (Finset.mem_filter.mp (ht_sub hp)).2
      exact (Nat.coprime_primes haP hpP).mpr (fun heq => ha (heq ▸ hp))
    rw [Finset.prod_insert ha, coprime_mul_dvd_iff hcop, ih ht_sub]
    simp

lemma small_inclusion_exclusion (m : ℕ) :
    ∑ s ∈ smallPrimes.powerset,
      (if (∏ p ∈ s, p) ∣ m then (-1 : ℝ) ^ s.card else 0) =
      if ∀ p ∈ smallPrimes, ¬ (p ∣ m) then (1 : ℝ) else 0 := by
  have hprod : ∏ p ∈ smallPrimes, (-(if p ∣ m then (1 : ℝ) else 0) + 1) =
      if ∀ p ∈ smallPrimes, ¬ (p ∣ m) then (1 : ℝ) else 0 := by
    split_ifs with hall
    · apply Finset.prod_eq_one
      intro p hp
      simp [hall p hp]
    · push Not at hall
      obtain ⟨p, hp, hpm⟩ := hall
      apply Finset.prod_eq_zero hp
      simp [hpm]
  rw [← hprod, Finset.prod_add]
  apply Finset.sum_congr rfl
  intro s hs
  have hsub : s ⊆ smallPrimes := Finset.mem_powerset.mp hs
  simp only [Finset.prod_const_one, mul_one, Finset.prod_neg]
  by_cases hall : ∀ p ∈ s, p ∣ m
  · have hdvd : (∏ p ∈ s, p) ∣ m := (prod_dvd_iff_forall_dvd hsub m).mpr hall
    have h1 : (∏ p ∈ s, if p ∣ m then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one (fun p hp => by simp [hall p hp])
    simp [hdvd, h1]
  · have hndvd : ¬ ((∏ p ∈ s, p) ∣ m) := fun h => hall ((prod_dvd_iff_forall_dvd hsub m).mp h)
    push Not at hall
    obtain ⟨p, hp, hpm⟩ := hall
    have h0 : (∏ p ∈ s, if p ∣ m then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero hp (by simp [hpm])
    simp [hndvd, h0]

noncomputable def Vsmall (n : ℕ) : ℝ :=
  ∏ p ∈ smallPrimes, (1 - nuVal n p)

lemma Vsmall_eq_sum (n : ℕ) :
    Vsmall n = ∑ s ∈ smallPrimes.powerset, (-1 : ℝ) ^ s.card * gVal n (∏ p ∈ s, p) := by
  unfold Vsmall
  have hsub : ∏ p ∈ smallPrimes, (1 - nuVal n p) =
      ∏ p ∈ smallPrimes, (-nuVal n p + 1) := by
    apply Finset.prod_congr rfl; intro p _; ring
  rw [hsub, Finset.prod_add]
  apply Finset.sum_congr rfl
  intro s hs
  have hpf := (prod_subset_smallPrimes_props (Finset.mem_powerset.mp hs)).2.2.1
  simp only [Finset.prod_const_one, mul_one, Finset.prod_neg, gVal, hpf]

lemma Vsmall_ge_const (n : ℕ) :
    (1 / 3 : ℝ) ^ smallPrimes.card ≤ Vsmall n := by
  unfold Vsmall
  suffices h : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 5 ≤ p) →
      (1 / 3 : ℝ) ^ s.card ≤ ∏ p ∈ s, (1 - nuVal n p) by
    exact h smallPrimes (fun p hp => ⟨(Finset.mem_filter.mp hp).2,
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1⟩)
  intro s hs
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
    have haP := hs a (Finset.mem_insert_self a t)
    have ht : ∀ p ∈ t, p.Prime ∧ 5 ≤ p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    exact mul_le_mul (one_sub_nuVal_ge_third haP.1 haP.2) (ih ht) (by positivity)
      (le_trans (by norm_num) (one_sub_nuVal_ge_third haP.1 haP.2))



end DoubleChen.PrimeSieve.Fine

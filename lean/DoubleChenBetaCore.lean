/- Derived from wenan4, https://gist.github.com/wenan4/f180ef8cece99b59eddb858e07cefe4d
   Apache-2.0. Local change: expose the quantitative auxiliary estimates. -/
import DoubleChenPrimeRoots
import Mathlib

/- Adapted under Apache-2.0 from Goldbach-Proofs, Conjectures/Cuts/Task53315ea94d81272b7a2b7e5e.lean.
   The dimension-two sieve weights and finite numerical certificates below are from that module.
   The density is now the proportion of reduced classes dividing (p+2)(N-p).
   The application uses a log-weighted base sequence and its own level of distribution. -/
open scoped BigOperators
namespace DoubleChen.PrimeSieve
private lemma one_sub_nuVal_ge_third {n r : ℕ} (hr : r.Prime) (h5 : 5 ≤ r) :
    (1 / 3 : ℝ) ≤ 1 - nuVal n r := by
  have hle := nuVal_le_two_div (n := n) hr h5
  have hr5 : (5 : ℝ) ≤ (r : ℝ) := by exact_mod_cast h5
  have h23 : 2 / ((r : ℝ) - 2) ≤ 2 / 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  linarith

private lemma sum_log_Icc_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlogstep : (k : ℝ) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) ≤ 1 := by
      rw [← Real.log_div hk1pos.ne' hkpos.ne']
      have h1 : Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ ((k : ℝ) + 1) / (k : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hk1pos hkpos)
      have h2 : (k : ℝ) * (((k : ℝ) + 1) / (k : ℝ) - 1) = 1 := by
        field_simp [hkpos.ne']
        ring
      calc
        (k : ℝ) * Real.log (((k : ℝ) + 1) / (k : ℝ))
          ≤ (k : ℝ) * (((k : ℝ) + 1) / (k : ℝ) - 1) := mul_le_mul_of_nonneg_left h1 hkpos.le
        _ = 1 := h2
    push_cast
    linarith

private lemma sum_log_Icc_le (n : ℕ) (_hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  calc
    ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ)
      ≤ ∑ _k ∈ Finset.Icc 1 n, Real.log (n : ℝ) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
        exact Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast hkn)
    _ = (n : ℝ) * Real.log (n : ℝ) := by
        simp [Nat.card_Icc]

private lemma sum_log_eq_sum_vonMangoldt_floor (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) =
      ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d * ((n / d : ℕ) : ℝ) := by
  have h1 : ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ Finset.Icc 1 n,
        if d ∣ k then ArithmeticFunction.vonMangoldt d else 0 := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    rw [← ArithmeticFunction.vonMangoldt_sum (n := k)]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hdvd, hkne⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hdle : d ≤ k := Nat.le_of_dvd (by omega) hdvd
      exact ⟨⟨by omega, by omega⟩, hdvd⟩
    · rintro ⟨⟨_, _⟩, hdvd⟩
      exact ⟨hdvd, by omega⟩
  rw [h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  norm_cast
  have hbij : ((Finset.Icc 1 n).filter (fun k => d ∣ k)).card = (Finset.Icc 1 (n / d)).card := by
    apply Finset.card_bij (fun k _ => k / d)
    · intro k hk
      obtain ⟨hkI, hdvd⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hkI
      rw [Finset.mem_Icc]
      refine ⟨?_, Nat.div_le_div_right hkn⟩
      obtain ⟨q, rfl⟩ := hdvd
      have hq : 1 ≤ q := by
        by_contra hq0
        have : q = 0 := by omega
        subst this
        omega
      simpa [Nat.mul_div_cancel_left q (by omega : 0 < d)] using hq
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1' := (Finset.mem_filter.mp hk₁).2
      have h2' := (Finset.mem_filter.mp hk₂).2
      rw [← Nat.mul_div_cancel' h1', ← Nat.mul_div_cancel' h2', heq]
    · intro q hq
      obtain ⟨hq1, hqle⟩ := Finset.mem_Icc.mp hq
      refine ⟨d * q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right d q⟩,
        Nat.mul_div_cancel_left q (by omega : 0 < d)⟩
      · exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
      · exact (Nat.mul_le_mul_left d hqle).trans (Nat.mul_div_le n d)
  rw [hbij, Nat.card_Icc]
  simp

private lemma sum_log_div_sq_sub_le (n : ℕ) :
    ∑ m ∈ Finset.Icc 2 n, Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 4 := by
  have hterm : ∀ m ∈ Finset.Icc 2 n,
      Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
        4 * (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ)) := by
    intro m hm
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm1pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmpos
    have hsm1 : 0 < Real.sqrt ((m : ℝ) - 1) := Real.sqrt_pos.mpr hm1pos
    have hlog : Real.log (m : ℝ) ≤ 2 * (Real.sqrt (m : ℝ) - 1) := by
      have hsq : Real.log (m : ℝ) = 2 * Real.log (Real.sqrt (m : ℝ)) := by
        rw [Real.log_sqrt hmpos.le]; ring
      rw [hsq]
      linarith [Real.log_le_sub_one_of_pos hsm]
    have hdiff : 1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ) =
        1 / (Real.sqrt ((m : ℝ) - 1) * Real.sqrt (m : ℝ) *
          (Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1))) := by
      have hne1 : Real.sqrt ((m : ℝ) - 1) ≠ 0 := hsm1.ne'
      have hne2 : Real.sqrt (m : ℝ) ≠ 0 := hsm.ne'
      have hne3 : Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1) ≠ 0 := by positivity
      field_simp [hne1, hne2, hne3]
      have hsq1 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hmpos.le
      have hsq2 : Real.sqrt ((m : ℝ) - 1) ^ 2 = (m : ℝ) - 1 := Real.sq_sqrt hm1pos.le
      nlinarith
    have hsm1_le : Real.sqrt ((m : ℝ) - 1) ≤ Real.sqrt (m : ℝ) :=
      Real.sqrt_le_sqrt (by linarith)
    have hden : Real.sqrt ((m : ℝ) - 1) * Real.sqrt (m : ℝ) *
        (Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1)) ≤ 2 * (m : ℝ) * Real.sqrt ((m : ℝ) - 1) := by
      have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hmpos.le
      have hmul : Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) - 1) ≤ (m : ℝ) := by
        calc
          Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) - 1)
            ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) := mul_le_mul_of_nonneg_left hsm1_le hsm.le
          _ = (m : ℝ) := hsq
      have hexp : Real.sqrt ((m : ℝ) - 1) * Real.sqrt (m : ℝ) *
          (Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1)) =
          Real.sqrt ((m : ℝ) - 1) * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) +
            Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) - 1)) := by ring
      rw [hexp, hsq]
      nlinarith
    have hstep1 : Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
        2 / ((m : ℝ) * Real.sqrt ((m : ℝ) - 1)) := by
      have hfac : (m : ℝ) - 1 = (Real.sqrt (m : ℝ) - 1) * (Real.sqrt (m : ℝ) + 1) := by
        have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hmpos.le
        nlinarith
      have hsqrt_le : Real.sqrt ((m : ℝ) - 1) ≤ Real.sqrt (m : ℝ) + 1 := by linarith
      have hstep0 : Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
          2 * (Real.sqrt (m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) - 1)) :=
        div_le_div_of_nonneg_right hlog (by positivity)
      have hsubpos : 0 < Real.sqrt (m : ℝ) - 1 := by
        have : (1 : ℝ) < Real.sqrt (m : ℝ) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
        linarith
      have heq : 2 * (Real.sqrt (m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) - 1)) =
          2 / ((m : ℝ) * (Real.sqrt (m : ℝ) + 1)) := by
        rw [hfac]
        field_simp [hsubpos.ne', hmpos.ne']
      refine (hstep0.trans_eq heq).trans ?_
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    refine hstep1.trans ?_
    rw [hdiff]
    have hpos_lhs : 0 < Real.sqrt ((m : ℝ) - 1) * Real.sqrt (m : ℝ) *
        (Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1)) := by positivity
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hpos_lhs]
    nlinarith
  calc
    ∑ m ∈ Finset.Icc 2 n, Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1))
      ≤ ∑ m ∈ Finset.Icc 2 n, 4 * (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 4 * ∑ m ∈ Finset.Icc 2 n, (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ 4 * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        by_cases hn2 : n < 2
        · have : Finset.Icc 2 n = ∅ := Finset.Icc_eq_empty (by omega)
          rw [this, Finset.sum_empty]; norm_num
        · have htele : ∀ k : ℕ, 2 ≤ k →
              ∑ m ∈ Finset.Icc 2 k, (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ)) =
                1 - 1 / Real.sqrt (k : ℝ) := by
            intro k hk
            induction k, hk using Nat.le_induction with
            | base => norm_num
            | succ k hk ih =>
              rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1), ih]
              push_cast
              rw [add_sub_cancel_right]
              ring
          rw [htele n (by omega)]
          have : 0 ≤ 1 / Real.sqrt (n : ℝ) := by positivity
          linarith
    _ = 4 := by norm_num

noncomputable def mertensM1 (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)

lemma mertensM1_le (n : ℕ) (hn : 1 ≤ n) :
    mertensM1 n ≤ Real.log (n : ℝ) + 2 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1 : (n : ℝ) * mertensM1 n - Chebyshev.theta (n : ℝ) ≤
      ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d * ((n / d : ℕ) : ℝ) := by
    have hsub : (Finset.Icc 1 n).filter Nat.Prime ⊆ Finset.Icc 1 n := Finset.filter_subset _ _
    have hnonneg : ∀ d ∈ Finset.Icc 1 n,
        0 ≤ ArithmeticFunction.vonMangoldt d * ((n / d : ℕ) : ℝ) := fun d _ =>
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
    have hle1 : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        ArithmeticFunction.vonMangoldt p * ((n / p : ℕ) : ℝ) ≤
        ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d * ((n / d : ℕ) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d hd _ => hnonneg d hd)
    refine le_trans ?_ hle1
    have hth : Chebyshev.theta (n : ℝ) =
        ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) := by
      rw [Chebyshev.theta, Nat.floor_natCast]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext p
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, h2⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, h2⟩, hp⟩
    rw [hth, mertensM1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hpP : p.Prime := (Finset.mem_filter.mp hp).2
    rw [ArithmeticFunction.vonMangoldt_apply_prime hpP]
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
    have hlognn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpP.one_lt.le)
    have hfloor : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have hdiv : n < p * (n / p + 1) := Nat.lt_mul_div_succ n hpP.pos
      have hdivR : (n : ℝ) < (p : ℝ) * (((n / p : ℕ) : ℝ) + 1) := by exact_mod_cast hdiv
      have : (n : ℝ) / (p : ℝ) < ((n / p : ℕ) : ℝ) + 1 := (div_lt_iff₀ hppos).mpr (by linarith)
      linarith
    have heq : (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) =
        Real.log (p : ℝ) * ((n : ℝ) / (p : ℝ) - 1) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hfloor hlognn
  have h2 := sum_log_eq_sum_vonMangoldt_floor n
  have h3 := sum_log_Icc_le n hn
  have hth_le : Chebyshev.theta (n : ℝ) ≤ Real.log 4 * (n : ℝ) :=
    Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
  have hlog4 : Real.log 4 ≤ 2 := by
    have h2' : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    rw [Real.log_four_eq]
    linarith
  have hth2 : Chebyshev.theta (n : ℝ) ≤ 2 * (n : ℝ) :=
    hth_le.trans (mul_le_mul_of_nonneg_right hlog4 hnpos.le)
  have hmul : (n : ℝ) * mertensM1 n ≤ (n : ℝ) * (Real.log (n : ℝ) + 2) := by linarith
  exact le_of_mul_le_mul_left hmul hnpos

private lemma sum_vonMangoldt_nonprime_div_le (n : ℕ) :
    ∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d.Prime),
      ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤ 4 := by
  let S := (Finset.Icc 1 n).filter (fun d => ¬ d.Prime ∧ IsPrimePow d)
  have hfilt : ∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d.Prime),
      ArithmeticFunction.vonMangoldt d / (d : ℝ) =
      ∑ d ∈ S, ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
    symm
    apply Finset.sum_subset
    · intro d hd
      obtain ⟨hdI, hnp, _⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨hdI, hnp⟩
    · intro d hd hnot
      have hnotpp : ¬ IsPrimePow d := by
        intro hpp
        exact hnot (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2, hpp⟩)
      simp [ArithmeticFunction.vonMangoldt_apply, hnotpp]
  rw [hfilt]
  -- Group non-prime prime powers by their prime base `p = d.minFac`!
  have hmaps : ∀ d ∈ S, d.minFac ∈ Finset.Icc 2 n := by
    intro d hd
    obtain ⟨hdI, _, hpp⟩ := Finset.mem_filter.mp hd
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff d).mp hpp
    have hdle : p ^ k ≤ n := (Finset.mem_Icc.mp hdI).2
    have hmf : (p ^ k).minFac = p := by
      rw [Nat.Prime.pow_minFac hp (by omega)]
    rw [hmf, Finset.mem_Icc]
    have hple : p ≤ p ^ k := Nat.le_self_pow (by omega) p
    exact ⟨hp.two_le, hple.trans hdle⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine (Finset.sum_le_sum fun p hp => ?_).trans (sum_log_div_sq_sub_le n)
  have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
  by_cases hpr : p.Prime
  · -- Every d in the fiber is p^k with 2 ≤ k ≤ n
    have hsub : S.filter (fun d => d.minFac = p) ⊆ (Finset.Icc 2 n).image (fun k => p ^ k) := by
      intro d hd
      obtain ⟨hdS, hmf⟩ := Finset.mem_filter.mp hd
      obtain ⟨hdI, hnp, hpp⟩ := Finset.mem_filter.mp hdS
      obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff d).mp hpp
      have hqp : q = p := by
        rw [Nat.Prime.pow_minFac hq (by omega)] at hmf
        exact hmf
      subst hqp
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        subst hk1
        simp at hnp
        exact hnp hq
      have hkn : k ≤ n := by
        have hle1 : k < 2 ^ k := Nat.lt_two_pow_self
        have hle2 : 2 ^ k ≤ q ^ k := Nat.pow_le_pow_left hq.two_le k
        have hle3 : q ^ k ≤ n := (Finset.mem_Icc.mp hdI).2
        omega
      exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk2, hkn⟩, rfl⟩
    have hsum1 : ∑ d ∈ S.filter (fun d => d.minFac = p),
        ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤
        ∑ k ∈ Finset.Icc 2 n, Real.log (p : ℝ) / ((p : ℝ) ^ k) := by
      calc
        _ ≤ ∑ d ∈ (Finset.Icc 2 n).image (fun k => p ^ k),
            ArithmeticFunction.vonMangoldt d / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ =>
            div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
        _ ≤ ∑ k ∈ Finset.Icc 2 n, ArithmeticFunction.vonMangoldt (p ^ k) / ((p ^ k : ℕ) : ℝ) :=
          Finset.sum_image_le_of_nonneg (fun k _ =>
            div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
        _ = ∑ k ∈ Finset.Icc 2 n, Real.log (p : ℝ) / ((p : ℝ) ^ k) := by
          apply Finset.sum_congr rfl
          intro k hk
          have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
          rw [ArithmeticFunction.vonMangoldt_apply_pow hk0,
            ArithmeticFunction.vonMangoldt_apply_prime hpr, Nat.cast_pow]
    refine hsum1.trans ?_
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hlognn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    have hgeom : ∑ k ∈ Finset.Icc 2 n, ((1 : ℝ) / (p : ℝ)) ^ k ≤
        1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have hinv_pos : (0 : ℝ) < 1 / (p : ℝ) := by positivity
      have hinv_lt : (1 : ℝ) / (p : ℝ) < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      have htel : ∀ m : ℕ, 2 ≤ m →
          (1 - 1 / (p : ℝ)) * ∑ k ∈ Finset.Icc 2 m, ((1 : ℝ) / (p : ℝ)) ^ k =
            (1 / (p : ℝ)) ^ 2 - (1 / (p : ℝ)) ^ (m + 1) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base =>
          simp only [Finset.Icc_self, Finset.sum_singleton]
          ring
        | succ m hm ih =>
          rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1), mul_add, ih]
          ring
      by_cases hn2 : n < 2
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        have : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
        positivity
      · have hden : 0 < 1 - 1 / (p : ℝ) := by linarith
        have hmul_eq := htel n (by omega)
        have hsub : (1 / (p : ℝ)) ^ 2 - (1 / (p : ℝ)) ^ (n + 1) ≤ 1 / (p : ℝ) ^ 2 := by
          rw [one_div_pow]
          have : (0 : ℝ) ≤ (1 / (p : ℝ)) ^ (n + 1) := by positivity
          linarith
        have hle_div : ∑ k ∈ Finset.Icc 2 n, ((1 : ℝ) / (p : ℝ)) ^ k ≤
            (1 / (p : ℝ) ^ 2) / (1 - 1 / (p : ℝ)) := by
          rw [le_div_iff₀ hden, mul_comm]
          linarith
        refine hle_div.trans_eq ?_
        have hpne : (p : ℝ) ≠ 0 := by linarith
        have hp1ne : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hpne, hp1ne]
    calc
      ∑ k ∈ Finset.Icc 2 n, Real.log (p : ℝ) / ((p : ℝ) ^ k)
        = Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 2 n, ((1 : ℝ) / (p : ℝ)) ^ k := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [one_div_pow, mul_one_div]
      _ ≤ Real.log (p : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_left hgeom hlognn
      _ = Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := mul_one_div _ _
  · -- If p is not prime, the fiber is empty!
    have hempty : S.filter (fun d => d.minFac = p) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro d hd hmf
      have hpp := (Finset.mem_filter.mp hd).2.2
      obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff d).mp hpp
      rw [Nat.Prime.pow_minFac hq (by omega)] at hmf
      exact hpr (hmf ▸ hq)
    rw [hempty, Finset.sum_empty]
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hlognn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    exact div_nonneg hlognn (by nlinarith)

lemma mertensM1_ge (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n : ℝ) - 5 ≤ mertensM1 n := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1 := sum_log_Icc_ge n hn
  rw [sum_log_eq_sum_vonMangoldt_floor] at h1
  have h2 : ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d * ((n / d : ℕ) : ℝ) ≤
      (n : ℝ) * ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hd).1; omega : 0 < d)
    have hdiv : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := Nat.cast_div_le
    calc
      ArithmeticFunction.vonMangoldt d * ((n / d : ℕ) : ℝ)
        ≤ ArithmeticFunction.vonMangoldt d * ((n : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv ArithmeticFunction.vonMangoldt_nonneg
      _ = (n : ℝ) * (ArithmeticFunction.vonMangoldt d / (d : ℝ)) := by ring
  have hsplit : ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / (d : ℝ) =
      mertensM1 n + ∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d.Prime),
        ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) Nat.Prime]
    congr 1
    unfold mertensM1
    apply Finset.sum_congr rfl
    intro p hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
  have hnp := sum_vonMangoldt_nonprime_div_le n
  have hmul : (n : ℝ) * (Real.log (n : ℝ) - 5) ≤ (n : ℝ) * mertensM1 n := by
    nlinarith
  exact le_of_mul_le_mul_left hmul hnpos

lemma sum_inv_prime_Ioc_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 10 / Real.log (a : ℝ) := by
  have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hbR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have hloga : 0 < Real.log (a : ℝ) := Real.log_pos (by linarith)
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by linarith)
  by_cases heq : a = b
  · subst heq
    simp only [Finset.Ioc_self, Finset.filter_empty, Finset.sum_empty,
      div_self hloga.ne', Real.log_one, zero_add]
    positivity
  have hab_lt : a < b := lt_of_le_of_ne hab heq
  -- Write the sum as ∑_{k = a+1}^b (M1 k - M1 (k - 1)) / log k
  have hrew : ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      ∑ k ∈ Finset.Icc (a + 1) b, (mertensM1 k - mertensM1 (k - 1)) / Real.log (k : ℝ) := by
    have hstep : ∀ k ∈ Finset.Icc (a + 1) b,
        mertensM1 k - mertensM1 (k - 1) =
          if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0 := by
      intro k hk
      have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
      unfold mertensM1
      have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : k ∉ Finset.Icc 1 (k - 1) := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.filter_insert]
      split_ifs with hkp
      · rw [Finset.sum_insert (fun h => hnotmem (Finset.mem_filter.mp h).1)]
        ring
      · ring
    have hIoc : Finset.Ioc a b = Finset.Icc (a + 1) b := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    rw [hIoc, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hstep k hk]
    split_ifs with hkp
    · have hlk : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hkp.one_lt)).ne'
      field_simp [hlk]
    · simp
  rw [hrew]
  -- Discrete summation by parts on [a+1, b]
  have habp : ∀ m : ℕ, a + 1 ≤ m →
      ∑ k ∈ Finset.Icc (a + 1) m, (mertensM1 k - mertensM1 (k - 1)) / Real.log (k : ℝ) =
        mertensM1 m / Real.log (m : ℝ) - mertensM1 a / Real.log ((a + 1 : ℕ) : ℝ) +
          ∑ k ∈ Finset.Icc (a + 1) (m - 1),
            mertensM1 k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have : Finset.Icc (a + 1) (a + 1 - 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [this, Finset.sum_empty, Finset.Icc_self, Finset.sum_singleton]
      simp only [Nat.add_sub_cancel]
      ring
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega : a + 1 ≤ m + 1), ih]
      have hIcc : Finset.Icc (a + 1) (m + 1 - 1) = insert m (Finset.Icc (a + 1) (m - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm : m ∉ Finset.Icc (a + 1) (m - 1) := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnm, Nat.add_sub_cancel]
      ring
  rw [habp b (by omega)]
  -- Bound the sum term using mertensM1 k ≤ log k + 2
  have hsum_le : ∑ k ∈ Finset.Icc (a + 1) (b - 1),
      mertensM1 k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
      Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 2 / Real.log (a : ℝ) := by
    have h1 : ∑ k ∈ Finset.Icc (a + 1) (b - 1),
        mertensM1 k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
        ∑ k ∈ Finset.Icc (a + 1) (b - 1),
          (Real.log (k : ℝ) + 2) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
      have hk2 : 2 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
      have hlk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      have hlk1 : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast (by omega : k ≤ k + 1))
      have hdiff : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) := by
        have := div_le_div_of_nonneg_left zero_le_one hlk hlk1
        linarith
      exact mul_le_mul_of_nonneg_right (mertensM1_le k hk1) hdiff
    refine h1.trans ?_
    have hsplit : ∑ k ∈ Finset.Icc (a + 1) (b - 1),
        (Real.log (k : ℝ) + 2) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
        (∑ k ∈ Finset.Icc (a + 1) (b - 1),
          Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) +
        2 * (∑ k ∈ Finset.Icc (a + 1) (b - 1),
          (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) := by
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsplit]
    have hpart1 : ∑ k ∈ Finset.Icc (a + 1) (b - 1),
        Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
        Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) := by
      have hterm : ∀ k ∈ Finset.Icc (a + 1) (b - 1),
          Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
            Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) := by
        intro k hk
        have hk2 : 2 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
        have hlk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
        have hlk1 : 0 < Real.log ((k + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
        have heq : Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
            1 - (Real.log ((k + 1 : ℕ) : ℝ) / Real.log (k : ℝ))⁻¹ := by
          field_simp [hlk.ne', hlk1.ne']
        rw [heq, ← Real.log_div hlk1.ne' hlk.ne']
        exact Real.one_sub_inv_le_log_of_pos (div_pos hlk1 hlk)
      refine (Finset.sum_le_sum hterm).trans ?_
      by_cases hlen : b - 1 < a + 1
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        exact Real.log_nonneg ((one_le_div hloga).mpr (Real.log_le_log (by linarith) hbR))
      · have htele : ∀ m : ℕ, a + 1 ≤ m →
            ∑ k ∈ Finset.Icc (a + 1) m,
              (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) =
              Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log ((a + 1 : ℕ) : ℝ)) := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => simp
          | succ m hm ih =>
            rw [Finset.sum_Icc_succ_top (by omega : a + 1 ≤ m + 1), ih]
            ring
        rw [htele (b - 1) (by omega), show b - 1 + 1 = b by omega]
        rw [Real.log_div hlogb.ne' hloga.ne']
        have hmono : Real.log (Real.log (a : ℝ)) ≤ Real.log (Real.log ((a + 1 : ℕ) : ℝ)) :=
          Real.log_le_log hloga (Real.log_le_log (by linarith) (by exact_mod_cast (by omega : a ≤ a + 1)))
        linarith
    have hpart2 : ∑ k ∈ Finset.Icc (a + 1) (b - 1),
        (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤ 1 / Real.log (a : ℝ) := by
      by_cases hlen : b - 1 < a + 1
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
      · have htele : ∀ m : ℕ, a + 1 ≤ m →
            ∑ k ∈ Finset.Icc (a + 1) m,
              (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
              1 / Real.log ((a + 1 : ℕ) : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ) := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => simp
          | succ m hm ih =>
            rw [Finset.sum_Icc_succ_top (by omega : a + 1 ≤ m + 1), ih]
            ring
        rw [htele (b - 1) (by omega), show b - 1 + 1 = b by omega]
        have h1 : 1 / Real.log ((a + 1 : ℕ) : ℝ) ≤ 1 / Real.log (a : ℝ) :=
          div_le_div_of_nonneg_left zero_le_one hloga
            (Real.log_le_log (by linarith) (by exact_mod_cast (by omega : a ≤ a + 1)))
        have h2 : 0 ≤ 1 / Real.log (b : ℝ) := by positivity
        linarith
    have h2eq : 2 * (1 / Real.log (a : ℝ)) = 2 / Real.log (a : ℝ) := by ring
    linarith
  -- Bound the boundary term: M1(b)/log b - M1(a)/log(a+1) ≤ 8 / log a
  have hbd : mertensM1 b / Real.log (b : ℝ) - mertensM1 a / Real.log ((a + 1 : ℕ) : ℝ) ≤
      8 / Real.log (a : ℝ) := by
    have hMb := mertensM1_le b (by omega)
    have hMa := mertensM1_ge a (by omega)
    have hloga1 : 0 < Real.log ((a + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < a + 1))
    have h1 : mertensM1 b / Real.log (b : ℝ) ≤ 1 + 2 / Real.log (a : ℝ) := by
      calc
        mertensM1 b / Real.log (b : ℝ) ≤ (Real.log (b : ℝ) + 2) / Real.log (b : ℝ) :=
          div_le_div_of_nonneg_right hMb hlogb.le
        _ = 1 + 2 / Real.log (b : ℝ) := by field_simp [hlogb.ne']
        _ ≤ 1 + 2 / Real.log (a : ℝ) := by gcongr
    have hstepa : Real.log ((a + 1 : ℕ) : ℝ) - Real.log (a : ℝ) ≤ 1 := by
      have ha1pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
      rw [← Real.log_div ha1pos.ne' (by linarith : (a : ℝ) ≠ 0)]
      have hle := Real.log_le_sub_one_of_pos (div_pos ha1pos (by linarith : (0 : ℝ) < (a : ℝ)))
      have hfrac : ((a + 1 : ℕ) : ℝ) / (a : ℝ) - 1 ≤ 1 := by
        push_cast
        have : (1 : ℝ) / (a : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        have heq : ((a : ℝ) + 1) / (a : ℝ) - 1 = 1 / (a : ℝ) := by
          field_simp
          ring
        linarith
      linarith
    have h2 : 1 - 6 / Real.log (a : ℝ) ≤ mertensM1 a / Real.log ((a + 1 : ℕ) : ℝ) := by
      have hnum : Real.log ((a + 1 : ℕ) : ℝ) - 6 ≤ mertensM1 a := by linarith
      have ha_le_a1 : (a : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by exact_mod_cast (show a ≤ a + 1 by omega)
      have hdiv6 : 6 / Real.log ((a + 1 : ℕ) : ℝ) ≤ 6 / Real.log (a : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hloga (Real.log_le_log (by linarith) ha_le_a1)
      calc
        1 - 6 / Real.log (a : ℝ) ≤ 1 - 6 / Real.log ((a + 1 : ℕ) : ℝ) := by linarith
        _ = (Real.log ((a + 1 : ℕ) : ℝ) - 6) / Real.log ((a + 1 : ℕ) : ℝ) := by
          field_simp [hloga1.ne']
        _ ≤ mertensM1 a / Real.log ((a + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hnum hloga1.le
    have h8eq : 2 / Real.log (a : ℝ) + 6 / Real.log (a : ℝ) = 8 / Real.log (a : ℝ) := by ring
    linarith
  have h10eq : 8 / Real.log (a : ℝ) + 2 / Real.log (a : ℝ) = 10 / Real.log (a : ℝ) := by ring
  linarith

/-! ## Section 2b: Mertens product ratio on large primes -/

noncomputable def w0Const : ℕ := Nat.ceil (Real.exp 5500) + 1

lemma w0Const_ge : 11 ≤ w0Const := by
  unfold w0Const
  have h1 : (5501 : ℝ) ≤ Real.exp 5500 := by
    have := Real.add_one_le_exp (5500 : ℝ)
    linarith
  have h2 : (5501 : ℝ) ≤ (Nat.ceil (Real.exp 5500) : ℝ) := h1.trans (Nat.le_ceil _)
  have h3 : 5501 ≤ Nat.ceil (Real.exp 5500) := by exact_mod_cast h2
  omega

private lemma log_w0Const_sub_one_ge : (5500 : ℝ) ≤ Real.log ((w0Const - 1 : ℕ) : ℝ) := by
  have hsub : w0Const - 1 = Nat.ceil (Real.exp 5500) := by
    unfold w0Const
    omega
  rw [hsub]
  have hle : Real.exp 5500 ≤ (Nat.ceil (Real.exp 5500) : ℝ) := Nat.le_ceil _
  have h1 := Real.log_le_log (Real.exp_pos 5500) hle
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
    Vbig n w / Vbig n y ≤ (101 / 100 : ℝ) * (Real.log (y : ℝ) / Real.log (w : ℝ)) ^ 2 := by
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
      2 * Real.log (Real.log (y : ℝ) / Real.log (w : ℝ)) + 9 / 1000 := by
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
    have hlogwm1_ge : (5500 : ℝ) ≤ Real.log ((w - 1 : ℕ) : ℝ) := by
      refine log_w0Const_sub_one_ge.trans ?_
      apply Real.log_le_log
      · have := w0Const_ge; exact_mod_cast (by omega : 0 < w0Const - 1)
      · exact_mod_cast (by omega : w0Const - 1 ≤ w - 1)
    have hlogwm1_pos : 0 < Real.log ((w - 1 : ℕ) : ℝ) := by linarith
    have hwm1_ge : (5500 : ℝ) ≤ (w : ℝ) - 1 := by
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
    have h22 : 22 / Real.log ((w - 1 : ℕ) : ℝ) ≤ 22 / 5500 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogwm1_ge
    have h24 : 24 / ((w : ℝ) - 1) ≤ 24 / 5500 :=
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
  have hexp9 : Real.exp (9 / 1000 : ℝ) ≤ 101 / 100 := by
    have h1 : (991 / 1000 : ℝ) ≤ Real.exp (-(9 / 1000 : ℝ)) := by
      have := Real.add_one_le_exp (-(9 / 1000 : ℝ))
      linarith
    rw [Real.exp_neg] at h1
    have h2 : Real.exp (9 / 1000 : ℝ) ≤ (991 / 1000 : ℝ)⁻¹ :=
      (le_inv_comm₀ (by norm_num : (0 : ℝ) < 991 / 1000) (Real.exp_pos _)).mp h1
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
  have hw0_ge : (5500 : ℝ) ≤ Real.log (w0Const : ℝ) := by
    refine log_w0Const_sub_one_ge.trans ?_
    apply Real.log_le_log
    · have := w0Const_ge; exact_mod_cast (by omega : 0 < w0Const - 1)
    · exact_mod_cast (show w0Const - 1 ≤ w0Const by omega)
  have hlogy : 0 < Real.log (y : ℝ) := by
    have : Real.log (w0Const : ℝ) ≤ Real.log (y : ℝ) :=
      Real.log_le_log (by have := w0Const_ge; exact_mod_cast (by omega : 0 < w0Const))
        (by exact_mod_cast hy)
    linarith
  have h1 : (101 / 100 : ℝ) * (Real.log (y : ℝ) / Real.log (w0Const : ℝ)) ^ 2 ≤
      (Real.log (y : ℝ)) ^ 2 := by
    rw [div_pow]
    have hwsq : (101 / 100 : ℝ) ≤ (Real.log (w0Const : ℝ)) ^ 2 := by nlinarith
    have hdiv : (Real.log (y : ℝ)) ^ 2 / (Real.log (w0Const : ℝ)) ^ 2 ≤
        (Real.log (y : ℝ)) ^ 2 / (101 / 100 : ℝ) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hwsq
    have hmul : (101 / 100 : ℝ) * ((Real.log (y : ℝ)) ^ 2 / (101 / 100 : ℝ)) =
        (Real.log (y : ℝ)) ^ 2 := by ring
    nlinarith
  have h2 : 1 / Vbig n y ≤ (Real.log (y : ℝ)) ^ 2 := hrat.trans h1
  rw [div_le_iff₀ hVpos] at h2
  rw [div_le_iff₀ (sq_pos_of_pos hlogy)]
  linarith

/-! ## Section 3: Discrete beta-sieve (beta = 11/2) -/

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
      if !isUpper ∧ Real.log D ≤ (11 / 2 : ℝ) * Real.log (y : ℝ) then ∅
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
    (hnot : ¬ (!isUpper ∧ Real.log D ≤ (11 / 2 : ℝ) * Real.log (y : ℝ))) :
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
        ¬ (!isUpper ∧ Real.log D ≤ (11 / 2 : ℝ) * Real.log (y : ℝ)) →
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
      by_cases htr : Real.log D ≤ (11 / 2 : ℝ) * Real.log (y : ℝ)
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
    (hnot : ¬ (!isUpper ∧ Real.log D ≤ (11 / 2 : ℝ) * Real.log (y : ℝ))) :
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

private lemma Gbig_sub_Vbig_true (n : ℕ) (D : ℝ) (y : ℕ) (hy : w0Const ≤ y) :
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

private lemma Vbig_sub_Gbig_false (n : ℕ) (D : ℝ) (y : ℕ) (hy : w0Const ≤ y)
    (hgt : (11 / 2 : ℝ) * Real.log (y : ℝ) < Real.log D) :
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

private lemma op_step_le {n y : ℕ} {D t : ℝ} (hy : w0Const ≤ y) (hD : 1 < D) :
    let s := Real.log D / Real.log (y : ℝ)
    ∑ p ∈ (Finset.Ico w0Const y).filter Nat.Prime,
      nuVal n p * (if Real.log D / Real.log (p : ℝ) - 1 ≤ t then (1 : ℝ) else 0) * Vbig n p ≤
      (if s < t + 1 then max 0 ((101 / 100 : ℝ) * (t + 1) ^ 2 / s ^ 2 - 1) else 0) * Vbig n y := by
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
    have hVle : Vbig n p₀ ≤ (101 / 100 : ℝ) * (Real.log (y : ℝ) / Real.log (p₀ : ℝ)) ^ 2 * Vbig n y := by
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
    have hbound : Vbig n p₀ - Vbig n y ≤ ((101 / 100 : ℝ) * (t + 1) ^ 2 / s ^ 2 - 1) * Vbig n y := by
      have h1 : (101 / 100 : ℝ) * (Real.log (y : ℝ) / Real.log (p₀ : ℝ)) ^ 2 ≤
          (101 / 100 : ℝ) * (t + 1) ^ 2 / s ^ 2 := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hsq_le (by norm_num)
      nlinarith
    calc
      ∑ p ∈ S, nuVal n p * Vbig n p ≤ Vbig n p₀ - Vbig n y := hsum_le
      _ ≤ ((101 / 100 : ℝ) * (t + 1) ^ 2 / s ^ 2 - 1) * Vbig n y := hbound
      _ ≤ max 0 ((101 / 100 : ℝ) * (t + 1) ^ 2 / s ^ 2 - 1) * Vbig n y :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hVpos.le

noncomputable def expTail (u : ℝ) : ℝ := Real.exp (-max u 9)

private noncomputable def phiTail (s u : ℝ) : ℝ :=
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

private lemma op_expTail_le {n y : ℕ} {D : ℝ} (hy : w0Const ≤ y) (hD : 1 < D) :
    let s := Real.log D / Real.log (y : ℝ)
    ∑ p ∈ (Finset.Ico w0Const y).filter Nat.Prime,
      nuVal n p * expTail (Real.log D / Real.log (p : ℝ) - 1) * Vbig n p ≤
      ((1 / 100 : ℝ) * expTail (s - 1) + (101 / 100 : ℝ) / s ^ 2 * phiTail s (s - 1)) * Vbig n y := by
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
      ((1 / 100 : ℝ) + (101 / 100 : ℝ) / s ^ 2 * ((u p + 1) ^ 2 - s ^ 2)) * Vbig n y := by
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
    have halg : (101 / 100 : ℝ) * ((u p + 1) ^ 2 / s ^ 2) - 1 =
        (1 / 100 : ℝ) + (101 / 100 : ℝ) / s ^ 2 * ((u p + 1) ^ 2 - s ^ 2) := by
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
        ((1 / 100 : ℝ) * expTail (s - 1) + (101 / 100 : ℝ) / s ^ 2 * phiTail s (s - 1)) * Vbig n y := by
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
              ((1 / 100 : ℝ) * (expTail (s - 1) - expTail (u p)) +
                (101 / 100 : ℝ) / s ^ 2 * (phiTail s (s - 1) - phiTail s (u p))) * Vbig n y by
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
            ((1 / 100 : ℝ) * expTail (u p) +
              (101 / 100 : ℝ) / s ^ 2 * phiTail s (u p)) * Vbig n y := by
          calc
            expTail (u p) * (Vbig n p - Vbig n y)
              ≤ expTail (u p) * (((1 / 100 : ℝ) + (101 / 100 : ℝ) / s ^ 2 * ((u p + 1) ^ 2 - s ^ 2)) * Vbig n y) :=
                mul_le_mul_of_nonneg_left hVp hexp_nn
            _ = ((1 / 100 : ℝ) * expTail (u p) +
                (101 / 100 : ℝ) / s ^ 2 * (expTail (u p) * ((u p + 1) ^ 2 - s ^ 2))) * Vbig n y := by ring
            _ ≤ ((1 / 100 : ℝ) * expTail (u p) +
                (101 / 100 : ℝ) / s ^ 2 * phiTail s (u p)) * Vbig n y := by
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
        have hnn : 0 ≤ ((1 / 100 : ℝ) * (expTail (s - 1) - expTail (u p)) +
            (101 / 100 : ℝ) / s ^ 2 * (phiTail s (s - 1) - phiTail s (u p))) * Vbig n y := by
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
            ((1 / 100 : ℝ) * (expTail (u p') - expTail (u p)) +
              (101 / 100 : ℝ) / s ^ 2 * (phiTail s (u p') - phiTail s (u p))) * Vbig n y := by
          calc
            (expTail (u p') - expTail (u p)) * (Vbig n p' - Vbig n y)
              ≤ (expTail (u p') - expTail (u p)) *
                  (((1 / 100 : ℝ) + (101 / 100 : ℝ) / s ^ 2 * ((u p' + 1) ^ 2 - s ^ 2)) * Vbig n y) :=
                mul_le_mul_of_nonneg_left hVp' hdiff_nn
            _ = ((1 / 100 : ℝ) * (expTail (u p') - expTail (u p)) +
                (101 / 100 : ℝ) / s ^ 2 * ((expTail (u p') - expTail (u p)) * ((u p' + 1) ^ 2 - s ^ 2))) * Vbig n y := by ring
            _ ≤ ((1 / 100 : ℝ) * (expTail (u p') - expTail (u p)) +
                (101 / 100 : ℝ) / s ^ 2 * (phiTail s (u p') - phiTail s (u p))) * Vbig n y := by
                gcongr
        have halg : expTail (u p) * (Vbig n p - Vbig n p') + expTail (u p') * (Vbig n p' - Vbig n y) =
            expTail (u p) * (Vbig n p - Vbig n y) + (expTail (u p') - expTail (u p)) * (Vbig n p' - Vbig n y) := by
          ring
        linarith
  exact hmain L hL_sorted (fun p hp => (hL_mem p).mp hp) (fun _ q hq _ => (hL_mem q).mpr hq)

/-! ## Section 3d: Exact rational certificate for beta = 11/2 -/

def certSA : List ℕ :=
  [1720, 1575, 1440, 1316, 1202, 1094, 995, 903, 817, 737, 661, 591, 525, 463, 405, 350, 298, 250,
   208, 174, 145, 120, 99, 80, 65, 53, 43, 34, 25, 19, 14, 10, 7, 4, 2, 2]

def certSB : List ℕ :=
  [926, 807, 702, 610, 529, 457, 393, 337, 288, 245, 208, 174, 146, 121, 100, 81, 66, 53, 43, 34,
   25, 19, 14, 10, 7, 4, 2, 2]

def mkSteps (base8 : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | [x] => if 0 < x then [(base8 + 1, x)] else []
  | x :: y :: rest =>
    (if y < x then [(base8 + 1, x - y)] else []) ++ mkSteps (base8 + 1) (y :: rest)

def stepsA : List (ℕ × ℕ) := mkSteps 36 certSA
def stepsB : List (ℕ × ℕ) := (44, 62) :: mkSteps 44 certSB

-- Exact rational evaluation (at s = s16 / 16 with s16 < 160, i.e., s < 10)
-- Multiply LHS and RHS by (10^6 * 1000 * s16^2 * 64) so everything is exact ℕ arithmetic!
-- Wait: in ℚ, `evalL_Q` is tiny and exact; let's use exact ℕ scaled by 1000 * s16^2!
-- For s = s16 / 16 < 10:
--   exp term: 100 * (124 / 10^6) * (1/100 + (101/100) * (122 - (s16/16)^2) / (s16/16)^2)
--           = (124 / 10^4) * (1/100 + (101/100) * (122*256 - s16^2) / s16^2)
--           = (124 * (s16^2 + 101 * (31232 - s16^2))) / (10^6 * s16^2)
--           = (124 * (3154432 - 100 * s16^2)) / (10^6 * s16^2)
--   step term (t8, c1000) when s16 < 2 * (t8 + 8):
--     (c1000 / 1000) * ((101 / 100) * ((t8 + 8)/8)^2 / (s16/16)^2 - 1)
--     = (c1000 / 1000) * (101 * 4 * (t8 + 8)^2 - 100 * s16^2) / (100 * s16^2)
--     = (10 * c1000 * (404 * (t8 + 8)^2 - 100 * s16^2)) / (10^6 * s16^2)
private def evalLNum (steps : List (ℕ × ℕ)) (s16 : ℕ) : ℕ :=
  124 * (3154432 - 100 * s16 * s16) +
    (steps.map fun p =>
      if s16 < 2 * (p.1 + 8) then
        let num := 404 * (p.1 + 8) * (p.1 + 8)
        let den := 100 * s16 * s16
        if den ≤ num then 10 * p.2 * (num - den) else 0
      else 0).sum

-- Compare evalLNum steps s16 ≤ rhs_num where rhs = (123/10000 + S/1000) = (12300 + 1000 * S) / 10^6
private def checkGrid (steps : List (ℕ × ℕ)) (base8 : ℕ) (S : List ℕ) : Bool :=
  (List.range S.length).all fun i =>
    let s16 := 2 * (base8 + i)
    let sval := S.getD i 0
    evalLNum steps s16 ≤ (12300 + 1000 * sval) * s16 * s16

-- Tail on [9, 10] in 16 subintervals: s16 = 144 + k, x = (k + 1) / 16
-- 1 - x + x^2/2 - x^3/6 = (6 * 16^3 - 6 * 16^2 * (k+1) + 3 * 16 * (k+1)^2 - (k+1)^3) / (6 * 16^3)
-- = (24576 - 1536*(k+1) + 48*(k+1)^2 - (k+1)^3) / 24576
-- rhs = 100 * (123/10^6) * num / 24576 = (12300 * num) / (24576 * 10^6)
private def checkTail (steps : List (ℕ × ℕ)) : Bool :=
  (List.range 16).all fun k =>
    let s16 := 144 + k
    let m := k + 1
    let poly := 24576 + 48 * m * m - 1536 * m - m * m * m
    24576 * evalLNum steps s16 ≤ 12300 * poly * s16 * s16

private lemma cert_gridA_ok : checkGrid stepsB 36 certSA = true := by decide
private lemma cert_gridB_ok : checkGrid stepsA 44 certSB = true := by decide
private lemma cert_tailA_ok : checkTail stepsB = true := by decide
private lemma cert_tailB_ok : checkTail stepsA = true := by decide

private lemma cert_stepsA_sum : ∀ i < certSA.length,
    ((stepsA.filter fun p => 36 + i + 1 ≤ p.1).map Prod.snd).sum = certSA.getD i 0 := by
  decide

private lemma cert_stepsB_sum : ∀ i < certSB.length,
    ((stepsB.filter fun p => 44 + i + 1 ≤ p.1).map Prod.snd).sum = certSB.getD i 0 := by
  decide

private lemma cert_stepsB_all_sum :
    (stepsB.map Prod.snd).sum = 988 := by decide

private lemma cert_stepsA_le_72 : ∀ p ∈ stepsA, p.1 ≤ 72 := by decide
private lemma cert_stepsB_le_72 : ∀ p ∈ stepsB, p.1 ≤ 72 := by decide

noncomputable def majorFun (steps : List (ℕ × ℕ)) (u : ℝ) : ℝ :=
  100 * expTail u + (steps.map fun p => if u ≤ (p.1 : ℝ) / 8 then (p.2 : ℝ) / 1000 else 0).sum

lemma exp_neg_nine_bounds :
    (123 / 1000000 : ℝ) ≤ Real.exp (-9) ∧ Real.exp (-9) ≤ (124 / 1000000 : ℝ) := by
  have he1 : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : Real.exp 1 < (2719 / 1000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hp9 : Real.exp (9 : ℝ) = (Real.exp 1) ^ 9 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h1 : ((2718 / 1000 : ℝ) ^ 9) ≤ Real.exp 9 := by
    rw [hp9]; exact pow_le_pow_left₀ (by norm_num) he1.le 9
  have h2 : Real.exp 9 ≤ ((2719 / 1000 : ℝ) ^ 9) := by
    rw [hp9]; exact pow_le_pow_left₀ (Real.exp_pos 1).le he2.le 9
  rw [Real.exp_neg]
  constructor
  · rw [le_inv_comm₀ (by norm_num) (Real.exp_pos 9)]
    exact h2.trans (by norm_num)
  · rw [inv_le_comm₀ (Real.exp_pos 9) (by norm_num)]
    exact (by norm_num : ((124 / 1000000 : ℝ)⁻¹) ≤ (2718 / 1000 : ℝ) ^ 9).trans h1

private lemma exp_neg_ge_cubic {x : ℝ} (hx : 0 ≤ x) :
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

private lemma op_majorFun_le {n y : ℕ} {D : ℝ} (steps : List (ℕ × ℕ)) (hy : w0Const ≤ y) (hD : 1 < D) :
    let s := Real.log D / Real.log (y : ℝ)
    ∑ p ∈ (Finset.Ico w0Const y).filter Nat.Prime,
      nuVal n p * majorFun steps (Real.log D / Real.log (p : ℝ) - 1) * Vbig n p ≤
      (100 * ((1 / 100 : ℝ) * expTail (s - 1) + (101 / 100 : ℝ) / s ^ 2 * phiTail s (s - 1)) +
        (steps.map fun q => (q.2 : ℝ) / 1000 *
          (if s < (q.1 : ℝ) / 8 + 1 then max 0 ((101 / 100 : ℝ) * ((q.1 : ℝ) / 8 + 1) ^ 2 / s ^ 2 - 1) else 0)).sum) *
        Vbig n y := by
  dsimp only
  set s := Real.log D / Real.log (y : ℝ)
  set P := (Finset.Ico w0Const y).filter Nat.Prime
  have hVpos : 0 < Vbig n y := Vbig_pos n y
  have hsplit : ∑ p ∈ P, nuVal n p * majorFun steps (Real.log D / Real.log (p : ℝ) - 1) * Vbig n p =
      100 * (∑ p ∈ P, nuVal n p * expTail (Real.log D / Real.log (p : ℝ) - 1) * Vbig n p) +
        (steps.map fun q => (q.2 : ℝ) / 1000 *
          (∑ p ∈ P, nuVal n p *
            (if Real.log D / Real.log (p : ℝ) - 1 ≤ (q.1 : ℝ) / 8 then (1 : ℝ) else 0) * Vbig n p)).sum := by
    have hinner : ∀ (l : List (ℕ × ℕ)),
        ∑ p ∈ P, nuVal n p * (l.map fun q => if Real.log D / Real.log (p : ℝ) - 1 ≤ (q.1 : ℝ) / 8 then (q.2 : ℝ) / 1000 else 0).sum * Vbig n p =
          (l.map fun q => (q.2 : ℝ) / 1000 *
            ∑ p ∈ P, nuVal n p * (if Real.log D / Real.log (p : ℝ) - 1 ≤ (q.1 : ℝ) / 8 then (1 : ℝ) else 0) * Vbig n p).sum := by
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
        100 * (∑ p ∈ P, nuVal n p * expTail (Real.log D / Real.log (p : ℝ) - 1) * Vbig n p) +
          ∑ p ∈ P, nuVal n p * (steps.map fun q => if Real.log D / Real.log (p : ℝ) - 1 ≤ (q.1 : ℝ) / 8 then (q.2 : ℝ) / 1000 else 0).sum * Vbig n p := by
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
        (l.map fun q => (q.2 : ℝ) / 1000 *
          ∑ p ∈ P, nuVal n p * (if Real.log D / Real.log (p : ℝ) - 1 ≤ (q.1 : ℝ) / 8 then (1 : ℝ) else 0) * Vbig n p).sum ≤
        (l.map fun q => (q.2 : ℝ) / 1000 *
          (if s < (q.1 : ℝ) / 8 + 1 then max 0 ((101 / 100 : ℝ) * ((q.1 : ℝ) / 8 + 1) ^ 2 / s ^ 2 - 1) else 0)).sum * Vbig n y := by
      intro l
      induction l with
      | nil => simp
      | cons q rest ih =>
        simp only [List.map_cons, List.sum_cons, add_mul]
        apply add_le_add _ ih
        have hs := op_step_le (n := n) (t := (q.1 : ℝ) / 8) hy hD
        dsimp only at hs
        have hqnn : (0 : ℝ) ≤ (q.2 : ℝ) / 1000 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hs hqnn
        linarith
    exact hlist steps

private lemma evalLNum_bound {steps : List (ℕ × ℕ)} {s : ℝ} {s16 : ℕ}
    (hs16_pos : 0 < s16) (hs16_lt : s16 < 160) (hlo : (s16 : ℝ) / 16 ≤ s) (hs10 : s < 10) :
    100 * ((1 / 100 : ℝ) * expTail (s - 1) + (101 / 100 : ℝ) / s ^ 2 * phiTail s (s - 1)) +
      (steps.map fun q => (q.2 : ℝ) / 1000 *
        (if s < (q.1 : ℝ) / 8 + 1 then max 0 ((101 / 100 : ℝ) * ((q.1 : ℝ) / 8 + 1) ^ 2 / s ^ 2 - 1) else 0)).sum ≤
      (evalLNum steps s16 : ℝ) / ((1000000 : ℝ) * (s16 : ℝ) ^ 2) := by
  have hs16R : (0 : ℝ) < (s16 : ℝ) := by exact_mod_cast hs16_pos
  have hspos : (0 : ℝ) < s := lt_of_lt_of_le (by positivity) hlo
  have hs16_le_160 : (s16 : ℝ) ≤ 160 := by exact_mod_cast hs16_lt.le
  have h100s : 100 * s16 * s16 ≤ 3154432 := by nlinarith
  -- Step 1: Bound the expTail + phiTail part
  have hexp_part : 100 * ((1 / 100 : ℝ) * expTail (s - 1) + (101 / 100 : ℝ) / s ^ 2 * phiTail s (s - 1)) ≤
      (124 * (3154432 - 100 * (s16 : ℝ) ^ 2)) / ((1000000 : ℝ) * (s16 : ℝ) ^ 2) := by
    have hsm1 : s - 1 ≤ 9 := by linarith
    have he9 : expTail (s - 1) = Real.exp (-9) := by unfold expTail; rw [max_eq_right hsm1]
    have hp9 : phiTail s (s - 1) = Real.exp (-9) * (122 - s ^ 2) := by unfold phiTail; rw [if_pos hsm1]
    rw [he9, hp9]
    have hs_sq_ge : ((s16 : ℝ) / 16) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
    have hs_sq_lt : s ^ 2 < 100 := by nlinarith
    have h122 : 0 ≤ 122 - s ^ 2 := by linarith
    have hcomb : 100 * ((1 / 100 : ℝ) * Real.exp (-9) + (101 / 100 : ℝ) / s ^ 2 * (Real.exp (-9) * (122 - s ^ 2))) =
        100 * Real.exp (-9) * (101 * 122 / (100 * s ^ 2) - 1) := by
      field_simp [hspos.ne']
      ring
    rw [hcomb]
    have hdiv_le : 101 * 122 / (100 * s ^ 2) - 1 ≤
        (3154432 - 100 * (s16 : ℝ) ^ 2) / (100 * (s16 : ℝ) ^ 2) := by
      have h1 : 101 * 122 / (100 * s ^ 2) ≤ 101 * 122 / (100 * ((s16 : ℝ) / 16) ^ 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      have h2 : 101 * 122 / (100 * ((s16 : ℝ) / 16) ^ 2) - 1 =
          (3154432 - 100 * (s16 : ℝ) ^ 2) / (100 * (s16 : ℝ) ^ 2) := by
        field_simp [hs16R.ne']
        ring
      linarith
    have hnn : 0 ≤ (3154432 - 100 * (s16 : ℝ) ^ 2) / (100 * (s16 : ℝ) ^ 2) := by
      apply div_nonneg _ (by positivity)
      nlinarith
    have h9hi := exp_neg_nine_bounds.2
    calc
      100 * Real.exp (-9) * (101 * 122 / (100 * s ^ 2) - 1)
        ≤ 100 * (124 / 1000000 : ℝ) * ((3154432 - 100 * (s16 : ℝ) ^ 2) / (100 * (s16 : ℝ) ^ 2)) := by
          apply mul_le_mul (by linarith) hdiv_le _ (by positivity)
          have : (0 : ℝ) < 101 * 122 / (100 * s ^ 2) - 1 := by
            rw [sub_pos, one_lt_div (by positivity)]; nlinarith
          linarith
      _ = (124 * (3154432 - 100 * (s16 : ℝ) ^ 2)) / ((1000000 : ℝ) * (s16 : ℝ) ^ 2) := by
          field_simp [hs16R.ne']
  -- Step 2: Bound the step sum term-by-term
  have hstep_part : ∀ (l : List (ℕ × ℕ)),
      (l.map fun q => (q.2 : ℝ) / 1000 *
        (if s < (q.1 : ℝ) / 8 + 1 then max 0 ((101 / 100 : ℝ) * ((q.1 : ℝ) / 8 + 1) ^ 2 / s ^ 2 - 1) else 0)).sum ≤
      ((l.map fun p =>
        if s16 < 2 * (p.1 + 8) then
          let num := 404 * (p.1 + 8) * (p.1 + 8)
          let den := 100 * s16 * s16
          if den ≤ num then 10 * p.2 * (num - den) else 0
        else 0).sum : ℕ) / ((1000000 : ℝ) * (s16 : ℝ) ^ 2) := by
    intro l
    induction l with
    | nil => simp
    | cons q rest ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
      apply add_le_add _ ih
      by_cases hcond : s < (q.1 : ℝ) / 8 + 1
      · rw [if_pos hcond]
        have hs16_lt_q : s16 < 2 * (q.1 + 8) := by
          have h1 : (s16 : ℝ) / 16 < (q.1 : ℝ) / 8 + 1 := lt_of_le_of_lt hlo hcond
          have h2 : (s16 : ℝ) < 2 * ((q.1 : ℝ) + 8) := by linarith
          exact_mod_cast (show (s16 : ℝ) < ((2 * (q.1 + 8) : ℕ) : ℝ) by push_cast; linarith)
        rw [if_pos hs16_lt_q]
        by_cases hnum : 100 * s16 * s16 ≤ 404 * (q.1 + 8) * (q.1 + 8)
        · rw [if_pos hnum]
          have hmax_le : max 0 ((101 / 100 : ℝ) * ((q.1 : ℝ) / 8 + 1) ^ 2 / s ^ 2 - 1) ≤
              (404 * ((q.1 : ℝ) + 8) ^ 2 - 100 * (s16 : ℝ) ^ 2) / (100 * (s16 : ℝ) ^ 2) := by
            apply max_le
            · apply div_nonneg _ (by positivity)
              have hnumR : (100 * (s16 : ℝ) ^ 2) ≤ 404 * ((q.1 : ℝ) + 8) ^ 2 := by
                have h := (Nat.cast_le (α := ℝ)).mpr hnum
                push_cast at h; nlinarith
              linarith
            · have hs_sq_ge : ((s16 : ℝ) / 16) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
              have h1 : (101 / 100 : ℝ) * ((q.1 : ℝ) / 8 + 1) ^ 2 / s ^ 2 ≤
                  (101 / 100 : ℝ) * ((q.1 : ℝ) / 8 + 1) ^ 2 / ((s16 : ℝ) / 16) ^ 2 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hs_sq_ge
              have h2 : (101 / 100 : ℝ) * ((q.1 : ℝ) / 8 + 1) ^ 2 / ((s16 : ℝ) / 16) ^ 2 - 1 =
                  (404 * ((q.1 : ℝ) + 8) ^ 2 - 100 * (s16 : ℝ) ^ 2) / (100 * (s16 : ℝ) ^ 2) := by
                field_simp [hs16R.ne']
                ring
              linarith
          have hcast_eq : ((10 * q.2 * (404 * (q.1 + 8) * (q.1 + 8) - 100 * s16 * s16) : ℕ) : ℝ) /
              ((1000000 : ℝ) * (s16 : ℝ) ^ 2) =
              (q.2 : ℝ) / 1000 * ((404 * ((q.1 : ℝ) + 8) ^ 2 - 100 * (s16 : ℝ) ^ 2) / (100 * (s16 : ℝ) ^ 2)) := by
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hnum]
            push_cast
            field_simp [hs16R.ne']
            ring
          rw [hcast_eq]
          exact mul_le_mul_of_nonneg_left hmax_le (by positivity)
        · rw [if_neg hnum, Nat.cast_zero, zero_div]
          have hneg : (101 / 100 : ℝ) * ((q.1 : ℝ) / 8 + 1) ^ 2 / s ^ 2 - 1 ≤ 0 := by
            have hlt : 404 * (q.1 + 8) * (q.1 + 8) < 100 * s16 * s16 := Nat.lt_of_not_ge hnum
            have hltR : 404 * ((q.1 : ℝ) + 8) ^ 2 < 100 * (s16 : ℝ) ^ 2 := by
              have h := (Nat.cast_lt (α := ℝ)).mpr hlt
              push_cast at h; nlinarith
            have hs_sq_ge : ((s16 : ℝ) / 16) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
            have h1 : (101 / 100 : ℝ) * ((q.1 : ℝ) / 8 + 1) ^ 2 / s ^ 2 ≤
                (101 / 100 : ℝ) * ((q.1 : ℝ) / 8 + 1) ^ 2 / ((s16 : ℝ) / 16) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hs_sq_ge
            have h2 : (101 / 100 : ℝ) * ((q.1 : ℝ) / 8 + 1) ^ 2 / ((s16 : ℝ) / 16) ^ 2 < 1 := by
              rw [div_lt_one (by positivity)]
              linarith
            linarith
          rw [max_eq_left hneg, mul_zero]
      · rw [if_neg hcond, mul_zero]
        positivity
  unfold evalLNum
  rw [Nat.cast_add, add_div]
  have hcast1 : ((124 * (3154432 - 100 * s16 * s16) : ℕ) : ℝ) =
      124 * (3154432 - 100 * (s16 : ℝ) ^ 2) := by
    rw [Nat.cast_mul, Nat.cast_sub h100s]
    push_cast
    ring
  rw [hcast1]
  exact add_le_add hexp_part (hstep_part steps)

private lemma majorFun_step_bounds :
    (∀ s : ℝ, (9 / 2 : ℝ) ≤ s →
      100 * ((1 / 100 : ℝ) * expTail (s - 1) + (101 / 100 : ℝ) / s ^ 2 * phiTail s (s - 1)) +
        (stepsB.map fun q => (q.2 : ℝ) / 1000 *
          (if s < (q.1 : ℝ) / 8 + 1 then max 0 ((101 / 100 : ℝ) * ((q.1 : ℝ) / 8 + 1) ^ 2 / s ^ 2 - 1) else 0)).sum ≤
        majorFun stepsA s) ∧
    (∀ s : ℝ, (11 / 2 : ℝ) ≤ s →
      100 * ((1 / 100 : ℝ) * expTail (s - 1) + (101 / 100 : ℝ) / s ^ 2 * phiTail s (s - 1)) +
        (stepsA.map fun q => (q.2 : ℝ) / 1000 *
          (if s < (q.1 : ℝ) / 8 + 1 then max 0 ((101 / 100 : ℝ) * ((q.1 : ℝ) / 8 + 1) ^ 2 / s ^ 2 - 1) else 0)).sum ≤
        majorFun stepsB s) := by
  have hge10 : ∀ (stepsIn stepsOut : List (ℕ × ℕ)) (hcap : ∀ p ∈ stepsIn, p.1 ≤ 72) (s : ℝ),
      10 ≤ s →
      100 * ((1 / 100 : ℝ) * expTail (s - 1) + (101 / 100 : ℝ) / s ^ 2 * phiTail s (s - 1)) +
        (stepsIn.map fun q => (q.2 : ℝ) / 1000 *
          (if s < (q.1 : ℝ) / 8 + 1 then max 0 ((101 / 100 : ℝ) * ((q.1 : ℝ) / 8 + 1) ^ 2 / s ^ 2 - 1) else 0)).sum ≤
        majorFun stepsOut s := by
    intro stepsIn stepsOut hcap s hs10
    have hzero : (stepsIn.map fun q => (q.2 : ℝ) / 1000 *
        (if s < (q.1 : ℝ) / 8 + 1 then max 0 ((101 / 100 : ℝ) * ((q.1 : ℝ) / 8 + 1) ^ 2 / s ^ 2 - 1) else 0)).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      have hq72 : (q.1 : ℝ) ≤ 72 := by exact_mod_cast hcap q hq
      have hnot : ¬ (s < (q.1 : ℝ) / 8 + 1) := by linarith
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
    have hsteps_nn : 0 ≤ (stepsOut.map fun p => if s ≤ (p.1 : ℝ) / 8 then (p.2 : ℝ) / 1000 else 0).sum := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
      split_ifs <;> positivity
    have hmaj_ge : 100 * Real.exp (-s) ≤ majorFun stepsOut s := by
      unfold majorFun expTail
      rw [max_eq_left (by linarith)]
      linarith
    refine le_trans ?_ hmaj_ge
    have hsplit_e : Real.exp (-(s - 1)) = Real.exp 1 * Real.exp (-s) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit_e]
    have hehi : Real.exp 1 < 2719 / 1000 := by linarith [Real.exp_one_lt_d9]
    have hspos : 0 < s := by linarith
    have hcoeff : (1 / 100 : ℝ) * Real.exp 1 + (101 / 100 : ℝ) / s ^ 2 * (Real.exp 1 * (2 * (s + 1))) ≤ 1 := by
      have hdiv : 2 * (s + 1) / s ^ 2 ≤ 22 / 100 := by
        rw [div_le_iff₀ (sq_pos_of_pos hspos)]
        nlinarith
      have heq : (101 / 100 : ℝ) / s ^ 2 * (Real.exp 1 * (2 * (s + 1))) =
          (101 / 100 : ℝ) * Real.exp 1 * (2 * (s + 1) / s ^ 2) := by ring
      rw [heq]
      have h1 : (101 / 100 : ℝ) * Real.exp 1 * (2 * (s + 1) / s ^ 2) ≤
          (101 / 100 : ℝ) * (2719 / 1000 : ℝ) * (22 / 100 : ℝ) := by
        have hpos1 : 0 ≤ (101 / 100 : ℝ) * Real.exp 1 := by positivity
        calc
          _ ≤ (101 / 100 : ℝ) * Real.exp 1 * (22 / 100 : ℝ) := mul_le_mul_of_nonneg_left hdiv hpos1
          _ ≤ (101 / 100 : ℝ) * (2719 / 1000 : ℝ) * (22 / 100 : ℝ) := by nlinarith
      nlinarith
    have hexp_nn : 0 < Real.exp (-s) := Real.exp_pos _
    have hrew : 100 * ((1 / 100 : ℝ) * (Real.exp 1 * Real.exp (-s)) +
        (101 / 100 : ℝ) / s ^ 2 * (Real.exp 1 * Real.exp (-s) * (2 * (s + 1)))) =
        100 * Real.exp (-s) * ((1 / 100 : ℝ) * Real.exp 1 + (101 / 100 : ℝ) / s ^ 2 * (Real.exp 1 * (2 * (s + 1)))) := by
      ring
    rw [hrew]
    nlinarith
  have htail910 : ∀ (stepsIn stepsOut : List (ℕ × ℕ)) (hchk : checkTail stepsIn = true) (s : ℝ),
      9 ≤ s → s < 10 →
      100 * ((1 / 100 : ℝ) * expTail (s - 1) + (101 / 100 : ℝ) / s ^ 2 * phiTail s (s - 1)) +
        (stepsIn.map fun q => (q.2 : ℝ) / 1000 *
          (if s < (q.1 : ℝ) / 8 + 1 then max 0 ((101 / 100 : ℝ) * ((q.1 : ℝ) / 8 + 1) ^ 2 / s ^ 2 - 1) else 0)).sum ≤
        majorFun stepsOut s := by
    intro stepsIn stepsOut hchk s hs9 hs10
    set k : ℕ := Nat.floor (16 * (s - 9)) with hk_def
    have hk_lt : k < 16 := by
      rw [hk_def, Nat.floor_lt (by linarith)]
      push_cast
      linarith
    have hk_lo : (k : ℝ) ≤ 16 * (s - 9) := Nat.floor_le (by linarith)
    have hk_hi : 16 * (s - 9) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    set s16 : ℕ := 144 + k
    have hs16_le : (s16 : ℝ) / 16 ≤ s := by
      dsimp only [s16]; push_cast; linarith
    have h1 := evalLNum_bound (steps := stepsIn) (s := s) (s16 := s16) (by omega) (by omega) hs16_le hs10
    have hchk_k : 24576 * evalLNum stepsIn s16 ≤
        12300 * (24576 + 48 * (k + 1) * (k + 1) - 1536 * (k + 1) - (k + 1) * (k + 1) * (k + 1)) * s16 * s16 := by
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
    have hchkR : (evalLNum stepsIn s16 : ℝ) / ((1000000 : ℝ) * (s16 : ℝ) ^ 2) ≤
        100 * (123 / 1000000 : ℝ) *
          (1 - ((k + 1 : ℕ) : ℝ) / 16 + (((k + 1 : ℕ) : ℝ) / 16) ^ 2 / 2 - (((k + 1 : ℕ) : ℝ) / 16) ^ 3 / 6) := by
      rw [← hpoly_eq]
      have hchk' := (Nat.cast_le (α := ℝ)).mpr hchk_k
      push_cast at hchk'
      have hs16R : (0 : ℝ) < (s16 : ℝ) := by exact_mod_cast (show 0 < s16 by omega)
      rw [div_le_iff₀ (by positivity)]
      have heq : 100 * (123 / 1000000 : ℝ) *
          ((24576 + 48 * (k + 1) * (k + 1) - 1536 * (k + 1) - (k + 1) * (k + 1) * (k + 1) : ℕ) : ℝ) / 24576 *
          ((1000000 : ℝ) * (s16 : ℝ) ^ 2) =
          (12300 * ((24576 + 48 * (k + 1) * (k + 1) - 1536 * (k + 1) - (k + 1) * (k + 1) * (k + 1) : ℕ) : ℝ) *
            (s16 : ℝ) * (s16 : ℝ)) / 24576 := by
        ring
      have hmul : 100 * (123 / 1000000 : ℝ) *
          (((24576 + 48 * (k + 1) * (k + 1) - 1536 * (k + 1) - (k + 1) * (k + 1) * (k + 1) : ℕ) : ℝ) / 24576) *
          ((1000000 : ℝ) * (s16 : ℝ) ^ 2) =
          (12300 * ((24576 + 48 * (k + 1) * (k + 1) - 1536 * (k + 1) - (k + 1) * (k + 1) * (k + 1) : ℕ) : ℝ) *
            (s16 : ℝ) * (s16 : ℝ)) / 24576 := by
        ring
      rw [hmul, le_div_iff₀ (by norm_num)]
      linarith
    have hexp_low : 100 * (123 / 1000000 : ℝ) *
        (1 - ((k + 1 : ℕ) : ℝ) / 16 + (((k + 1 : ℕ) : ℝ) / 16) ^ 2 / 2 - (((k + 1 : ℕ) : ℝ) / 16) ^ 3 / 6) ≤
        100 * Real.exp (-s) := by
      have hcub := exp_neg_ge_cubic (x := ((k + 1 : ℕ) : ℝ) / 16) (by positivity)
      have hs_le : s ≤ 9 + ((k + 1 : ℕ) : ℝ) / 16 := by push_cast; linarith
      have hexp_s : Real.exp (-9) * Real.exp (-(((k + 1 : ℕ) : ℝ) / 16)) ≤ Real.exp (-s) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have h9lo := exp_neg_nine_bounds.1
      have hcub_nn : 0 ≤ Real.exp (-(((k + 1 : ℕ) : ℝ) / 16)) := (Real.exp_pos _).le
      nlinarith
    have hsteps_nn : 0 ≤ (stepsOut.map fun p => if s ≤ (p.1 : ℝ) / 8 then (p.2 : ℝ) / 1000 else 0).sum := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
      split_ifs <;> positivity
    have hmaj_ge : 100 * Real.exp (-s) ≤ majorFun stepsOut s := by
      unfold majorFun expTail
      rw [max_eq_left hs9]
      linarith
    linarith
  have hgrid : ∀ (stepsIn stepsOut : List (ℕ × ℕ)) (base8 : ℕ) (S : List ℕ),
      0 < base8 →
      base8 + S.length = 72 →
      checkGrid stepsIn base8 S = true →
      (∀ i < S.length, ((stepsOut.filter fun p => base8 + i + 1 ≤ p.1).map Prod.snd).sum = S.getD i 0) →
      ∀ s : ℝ, (base8 : ℝ) / 8 ≤ s → s < 9 →
      100 * ((1 / 100 : ℝ) * expTail (s - 1) + (101 / 100 : ℝ) / s ^ 2 * phiTail s (s - 1)) +
        (stepsIn.map fun q => (q.2 : ℝ) / 1000 *
          (if s < (q.1 : ℝ) / 8 + 1 then max 0 ((101 / 100 : ℝ) * ((q.1 : ℝ) / 8 + 1) ^ 2 / s ^ 2 - 1) else 0)).sum ≤
        majorFun stepsOut s := by
    intro stepsIn stepsOut base8 S hbase hlen hchk hsumS s hlo hs9
    set i : ℕ := Nat.floor (8 * s - (base8 : ℝ)) with hi_def
    have hi_lt : i < S.length := by
      rw [hi_def, Nat.floor_lt (by linarith)]
      have h72 : (base8 : ℝ) + (S.length : ℝ) = 72 := by exact_mod_cast hlen
      linarith
    have hi_lo : (i : ℝ) ≤ 8 * s - (base8 : ℝ) := Nat.floor_le (by linarith)
    have hi_hi : 8 * s - (base8 : ℝ) < (i : ℝ) + 1 := Nat.lt_floor_add_one _
    set s16 : ℕ := 2 * (base8 + i)
    have hs16_pos : 0 < s16 := by omega
    have hs16_le : (s16 : ℝ) / 16 ≤ s := by dsimp only [s16]; push_cast; linarith
    have hs16_lt : s16 < 160 := by omega
    have h1 := evalLNum_bound (steps := stepsIn) (s := s) (s16 := s16) hs16_pos hs16_lt hs16_le (by linarith)
    have hchk_i : evalLNum stepsIn s16 ≤ (12300 + 1000 * S.getD i 0) * s16 * s16 := by
      have hall := List.all_eq_true.mp hchk
      simpa [s16] using hall i (List.mem_range.mpr hi_lt)
    have hchkR : (evalLNum stepsIn s16 : ℝ) / ((1000000 : ℝ) * (s16 : ℝ) ^ 2) ≤
        100 * (123 / 1000000 : ℝ) + (S.getD i 0 : ℝ) / 1000 := by
      have hchk' := (Nat.cast_le (α := ℝ)).mpr hchk_i
      push_cast at hchk'
      have hs16R : (0 : ℝ) < (s16 : ℝ) := by exact_mod_cast hs16_pos
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hmaj_ge : 100 * (123 / 1000000 : ℝ) + (S.getD i 0 : ℝ) / 1000 ≤ majorFun stepsOut s := by
      unfold majorFun expTail
      rw [max_eq_right hs9.le]
      have h9lo := exp_neg_nine_bounds.1
      have hstep_ge : (S.getD i 0 : ℝ) / 1000 ≤
          (stepsOut.map fun p => if s ≤ (p.1 : ℝ) / 8 then (p.2 : ℝ) / 1000 else 0).sum := by
        rw [← hsumS i hi_lt]
        have hlist_ge : ∀ (l : List (ℕ × ℕ)),
            (((l.filter fun p => base8 + i + 1 ≤ p.1).map Prod.snd).sum : ℕ) / (1000 : ℝ) ≤
              (l.map fun p => if s ≤ (p.1 : ℝ) / 8 then (p.2 : ℝ) / 1000 else 0).sum := by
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
            · have : (0 : ℝ) ≤ (p.2 : ℝ) / 1000 := by positivity
              linarith
            · linarith
        exact hlist_ge stepsOut
      linarith
    linarith
  constructor
  · intro s hs
    by_cases h9 : s < 9
    · exact hgrid stepsB stepsA 36 certSA (by omega) rfl cert_gridA_ok cert_stepsA_sum s (by linarith) h9
    · push Not at h9
      by_cases h10 : s < 10
      · exact htail910 stepsB stepsA cert_tailA_ok s h9 h10
      · exact hge10 stepsB stepsA cert_stepsB_le_72 s (not_lt.mp h10)
  · intro s hs
    by_cases h9 : s < 9
    · exact hgrid stepsA stepsB 44 certSB (by omega) rfl cert_gridB_ok cert_stepsB_sum s (by linarith) h9
    · push Not at h9
      by_cases h10 : s < 10
      · exact htail910 stepsA stepsB cert_tailB_ok s h9 h10
      · exact hge10 stepsA stepsB cert_stepsA_le_72 s (not_lt.mp h10)

private lemma majorFun_stepsB_ge_one {u : ℝ} (hu : u ≤ 11 / 2) :
    1 ≤ majorFun stepsB u := by
  unfold majorFun expTail
  have hu9 : u ≤ 9 := by linarith
  rw [max_eq_right hu9]
  have h9lo := exp_neg_nine_bounds.1
  have hge : (988 : ℝ) / 1000 ≤
      (stepsB.map fun p => if u ≤ (p.1 : ℝ) / 8 then (p.2 : ℝ) / 1000 else 0).sum := by
    have hall : ∀ p ∈ stepsB, u ≤ (p.1 : ℝ) / 8 := by
      intro p hp
      have h44 : 44 ≤ p.1 := by
        have hdec : ∀ q ∈ stepsB, 44 ≤ q.1 := by decide
        exact hdec p hp
      have h44R : (44 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast h44
      linarith
    have heq : (stepsB.map fun p => if u ≤ (p.1 : ℝ) / 8 then (p.2 : ℝ) / 1000 else 0).sum =
        ((stepsB.map Prod.snd).sum : ℕ) / (1000 : ℝ) := by
      have hgen : ∀ (l : List (ℕ × ℕ)), (∀ p ∈ l, u ≤ (p.1 : ℝ) / 8) →
          (l.map fun p => if u ≤ (p.1 : ℝ) / 8 then (p.2 : ℝ) / 1000 else 0).sum =
            ((l.map Prod.snd).sum : ℕ) / (1000 : ℝ) := by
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
    ((9 / 2 : ℝ) ≤ Real.log D / Real.log (y : ℝ) →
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
          have hld : (9 / 2 : ℝ) * Real.log (y : ℝ) ≤ Real.log D :=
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
      by_cases htr : Real.log D ≤ (11 / 2 : ℝ) * Real.log (y : ℝ)
      · have hempty : sieveSupp false D y = ∅ := by rw [sieveSupp]; simp [htr]
        have hG0 : Gbig n false D y = 0 := by unfold Gbig; rw [hempty, Finset.sum_empty]
        rw [hG0, sub_zero]
        have hsle : s ≤ 11 / 2 := (div_le_iff₀ hlogy).mpr htr
        have hge1 := majorFun_stepsB_ge_one hsle
        nlinarith
      · push_neg at htr
        have hs112 : (11 / 2 : ℝ) < s := (lt_div_iff₀ hlogy).mpr htr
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
          have harg_ge : (9 / 2 : ℝ) ≤ Real.log (D / (p : ℝ)) / Real.log (p : ℝ) := by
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

lemma Gbig_lower_third {n y : ℕ} {D : ℝ} (hy : w0Const ≤ y) (hD : 1 < D)
    (hs : (59 / 10 : ℝ) ≤ Real.log D / Real.log (y : ℝ)) :
    (1 / 3 : ℝ) * Vbig n y ≤ Gbig n false D y := by
  have h1 := (sieve_main_bound y n D hy hD).2
  set s := Real.log D / Real.log (y : ℝ)
  have hmaj_le : majorFun stepsB s ≤ 2 / 3 := by
    unfold majorFun expTail
    have h9hi := exp_neg_nine_bounds.2
    have hexp_le : Real.exp (-max s 9) ≤ 124 / 1000000 :=
      (Real.exp_le_exp.mpr (neg_le_neg (le_max_right s 9))).trans h9hi
    have hsum_le : (stepsB.map fun p => if s ≤ (p.1 : ℝ) / 8 then (p.2 : ℝ) / 1000 else 0).sum ≤
        610 / 1000 := by
      have hle_filt : (stepsB.map fun p => if s ≤ (p.1 : ℝ) / 8 then (p.2 : ℝ) / 1000 else 0).sum ≤
          ((stepsB.filter fun p => 48 ≤ p.1).map Prod.snd).sum / (1000 : ℝ) := by
        have hgen : ∀ (l : List (ℕ × ℕ)),
            (l.map fun p => if s ≤ (p.1 : ℝ) / 8 then (p.2 : ℝ) / 1000 else 0).sum ≤
              (((l.filter fun p => 48 ≤ p.1).map Prod.snd).sum : ℕ) / (1000 : ℝ) := by
          intro l
          induction l with
          | nil => simp
          | cons p rest ih =>
            simp only [List.map_cons, List.sum_cons, List.filter_cons]
            split_ifs with hsle h48
            · simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
              linarith
            · exfalso
              have hlt : p.1 < 48 := by
                have := of_decide_eq_false (Bool.eq_false_iff.mpr h48); omega
              have hle47 : (p.1 : ℝ) ≤ 47 := by exact_mod_cast (show p.1 ≤ 47 by omega)
              linarith
            · simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
              have : (0 : ℝ) ≤ (p.2 : ℝ) / 1000 := by positivity
              linarith
            · linarith
        exact hgen stepsB
      have h48_val : ((stepsB.filter fun p => 48 ≤ p.1).map Prod.snd).sum = 610 := by decide
      rw [h48_val] at hle_filt
      exact hle_filt
    linarith
  have hVpos : 0 < Vbig n y := Vbig_pos n y
  nlinarith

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


end DoubleChen.PrimeSieve

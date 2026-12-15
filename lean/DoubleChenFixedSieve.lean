import DoubleChen
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace DoubleChen

open Filter Finset
open scoped Topology

def smallPrimes (B : ℕ) := (range (B + 1)).filter Nat.Prime

def wheelMod (B : ℕ) := ∏ q ∈ smallPrimes B, q

theorem wheelMod_pos (B : ℕ) : 0 < wheelMod B :=
  Finset.prod_pos fun _ hq => (mem_filter.mp hq).2.pos

noncomputable def fixedSifted (B N : ℕ) : Finset ℕ := by
  classical
  exact (Icc (N / 3) (2 * N / 3)).filter (fun p => p.Prime ∧
    ∀ q ∈ smallPrimes B, ¬ q ∣ p + 2 ∧ ¬ q ∣ N - p)

/-- Compatible divisor conditions specify exactly one class of p+2 modulo the lcm. -/
theorem mixed_divisor_class {N d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (h : d.gcd e ∣ N + 2) :
    ∃ r < d.lcm e, ∀ p ≤ N, (d ∣ p + 2 ∧ e ∣ N - p) ↔ Nat.ModEq (d.lcm e) (p + 2) r := by
  have hcompat : Nat.ModEq (d.gcd e) 0 (N + 2) := (Nat.modEq_zero_iff_dvd.mpr h).symm
  let r := Nat.chineseRemainder' (n := d) (m := e) hcompat
  refine ⟨r.val, Nat.chineseRemainder'_lt_lcm hcompat hd.ne' he.ne', ?_⟩
  intro p hp
  have hsub : N + 2 - (p + 2) = N - p := by omega
  have heq : (e ∣ N - p) ↔ Nat.ModEq e (p + 2) (N + 2) := by
    rw [Nat.modEq_iff_dvd' (by omega : p + 2 ≤ N + 2), hsub]
  rw [← Nat.modEq_zero_iff_dvd, heq, ← Nat.modEq_and_modEq_iff_modEq_lcm]
  exact ⟨fun ⟨h₁,h₂⟩ => ⟨h₁.trans r.property.1.symm, h₂.trans r.property.2.symm⟩,
    fun ⟨h₁,h₂⟩ => ⟨h₁.trans r.property.1, h₂.trans r.property.2⟩⟩

theorem mixed_divisors_require_compatibility {N p d e : ℕ} (hp : p ≤ N)
    (hl : d ∣ p + 2) (hr : e ∣ N - p) : d.gcd e ∣ N + 2 := by
  have h := dvd_add ((Nat.gcd_dvd_left d e).trans hl) ((Nat.gcd_dvd_right d e).trans hr)
  rwa [show p + 2 + (N - p) = N + 2 by omega] at h

/-- The two forbidden congruences have one common residue exactly at divisors of N+2. -/
theorem overlap_card {q : ℕ} (hq : 0 < q) (N : ℕ) :
    ((range q).filter (fun a => q ∣ a + 2 ∧ Nat.ModEq q a N)).card =
      if q ∣ N + 2 then 1 else 0 := by
  classical
  have hmod : Nat.ModEq q (N % q) N := Nat.mod_modEq _ _
  by_cases h : q ∣ N + 2
  · rw [ite_eq_left h]
    have hset : (range q).filter (fun a => q ∣ a + 2 ∧ Nat.ModEq q a N) = {N % q} := by
      ext a
      simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨ha, _, heq⟩
        exact (heq.trans hmod.symm).eq_of_lt_of_lt ha (Nat.mod_lt _ hq)
      · rintro rfl
        exact ⟨Nat.mod_lt _ hq, ((hmod.add_right 2).dvd_iff (dvd_refl q)).mpr h, hmod⟩
    simp [hset]
  · rw [ite_eq_right h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a _ ha
    exact h (((ha.2.add_right 2).dvd_iff (dvd_refl q)).mp ha.1)

/-- At the frozen twelfth-power cutoff, the two shifted values share a prime factor
    for only O(N^(11/12)) of the jointly rough candidates. -/
theorem shared_factor_loss {N : ℕ} (hN : 2 ≤ N) :
    let E := (candidates rough N).filter (fun p => ¬ (p + 2).Coprime (N - p))
    N * E.card ^ 12 ≤ (12 * (N + 2)) ^ 12 := by
  classical
  let E := (candidates rough N).filter (fun p => ¬ (p + 2).Coprime (N - p))
  change N * E.card ^ 12 ≤ (12 * (N + 2)) ^ 12
  have hex : ∃ t : ℕ, N < t ^ 12 :=
    ⟨N + 2, lt_of_lt_of_le (by omega : N < N + 2) (Nat.le_self_pow (by decide) _)⟩
  let z := Nat.find hex
  have hzpow : N < z ^ 12 := Nat.find_spec hex
  have hz : 2 ≤ z := by
    by_contra! h
    rcases (show z = 0 ∨ z = 1 by omega) with e | e
    · simp [e] at hzpow
    · simp [e] at hzpow
      omega
  let P := (N + 2).primeFactors.filter (fun q => N < q ^ 12)
  have lower : ∀ q ∈ P, z ≤ q := fun _ hq => Nat.find_min' hex (mem_filter.mp hq).2
  have hprod : (∏ q ∈ P, q) ∣ N + 2 := Finset.prod_primes_dvd _
    (fun _ hq => (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).prime)
    (fun _ hq => Nat.dvd_of_mem_primeFactors (mem_filter.mp hq).1)
  have hcap : P.card ≤ 12 := by
    have hbound := (pow_card_le_prod P id z lower).trans (Nat.le_of_dvd (by omega) hprod)
    have hbig : N + 2 < z ^ 13 := by
      have hm := Nat.mul_le_mul (show N + 1 ≤ z ^ 12 by omega) hz
      rw [pow_succ]
      omega
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by omega : 1 < z)).mp
      (lt_of_le_of_lt hbound hbig))
  let K := (N + 2) / z
  let row (q : ℕ) := (Icc 1 K).image (fun k => q * k - 2)
  have hsub : E ⊆ P.biUnion row := by
    intro p hp
    obtain ⟨hgood, hnc⟩ := mem_filter.mp hp
    obtain ⟨hin, _, hleft, _⟩ := mem_filter.mp hgood
    have hi := (mem_Icc.mp hin).2
    obtain ⟨q, hprime, hl, hr⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hqpow := hleft.2.trans_le
      (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hprime.two_le hl) 12)
    have hqdiv : q ∣ N + 2 := by
      have hsum := dvd_add hl hr
      rwa [show p + 2 + (N - p) = N + 2 by omega] at hsum
    have hq : q ∈ P := mem_filter.mpr ⟨hprime.mem_primeFactors hqdiv (by omega), hqpow⟩
    obtain ⟨k, hk⟩ := hl
    have hkpos : 1 ≤ k := by
      cases k with
      | zero => simp at hk
      | succ k => omega
    have hkK : k ≤ K := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < z)).mpr
      calc k * z = z * k := Nat.mul_comm _ _
           _ ≤ q * k := Nat.mul_le_mul_right k (lower _ hq)
           _ ≤ N + 2 := by omega
    exact mem_biUnion.mpr ⟨q, hq, mem_image.mpr ⟨k, mem_Icc.mpr ⟨hkpos, hkK⟩, by omega⟩⟩
  have hs := Finset.card_biUnion_le_card_mul P row K (fun q _ =>
    (Finset.card_image_le (s := Icc 1 K) (f := fun k => q*k-2)).trans (by simp))
  have hcard := ((card_le_card hsub).trans hs).trans (Nat.mul_le_mul_right K hcap)
  have hmul : z * E.card ≤ 12 * (N + 2) := by
    calc z * E.card ≤ z * (12 * K) := Nat.mul_le_mul_left _ hcard
         _ = 12 * (K * z) := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self (N + 2) z)
  calc N * E.card ^ 12 ≤ z ^ 12 * E.card ^ 12 := Nat.mul_le_mul_right _ hzpow.le
       _ = (z * E.card) ^ 12 := (mul_pow ..).symm
       _ ≤ _ := Nat.pow_le_pow_left hmul 12

theorem wheel_class (B N : ℕ) (hN : N % 6 = 0 ∨ N % 6 = 4) :
    ∃ a < wheelMod B, a.Coprime (wheelMod B) ∧
      ∀ p : ℕ, p ≤ N → Nat.ModEq (wheelMod B) p a →
        ∀ q ∈ smallPrimes B, ¬ q ∣ p + 2 ∧ ¬ q ∣ N - p := by
  classical
  have H := (admissible_iff N).mpr hN
  let r (q : ℕ) := if h : q.Prime then (H q h).choose else 0
  have hr {q : ℕ} (hq : q.Prime) : r q % q ≠ 0 ∧ (r q + 2) % q ≠ 0 ∧ r q % q ≠ N % q := by
    simpa [r, hq] using (H q hq).choose_spec.2
  have nz : ∀ q ∈ smallPrimes B, id q ≠ 0 := fun _ hq => (mem_filter.mp hq).2.ne_zero
  have pair : Set.Pairwise (smallPrimes B : Set ℕ) (fun p q => (id p).Coprime (id q)) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr hpq
  let a := Nat.chineseRemainderOfFinset r id (smallPrimes B) nz pair
  refine ⟨a.val, Nat.chineseRemainderOfFinset_lt_prod r id nz pair, ?_, ?_⟩
  · apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    have prime := (mem_filter.mp hq).2
    apply Nat.Coprime.symm
    apply prime.coprime_iff_not_dvd.mpr
    intro hd
    exact (hr prime).1 ((a.property q hq).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd) :
      Nat.ModEq q (r q) 0)
  · intro p hp hpa q hq
    have hpr : Nat.ModEq q p (r q) :=
      (hpa.of_dvd (Finset.dvd_prod_of_mem id hq)).trans (a.property q hq)
    have Hq := hr (mem_filter.mp hq).2
    constructor
    · intro hd
      exact Hq.2.1 (((hpr.add_right 2).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)) :
        Nat.ModEq q (r q + 2) 0)
    · intro hd
      exact Hq.2.2 (hpr.symm.trans ((Nat.modEq_iff_dvd' hp).mpr hd))

private def apPrimes (q a L U : ℕ) : Finset ℕ :=
  (Ioc L U).filter (fun p => p.Prime ∧ Nat.ModEq q p a)

private noncomputable def thetaAP (q a X : ℕ) : ℝ :=
  ∑ p ∈ apPrimes q a 0 X, Real.log p

private theorem thetaAP_dyadic (q a X : ℕ) :
    thetaAP q a (2 * X) = thetaAP q a X + ∑ p ∈ apPrimes q a X (2 * X), Real.log p := by
  have hsplit : apPrimes q a 0 (2 * X) = apPrimes q a 0 X ∪ apPrimes q a X (2 * X) := by
    ext p
    simp only [apPrimes, mem_union, mem_filter, mem_Ioc]
    grind
  have hd : Disjoint (apPrimes q a 0 X) (apPrimes q a X (2 * X)) := by
    apply Finset.disjoint_left.mpr
    intro p hl hr
    exact (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp hl).1).2) (mem_Ioc.mp (mem_filter.mp hr).1).1
  simp only [thetaAP, hsplit, sum_union hd]

private theorem eventual_dyadic_mass (q a : ℕ) [NeZero q] (ha : a.Coprime q) :
    ∀ᶠ X : ℕ in atTop, (X : ℝ) ≤ 4 * q.totient *
      (∑ p ∈ apPrimes q a X (2 * X), Real.log p) := by
  have hlim : Tendsto (fun k : ℕ => thetaAP q a k / k) atTop (𝓝 ((q.totient : ℝ)⁻¹)) := by
    simpa [Function.comp_def, thetaAP, apPrimes] using
      (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop ha).comp tendsto_natCast_atTop_atTop
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  let m := (q.totient : ℝ)⁻¹
  have hm : 0 < m := inv_pos.mpr hφ
  have dlo := hlim.eventually (lt_mem_nhds (show 3 * m / 4 < m by linarith))
  have dhi := hlim.eventually (gt_mem_nhds (show m < 5 * m / 4 by linarith))
  obtain ⟨K, hK⟩ := eventually_atTop.mp (dlo.and dhi)
  filter_upwards [eventually_ge_atTop (max K 1)] with X hX
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have h2x : 0 < ((2 * X : ℕ) : ℝ) := by push_cast; linarith
  have low := (lt_div_iff₀ h2x).mp (hK (2 * X) (by omega)).1
  have high := (div_lt_iff₀ hx).mp (hK X (by omega)).2
  rw [thetaAP_dyadic] at low
  push_cast at low
  have hg : m * X ≤ 4 * (∑ p ∈ apPrimes q a X (2 * X), Real.log p) := by linarith
  have hh := mul_le_mul_of_nonneg_left hg hφ.le
  dsimp [m] at hh
  simpa only [← mul_assoc, mul_inv_cancel₀ hφ.ne', one_mul, mul_comm (q.totient : ℝ) 4] using hh

/-- For every fixed sieve bound the joint sifted set contains many actual primes,
    uniformly over all sufficiently large admissible targets. -/
theorem fixed_sieve_linear_lower (B : ℕ) :
    ∀ᶠ N : ℕ in atTop, (N % 6 = 0 ∨ N % 6 = 4) →
      (N : ℝ) ≤ 16 * (wheelMod B).totient * Real.log N * (fixedSifted B N).card := by
  classical
  let W := wheelMod B
  have hw : 0 < W := wheelMod_pos B
  let _ : NeZero W := ⟨hw.ne'⟩
  let classes := (range W).filter (fun a => a.Coprime W)
  have hall : ∀ᶠ X : ℕ in atTop, ∀ a ∈ classes, (X : ℝ) ≤ 4 * W.totient *
      (∑ p ∈ apPrimes W a X (2 * X), Real.log p) :=
    classes.eventually_all.mpr fun a ha => eventual_dyadic_mass W a (mem_filter.mp ha).2
  obtain ⟨K, hK⟩ := eventually_atTop.mp hall
  filter_upwards [eventually_ge_atTop (max (3 * K) 12)] with N hN hadm
  obtain ⟨a, ha, hc, hclass⟩ := wheel_class B N hadm
  let X := N / 3
  have hmass := hK X (by dsimp [X]; omega) a (mem_filter.mpr ⟨mem_range.mpr ha, hc⟩)
  have hsub : apPrimes W a X (2 * X) ⊆ fixedSifted B N := by
    intro p hp
    obtain ⟨hint, hprime, hmod⟩ := mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hint
    dsimp [X] at hlo hhi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hprime, hclass p (by omega) hmod⟩
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hsum : (∑ p ∈ apPrimes W a X (2 * X), Real.log p) ≤
      (fixedSifted B N).card * Real.log N := by
    calc
      _ ≤ ∑ _p ∈ apPrimes W a X (2 * X), Real.log N := by
        apply sum_le_sum
        intro p hp
        have hh := mem_Ioc.mp (mem_filter.mp hp).1
        dsimp [X] at hh
        exact Real.log_le_log (by exact_mod_cast (show 0 < p by omega))
          (by exact_mod_cast (show p ≤ N by omega))
      _ = (apPrimes W a X (2 * X)).card * Real.log N := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hlog
  have hNX : (N : ℝ) ≤ 4 * X := by exact_mod_cast (show N ≤ 4 * X by dsimp [X]; omega)
  have ht := hmass.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  change (N : ℝ) ≤ 16 * W.totient * Real.log N * (fixedSifted B N).card
  linarith

theorem fixed_sieve_log_cube (B : ℕ) :
    ∀ᶠ N : ℕ in atTop, (N % 6 = 0 ∨ N % 6 = 4) →
      (N : ℝ) / (Real.log N) ^ 3 ≤ (fixedSifted B N).card := by
  have hlarge := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (16 * ((wheelMod B).totient : ℝ) + 1)
  filter_upwards [fixed_sieve_linear_lower B, hlarge] with N hN hlog hadm
  change 16 * ((wheelMod B).totient : ℝ) + 1 ≤ Real.log N at hlog
  have hc : 0 ≤ ((wheelMod B).totient : ℝ) := by positivity
  have hpos : 0 < Real.log N := by linarith
  have hs : 16 * ((wheelMod B).totient : ℝ) ≤ (Real.log N)^2 := by
    nlinarith [mul_nonneg hpos.le (show 0 ≤ Real.log N - 1 by linarith)]
  apply (div_le_iff₀ (pow_pos hpos 3)).mpr
  calc
    _ ≤ _ := hN hadm
    _ ≤ (Real.log N)^2 * Real.log N * (fixedSifted B N).card := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hpos.le) (by positivity)
    _ = _ := by ring

/-- The sieve bound can grow monotonically with the target, without a prescribed rate. -/
theorem growing_sieve_log_cube :
    ∃ b : ℕ → ℕ, Monotone b ∧ Tendsto b atTop atTop ∧
      ∀ᶠ N : ℕ in atTop, (N % 6 = 0 ∨ N % 6 = 4) →
        (N : ℝ) / (Real.log N)^3 ≤ (fixedSifted (b N) N).card := by
  classical
  have hthreshold := fun B => eventually_atTop.mp (fixed_sieve_log_cube B)
  choose T hT using hthreshold
  let b (N : ℕ) := Nat.findGreatest (fun k => T k ≤ N) N
  refine ⟨b, ?_, ?_, ?_⟩
  · intro M N h
    exact Nat.findGreatest_mono (fun _ hk => hk.trans h) h
  · apply tendsto_atTop.mpr
    intro K
    filter_upwards [eventually_ge_atTop (max K (T K))] with N hN
    exact Nat.le_findGreatest (le_trans (le_max_left ..) hN) (le_trans (le_max_right ..) hN)
  · filter_upwards [eventually_ge_atTop (T 0)] with N hN
    exact hT (b N) N (Nat.findGreatest_spec (P := fun k => T k ≤ N) (Nat.zero_le N) hN)

end DoubleChen

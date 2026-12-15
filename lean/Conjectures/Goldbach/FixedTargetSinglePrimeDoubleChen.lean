import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
L-goldbach-fixed-target-single-prime-double-chen

The proposition Frozen reproduces the desk statement. This file proves reductions.
A uniform positive lower bound for leftBalance or bandPass remains open.
The single-prime test band, the sharp cost of separate linear weights and
the short-divisor multiplicity bound are finite results.

Background: wenan4, DoubleChenSurplus and DoubleChenCleanRough,
https://gist.github.com/wenan4/f180ef8cece99b59eddb858e07cefe4d
The square-divisor argument here counts the union of images of multiples.
The short-product estimate uses Mathlib's Finset.erdos_ko_rado.

For each prime p in the central interval, sift both p + 2 and N - p.
Use the two smallest prime factors with multiplicity to count failures.
Keep the intersection term, and account separately for squares.
-/

namespace JointChen

open Finset

def roughTwo (N m : ℕ) : Prop :=
  m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧
    N < q ^ (12 : ℕ) ∧ m = q * r

def sift (N m : ℕ) : Prop :=
  ∀ a : ℕ, a.Prime → a ∣ m → N < a ^ (12 : ℕ)

/-- A witness for at least three prime factors counted with multiplicity. -/
def triple (m : ℕ) : Prop :=
  ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a * b ∣ m ∧ a * b * b ≤ m

def primeSquare (m : ℕ) : Prop :=
  ∃ a : ℕ, a.Prime ∧ m = a ^ 2

theorem triple_size {a b m : ℕ} (hab : a ≤ b) (h : a * b * b ≤ m) :
    a ^ 3 ≤ m ∧ (a * b) ^ 3 ≤ m ^ 2 := by
  constructor
  · rw [pow_succ, pow_two]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left a hab) hab).trans h
  · calc
      (a * b) ^ 3 = a * (a ^ 2 * b ^ 3) := by ring
      _ ≤ b * (a ^ 2 * b ^ 3) := Nat.mul_le_mul_right _ hab
      _ = (a * b * b) ^ 2 := by ring
      _ ≤ m ^ 2 := Nat.pow_le_pow_left h _

private theorem split_dvd {a b q r : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hq : q.Prime) (hr : r.Prime) (hd : a * b ∣ q * r) :
    (a = q ∧ b = r) ∨ (a = r ∧ b = q) := by
  have ha' := ha.dvd_mul.mp (dvd_trans (dvd_mul_right a b) hd)
  rcases ha' with h | h
  · have he := (Nat.prime_dvd_prime_iff_eq ha hq).mp h
    subst a
    exact Or.inl ⟨rfl, (Nat.prime_dvd_prime_iff_eq hb hr).mp
      ((Nat.mul_dvd_mul_iff_left hq.pos).mp hd)⟩
  · have he := (Nat.prime_dvd_prime_iff_eq ha hr).mp h
    subst a
    rw [Nat.mul_comm q r] at hd
    exact Or.inr ⟨rfl, (Nat.prime_dvd_prime_iff_eq hb hq).mp
      ((Nat.mul_dvd_mul_iff_left hr.pos).mp hd)⟩

theorem roughTwo_iff {N m : ℕ} (hm : 2 ≤ m) (hpow : N < m ^ 12) :
    roughTwo N m ↔ sift N m ∧ ¬ triple m ∧ ¬ primeSquare m := by
  constructor
  · rintro (hp | ⟨q, r, hq, hr, hqr, hqN, rfl⟩)
    · refine ⟨?_, ?_, ?_⟩
      · intro a ha hd
        rwa [(Nat.prime_dvd_prime_iff_eq ha hp).mp hd]
      · rintro ⟨a, b, ha, hb, _, hd, _⟩
        have he := (Nat.prime_dvd_prime_iff_eq ha hp).mp
          (dvd_trans (dvd_mul_right a b) hd)
        subst a
        have hle := Nat.le_of_dvd hp.pos hd
        have hlt := Nat.mul_lt_mul_of_pos_left hb.one_lt hp.pos
        rw [Nat.mul_one] at hlt
        exact hlt.not_ge hle
      · rintro ⟨a, ha, he⟩
        have hd : a ∣ m := by rw [he, pow_two]; exact dvd_mul_right _ _
        have ham := (Nat.prime_dvd_prime_iff_eq ha hp).mp hd
        subst a
        have hlt := Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
        rw [Nat.mul_one] at hlt
        rw [pow_two] at he
        exact hlt.ne he
    · refine ⟨?_, ?_, ?_⟩
      · intro a ha hd
        rcases ha.dvd_mul.mp hd with h | h
        · rwa [(Nat.prime_dvd_prime_iff_eq ha hq).mp h]
        · rw [(Nat.prime_dvd_prime_iff_eq ha hr).mp h]
          exact hqN.trans_le (Nat.pow_le_pow_left hqr.le _)
      · rintro ⟨a, b, ha, hb, _, hd, hle⟩
        have he : a * b = q * r := by
          rcases split_dvd ha hb hq hr hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Nat.mul_comm _ _
        have hlt := Nat.mul_lt_mul_of_pos_left hb.one_lt (Nat.mul_pos ha.pos hb.pos)
        rw [Nat.mul_one, he] at hlt
        rw [he] at hle
        exact hlt.not_ge hle
      · rintro ⟨a, ha, he⟩
        rw [pow_two] at he
        rcases split_dvd ha ha hq hr (dvd_of_eq he.symm) with h | h <;> omega
  · rintro ⟨hs, ht, hsquare⟩
    by_cases hp : m.Prime
    · exact Or.inl hp
    let q := m.minFac
    let r := m / q
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have he : q * r = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
    have hqr : q ≤ r := Nat.minFac_le_div (by omega) hp
    have hr2 := hq.two_le.trans hqr
    have hr : r.Prime := by
      by_contra hc
      let b := r.minFac
      have hb : b.Prime := Nat.minFac_prime (by omega)
      have hd : b ∣ r := Nat.minFac_dvd r
      have hdm : b ∣ m := he ▸ dvd_trans hd (dvd_mul_left r q)
      have hqb : q ≤ b := Nat.minFac_le_of_dvd hb.two_le hdm
      apply ht
      refine ⟨q, b, hq, hb, hqb, ?_, ?_⟩
      · exact dvd_trans (Nat.mul_dvd_mul_left q hd) (dvd_of_eq he)
      · rw [Nat.mul_assoc, ← pow_two]
        exact (Nat.mul_le_mul_left q (Nat.minFac_sq_le_self (by omega : 0 < r) hc)).trans_eq he
    have hne : q ≠ r := by
      intro h
      exact hsquare ⟨q, hq, by rw [pow_two]; exact he.symm.trans (congrArg (q * ·) h.symm)⟩
    exact Or.inr ⟨q, r, hq, hr, lt_of_le_of_ne hqr hne,
      hs q hq (Nat.minFac_dvd _), he.symm⟩

private theorem big_power {N m : ℕ} (hm : 4 ≤ m) (hN : N ≤ 3*m+2) :
    N < m ^ 12 := by
  have h : 4*m ≤ m^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right m hm
  exact lt_of_lt_of_le (by omega : N < m^2)
    (Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 2 ≤ 12))

noncomputable section

open scoped Classical

def base (N : ℕ) : Finset ℕ :=
  (Icc (N / 3) (2 * N / 3)).filter (fun p =>
    p.Prime ∧ sift N (p + 2) ∧ sift N (N - p))

def leftBad (N : ℕ) := (base N).filter (fun p => triple (p + 2))
def rightBad (N : ℕ) := (base N).filter (fun p => triple (N - p))
def bothBad (N : ℕ) := leftBad N ∩ rightBad N
def survivors (N : ℕ) := base N \ (leftBad N ∪ rightBad N)
def squares (N : ℕ) := (survivors N).filter (fun p =>
    primeSquare (p + 2) ∨ primeSquare (N - p))

def good (N : ℕ) : Finset ℕ :=
  (Icc (N / 3) (2 * N / 3)).filter (fun p =>
    p.Prime ∧ roughTwo N (p + 2) ∧ roughTwo N (N - p))

theorem good_eq {N : ℕ} (hN : 12 ≤ N) :
    good N = survivors N \ squares N := by
  ext p
  have hs : p ∈ survivors N ↔
      (p ∈ base N ∧ ¬triple (p+2) ∧ ¬triple (N-p)) := by
    simp only [survivors, leftBad, rightBad, mem_sdiff, mem_union, mem_filter]
    tauto
  rw [good, mem_filter, mem_sdiff, squares, mem_filter, hs]
  simp only [base, mem_filter, mem_Icc]
  by_cases hp : N / 3 ≤ p ∧ p ≤ 2*N / 3
  · rw [roughTwo_iff (by omega : 2 ≤ p + 2)
        (big_power (by omega) (by omega)),
        roughTwo_iff (by omega : 2 ≤ N - p)
        (big_power (by omega) (by omega))]
    tauto
  · tauto

theorem square_bound {N : ℕ} (hN : 12 ≤ N) :
    (squares N).card ≤ 2 * N.sqrt := by
  let roots := Icc 1 N.sqrt
  let A := roots.image (fun a => a^2 - 2)
  let B := roots.image (fun a => N - a^2)
  have hs : squares N ⊆ A ∪ B := by
    intro p hp
    obtain ⟨hm, he⟩ := mem_filter.mp hp
    have hb : p ∈ base N := (mem_sdiff.mp hm).1
    have hi := mem_Icc.mp (mem_filter.mp hb).1
    rcases he with ⟨a, ha, h⟩ | ⟨a, ha, h⟩
    · apply mem_union.mpr
      exact Or.inl (mem_image.mpr ⟨a, mem_Icc.mpr
        ⟨ha.pos, Nat.le_sqrt'.mpr (by omega)⟩, by omega⟩)
    · apply mem_union.mpr
      exact Or.inr (mem_image.mpr ⟨a, mem_Icc.mpr
        ⟨ha.pos, Nat.le_sqrt'.mpr (by omega)⟩, by omega⟩)
  calc
    _ ≤ (A ∪ B).card := card_le_card hs
    _ ≤ A.card + B.card := card_union_le _ _
    _ ≤ roots.card + roots.card := Nat.add_le_add card_image_le card_image_le
    _ = _ := by simp [roots, Nat.card_Icc, two_mul]

theorem count_identity {N : ℕ} (hN : 12 ≤ N) :
    (base N).card + (bothBad N).card =
    (good N).card + (squares N).card + (leftBad N).card + (rightBad N).card := by
  have hu : leftBad N ∪ rightBad N ⊆ base N :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hs : squares N ⊆ survivors N := filter_subset _ _
  have h₁ := card_sdiff_add_card_eq_card hu
  have h₂ := card_sdiff_add_card_eq_card hs
  have h₃ := card_union_add_card_inter (leftBad N) (rightBad N)
  rw [good_eq hN, h₂, bothBad, survivors]
  omega

/-- Inclusion-exclusion before removing prime squares. -/
def net (N : ℕ) : ℝ :=
  ((base N).card : ℝ) + (bothBad N).card - (leftBad N).card - (rightBad N).card

theorem net_exact {N : ℕ} (hN : 12 ≤ N) :
    net N = ((good N).card : ℝ) + (squares N).card := by
  have h := congrArg (fun t : ℕ => (t : ℝ)) (count_identity hN)
  simp only [Nat.cast_add] at h
  unfold net
  linarith

def lower (f : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 12 ≤ N₀ ∧
    ∀ N : ℕ, N₀ ≤ N → (N % 6 = 0 ∨ N % 6 = 4) →
      c * (N : ℝ) / (Real.log (N : ℝ)) ^ 3 ≤ f N

open Filter

theorem square_cost {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop,
      ((squares N).card : ℝ) ≤ (c/2) * (N : ℝ) / Real.log (N : ℝ) ^ 3 := by
  have h := (isLittleO_log_rpow_rpow_atTop 3
    (show (0 : ℝ) < 1/2 by norm_num)).bound (show 0 < c/4 by positivity)
  filter_upwards [eventually_ge_atTop 12, tendsto_natCast_atTop_atTop.eventually h] with N hN ht
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  change ‖Real.log (N : ℝ) ^ (3 : ℝ)‖ ≤ c/4 * ‖(N : ℝ) ^ (1/2 : ℝ)‖ at ht
  rw [Real.rpow_ofNat, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (pow_pos hl 3).le,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at ht
  have hs : ((squares N).card : ℝ) ≤ 2 * (N.sqrt : ℝ) := by
    exact_mod_cast square_bound hN
  have hu := hs.trans (mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt
    (show (0 : ℝ) ≤ 2 by norm_num))
  apply (le_div_iff₀ (pow_pos hl 3)).mpr
  calc
    _ ≤ (2 * Real.sqrt (N : ℝ)) * (c/4 * Real.sqrt (N : ℝ)) :=
      mul_le_mul hu ht (pow_pos hl _).le (by positivity)
    _ = c/2 * (Real.sqrt (N : ℝ)) ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt hn.le]

theorem lower_iff : lower (fun N => ((good N).card : ℝ)) ↔ lower net := by
  constructor
  · rintro ⟨c, hc, K, hK, H⟩
    refine ⟨c, hc, K, hK, ?_⟩
    intro N hN ha
    rw [net_exact (hK.trans hN)]
    exact le_add_of_le_of_nonneg (H N hN ha) (Nat.cast_nonneg _)
  · rintro ⟨c, hc, K, hK, H⟩
    obtain ⟨M, hM⟩ := eventually_atTop.mp (square_cost hc)
    refine ⟨c/2, by positivity, max K M, hK.trans (le_max_left _ _), ?_⟩
    intro N hN ha
    have hm := hM N ((le_max_right _ _).trans hN)
    have hk : K ≤ N := (le_max_left _ _).trans hN
    have h := H N hk ha
    rw [net_exact (hK.trans hk)] at h
    have he : c * (N : ℝ) / Real.log (N : ℝ) ^ 3 =
        2 * (c/2 * (N : ℝ) / Real.log (N : ℝ) ^ 3) := by ring
    rw [he] at h
    linarith only [hm, h]

/-- The exact target of the desk, used as a proposition in the reductions. -/
def Frozen : Prop := (by
  classical
  exact
    let roughTwo : ℕ → ℕ → Prop := fun N m =>
      m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧
        N < q ^ (12 : ℕ) ∧ m = q * r
    let good : ℕ → ℕ := fun N =>
      ((Finset.Icc (N / 3) (2 * N / 3)).filter (fun p : ℕ =>
        p.Prime ∧ roughTwo N (p + 2) ∧ roughTwo N (N - p))).card
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 12 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → (N % 6 = 0 ∨ N % 6 = 4) →
        c * (N : ℝ) / (Real.log (N : ℝ)) ^ 3 ≤ (good N : ℝ))

theorem frozen_iff_net : Frozen ↔ lower net := by
  rw [← lower_iff]
  unfold Frozen lower
  dsimp only
  refine exists_congr fun c => and_congr_right fun _ =>
    exists_congr fun K => and_congr_right fun _ => forall_congr' fun N =>
      forall_congr' fun _ => forall_congr' fun _ => ?_
  apply iff_of_eq
  congr 3
  ext p
  unfold good
  rw [mem_filter, mem_filter]
  exact Iff.rfl

def locallyAdmissible (N : ℕ) : Prop :=
  ∀ l : ℕ, l.Prime → ∃ t : ℕ, t ≤ N ∧ ¬ l ∣ t ∧ ¬ l ∣ t + 2 ∧ ¬ l ∣ N - t

theorem local_iff {N : ℕ} (hN : 2 ≤ N) :
    locallyAdmissible N ↔ N % 6 = 0 ∨ N % 6 = 4 := by
  constructor
  · intro h
    obtain ⟨u, hu, hu₁, _, hu₂⟩ := h 2 Nat.prime_two
    obtain ⟨v, hv, hv₁, hv₂, hv₃⟩ := h 3 Nat.prime_three
    omega
  · intro h l hl
    by_cases h₂ : l = 2
    · subst l
      exact ⟨1, by omega, by decide, by decide, by omega⟩
    by_cases h₃ : l = 3
    · subst l
      exact ⟨2, hN, by decide, by decide, by omega⟩
    have h₄ : l ≠ 4 := by intro he; rw [he] at hl; exact (by decide : ¬ Nat.Prime 4) hl
    have h₅ : 5 ≤ l := by have := hl.two_le; omega
    have small : ∀ t : ℕ, 0 < t → t ≤ 4 → ¬ l ∣ t := by
      intro t ht hu hd
      have := Nat.le_of_dvd ht hd
      omega
    by_cases hd : l ∣ N - 1
    · refine ⟨2, hN, small 2 (by decide) (by decide), small 4 (by decide) (by decide), ?_⟩
      intro he
      have hone := Nat.dvd_sub hd he
      rw [show N - 1 - (N - 2) = 1 by omega] at hone
      exact hl.not_dvd_one hone
    · exact ⟨1, by omega, hl.not_dvd_one, small 3 (by decide) (by decide), hd⟩

theorem empty_outside {N : ℕ} (hN : 3^12 ≤ N)
    (hn : ¬ (N % 6 = 0 ∨ N % 6 = 4)) : good N = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  rw [good_eq (by omega : 12 ≤ N)] at hp
  have hb : p ∈ base N := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
  obtain ⟨hi, hp', hl, hr⟩ := mem_filter.mp hb
  obtain ⟨hp₁, hp₂⟩ := mem_Icc.mp hi
  have h : ∀ l : ℕ, l.Prime → l ≤ 3 → ¬ l ∣ p ∧ ¬ l ∣ p+2 ∧ ¬ l ∣ N-p := by
    intro l hpr hle
    have hd : l^12 ≤ N := (Nat.pow_le_pow_left hle 12).trans hN
    refine ⟨fun hdiv => ?_, fun hdiv => hd.not_gt (hl l hpr hdiv),
      fun hdiv => hd.not_gt (hr l hpr hdiv)⟩
    have := (Nat.prime_dvd_prime_iff_eq hpr hp').mp hdiv
    omega
  obtain ⟨h₂, _, h₂'⟩ := h 2 Nat.prime_two (by decide)
  obtain ⟨h₃, h₃', h₃''⟩ := h 3 Nat.prime_three (by decide)
  have he : N % 2 = 0 := by omega
  have hp3 : p % 3 = 2 := by omega
  have ht : N % 3 ≠ 2 := by omega
  omega

def pairs (N : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 2 N ×ˢ Icc 2 N).filter (fun z =>
    z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ N < z.1^12 ∧ z.1 * z.2 * z.2 ≤ N)

def label (m : ℕ) := (m.minFac, (m / m.minFac).minFac)

/-- Ordering the remaining cofactor makes the pair of prime divisors unique. -/
def row (z : ℕ × ℕ) (m : ℕ) : Prop :=
  ∃ t : ℕ, z.2 ≤ t ∧ z.2 ≤ t.minFac ∧ m = z.1 * (z.2 * t)

private theorem minFac_prod {a t : ℕ} (ha : a.Prime) (h : a ≤ t.minFac) :
    (a * t).minFac = a := by
  have hu := Nat.minFac_le_of_dvd ha.two_le (dvd_mul_right a t)
  have hp : (a * t).minFac.Prime := Nat.minFac_prime (by
    intro he
    exact ha.not_dvd_one (he ▸ dvd_mul_right a t))
  apply Nat.le_antisymm hu
  rcases hp.dvd_mul.mp (Nat.minFac_dvd _) with hd | hd
  · exact (Nat.prime_dvd_prime_iff_eq hp ha |>.mp hd).symm.le
  · exact h.trans (Nat.minFac_le_of_dvd hp.two_le hd)

theorem row_label {N m : ℕ} {z : ℕ × ℕ} (hz : z ∈ pairs N) (h : row z m) :
    triple m ∧ label m = z := by
  obtain ⟨a,b⟩ := z
  obtain ⟨ha, hb, hab, _, _⟩ := (mem_filter.mp hz).2
  obtain ⟨t, hbt, ht, rfl⟩ := h
  change a.Prime at ha
  change b.Prime at hb
  change a ≤ b at hab
  change b ≤ t at hbt
  change b ≤ t.minFac at ht
  constructor
  · refine ⟨a, b, ha, hb, hab, ?_, ?_⟩
    · exact ⟨t, (Nat.mul_assoc a b t).symm⟩
    · exact (Nat.mul_le_mul_left (a*b) hbt).trans_eq (Nat.mul_assoc a b t)
  · have hb' := minFac_prod hb ht
    have ha' := minFac_prod ha (hab.trans_eq hb'.symm)
    change label (a * (b * t)) = (a, b)
    rw [label, ha', Nat.mul_div_cancel_left _ ha.pos, hb']

theorem triple_row {N m : ℕ} (hm : 2 ≤ m) (hmN : m ≤ N) (hs : sift N m)
    (ht : triple m) : label m ∈ pairs N ∧ row (label m) m := by
  let a := m.minFac
  let r := m / a
  let b := r.minFac
  let t := r / b
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have har : a * r = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hnp : ¬ m.Prime := by
    intro hp
    exact (roughTwo_iff hm (pow_pos (by omega : 0 < m) 12)).mp
      (Or.inl hp) |>.2.1 ht
  have har' : a ≤ r := Nat.minFac_le_div (by omega) hnp
  have hr := ha.two_le.trans har'
  have hb : b.Prime := Nat.minFac_prime (by omega)
  have hd : b ∣ m := dvd_trans (Nat.minFac_dvd r)
    (dvd_trans (dvd_mul_left r a) (dvd_of_eq har))
  have hab : a ≤ b := Nat.minFac_le_of_dvd hb.two_le hd
  have hnr : ¬ r.Prime := by
    intro hpr
    obtain ⟨x,y,hx,hy,_,hxy,hsize⟩ := ht
    have de : x * y ∣ a * r := by rwa [har]
    have eq : x * y = a * r := by
      rcases split_dvd hx hy ha hpr de with he | he
      · rw [he.1, he.2]
      · rw [he.1, he.2, Nat.mul_comm]
    have hlt := Nat.mul_lt_mul_of_pos_left hy.one_lt (Nat.mul_pos hx.pos hy.pos)
    rw [Nat.mul_one, eq, har] at hlt
    rw [eq, har] at hsize
    exact hlt.not_ge hsize
  have hbt : b ≤ t := Nat.minFac_le_div (by omega) hnr
  have he : b * t = r := Nat.mul_div_cancel' (Nat.minFac_dvd r)
  have ht2 := hb.two_le.trans hbt
  have hbt' : b ≤ t.minFac := by
    apply Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : t ≠ 1)).two_le
    exact dvd_trans (Nat.minFac_dvd t) (dvd_trans (dvd_mul_left t b) (dvd_of_eq he))
  have hbN := (Nat.le_of_dvd (by omega : 0 < m) hd).trans hmN
  have hsize : a*b*b ≤ N := by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left a ((Nat.mul_le_mul_left b hbt).trans_eq he)).trans
      (har.le.trans hmN)
  change (a,b) ∈ pairs N ∧ row (a,b) m
  refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨ha.two_le, hab.trans hbN⟩,
      mem_Icc.mpr ⟨hb.two_le, hbN⟩⟩, ha, hb, hab, hs a ha (Nat.minFac_dvd m), hsize⟩,
    t, hbt, hbt', ?_⟩
  exact har.symm.trans (congrArg (a * ·) he.symm)

def rows (N : ℕ) (f : ℕ → ℕ) (z : ℕ × ℕ) : Finset ℕ :=
  (base N).filter (fun p => row z (f p))

def left (p : ℕ) := p + 2
def right (N p : ℕ) := N - p

theorem base_ranges {N p : ℕ} (hN : 12 ≤ N) (hp : p ∈ base N) :
    (2 ≤ left p ∧ left p ≤ N ∧ sift N (left p)) ∧
    (2 ≤ right N p ∧ right N p ≤ N ∧ sift N (right N p)) := by
  obtain ⟨hi, _, hl, hr⟩ := mem_filter.mp hp
  obtain ⟨h₁, h₂⟩ := mem_Icc.mp hi
  unfold left right
  exact ⟨⟨by omega, by omega, hl⟩, by omega, by omega, hr⟩

theorem row_fiber {N : ℕ} {f : ℕ → ℕ} {z : ℕ × ℕ} (hz : z ∈ pairs N)
    (hf : ∀ p ∈ base N, 2 ≤ f p ∧ f p ≤ N ∧ sift N (f p)) :
    ((base N).filter (fun p => triple (f p))).filter (fun p => label (f p) = z) =
      rows N f z := by
  ext p
  simp only [rows, mem_filter]
  constructor
  · rintro ⟨⟨hp, ht⟩, rfl⟩
    obtain ⟨h₁, h₂, hs⟩ := hf p hp
    exact ⟨hp, (triple_row h₁ h₂ hs ht).2⟩
  · rintro ⟨hp, hm⟩
    obtain ⟨ht, he⟩ := row_label hz hm
    exact ⟨⟨hp, ht⟩, he⟩

theorem side_sum {N : ℕ} {f : ℕ → ℕ}
    (hf : ∀ p ∈ base N, 2 ≤ f p ∧ f p ≤ N ∧ sift N (f p)) :
    ((base N).filter (fun p => triple (f p))).card =
      ∑ z ∈ pairs N, (rows N f z).card := by
  have H : ∀ p ∈ (base N).filter (fun p => triple (f p)), label (f p) ∈ pairs N := by
    intro p hp
    obtain ⟨hb, ht⟩ := mem_filter.mp hp
    obtain ⟨h₁, h₂, hs⟩ := hf p hb
    exact (triple_row h₁ h₂ hs ht).1
  rw [card_eq_sum_card_fiberwise (f := fun p => label (f p)) (t := pairs N) H]
  exact sum_congr rfl fun _ hz => congrArg Finset.card (row_fiber hz hf)

def compatible (N : ℕ) (z w : ℕ × ℕ) : Prop :=
  Nat.gcd (z.1 * z.2) (w.1 * w.2) ∣ N + 2

def jointPairs (N : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (pairs N ×ˢ pairs N).filter (fun u => compatible N u.1 u.2)

theorem row_dvd {z : ℕ × ℕ} {m : ℕ} (h : row z m) : z.1 * z.2 ∣ m := by
  obtain ⟨t, _, _, ht⟩ := h
  exact ⟨t, ht.trans (Nat.mul_assoc _ _ _).symm⟩

theorem row_compatible {N p : ℕ} {z w : ℕ × ℕ} (hp : p ≤ N)
    (hl : row z (p + 2)) (hr : row w (N - p)) : compatible N z w := by
  unfold compatible
  rw [show N + 2 = (p + 2) + (N - p) by omega]
  exact Nat.dvd_add (dvd_trans (Nat.gcd_dvd_left _ _) (row_dvd hl))
    (dvd_trans (Nat.gcd_dvd_right _ _) (row_dvd hr))

def joint (N : ℕ) (u : (ℕ × ℕ) × (ℕ × ℕ)) :=
  rows N left u.1 ∩ rows N (right N) u.2

def key (N p : ℕ) := (label (left p), label (right N p))

theorem key_mem {N : ℕ} (hN : 12 ≤ N) :
    ∀ p ∈ bothBad N, key N p ∈ jointPairs N := by
    intro p hp
    obtain ⟨hl, hr⟩ := mem_inter.mp hp
    obtain ⟨hb, hlt⟩ := mem_filter.mp hl
    have hrt := (mem_filter.mp hr).2
    obtain ⟨⟨hl₁, hl₂, hls⟩, ⟨hr₁, hr₂, hrs⟩⟩ := base_ranges hN hb
    obtain ⟨hz, hz'⟩ := triple_row hl₁ hl₂ hls hlt
    obtain ⟨hw, hw'⟩ := triple_row hr₁ hr₂ hrs hrt
    have hle : p ≤ N := by unfold left at hl₂; omega
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hz, hw⟩, row_compatible hle hz' hw'⟩

theorem joint_sum_restrict {N : ℕ} (hN : 12 ≤ N)
    {T : Finset ((ℕ × ℕ) × (ℕ × ℕ))} (hT : T ⊆ jointPairs N) :
    ((bothBad N).filter (fun p => key N p ∈ T)).card = ∑ u ∈ T, (joint N u).card := by
  rw [← sum_card_fiberwise_eq_card_filter (bothBad N) T (key N)]
  refine sum_congr rfl fun u h => congrArg Finset.card ?_
  have hu := hT h
  obtain ⟨hz, hw⟩ := mem_product.mp (mem_filter.mp hu).1
  have el := row_fiber hz (f := left) (fun p hp => (base_ranges hN hp).1)
  have er := row_fiber hw (f := right N) (fun p hp => (base_ranges hN hp).2)
  rw [joint, ← el, ← er]
  ext p
  rw [Finset.mem_filter, bothBad, Finset.mem_inter, Finset.mem_inter]
  constructor
  · rintro ⟨⟨hl, hr⟩, he⟩
    exact ⟨Finset.mem_filter.mpr ⟨hl, congrArg Prod.fst he⟩,
      Finset.mem_filter.mpr ⟨hr, congrArg Prod.snd he⟩⟩
  · rintro ⟨h₁,h₂⟩
    obtain ⟨hl, he⟩ := Finset.mem_filter.mp h₁
    obtain ⟨hr, he'⟩ := Finset.mem_filter.mp h₂
    exact ⟨⟨hl, hr⟩, Prod.ext he he'⟩

theorem joint_sum {N : ℕ} (hN : 12 ≤ N) :
    (bothBad N).card = ∑ u ∈ jointPairs N, (joint N u).card := by
  rw [← joint_sum_restrict hN (Finset.Subset.refl _),
    Finset.filter_true_of_mem (key_mem hN)]

def signedSum (N : ℕ) : ℝ :=
  ((base N).card : ℝ) + ((∑ u ∈ jointPairs N, (joint N u).card : ℕ) : ℝ)
    - ((∑ z ∈ pairs N, (rows N left z).card : ℕ) : ℝ)
    - ((∑ z ∈ pairs N, (rows N (right N) z).card : ℕ) : ℝ)

theorem signed_eq_net {N : ℕ} (hN : 12 ≤ N) : signedSum N = net N := by
  have hl : (leftBad N).card = ∑ z ∈ pairs N, (rows N left z).card :=
    side_sum fun p hp => (base_ranges hN hp).1
  have hr : (rightBad N).card = ∑ z ∈ pairs N, (rows N (right N) z).card :=
    side_sum fun p hp => (base_ranges hN hp).2
  rw [signedSum, net, hl, hr, joint_sum hN]

theorem frozen_iff_signedSum : Frozen ↔ lower signedSum := by
  rw [frozen_iff_net]
  constructor
  · rintro ⟨c, hc, K, hK, h⟩
    refine ⟨c, hc, K, hK, fun N hN ha => ?_⟩
    rw [signed_eq_net (hK.trans hN)]
    exact h N hN ha
  · rintro ⟨c, hc, K, hK, h⟩
    refine ⟨c, hc, K, hK, fun N hN ha => ?_⟩
    rw [← signed_eq_net (hK.trans hN)]
    exact h N hN ha

/- A common prime divisor divides N + 2. The counting argument uses the
large-prime-divisor method from ChenCoprimeShiftProducts with a different
shift and a direct bound on the complementary factor. -/
def sharedFactors (N : ℕ) :=
  (N + 2).primeFactors.filter (fun q => N < q ^ 12)

theorem shared_card (N : ℕ) : (sharedFactors N).card ≤ 12 := by
  let F := sharedFactors N
  by_contra! h
  have hn : F.Nonempty := card_pos.mp (by omega : 0 < (sharedFactors N).card)
  let q := F.min' hn
  have hq : q ∈ sharedFactors N := F.min'_mem hn
  obtain ⟨hd, hqN⟩ := mem_filter.mp hq
  have hq2 := (Nat.mem_primeFactors.mp hd).1.two_le
  have hp : N+2 < q^13 := by
    rw [show 13 = 12 + 1 by decide, pow_succ]
    have h₁ := Nat.mul_le_mul_left (q^12) hq2
    have h₂ : 2 ≤ q^12 := by
      exact hq2.trans (Nat.le_self_pow (by decide) q)
    omega
  have hdv : (∏ d ∈ F, d) ∣ N+2 := by
    exact dvd_trans (prod_dvd_prod_of_subset F (N+2).primeFactors id
      (Finset.filter_subset ..)) (Nat.prod_primeFactors_dvd _)
  apply hp.not_ge
  calc
    q ^ 13 ≤ q ^ F.card := Nat.pow_le_pow_right (by omega : 0 < q) h
    _ = ∏ _ ∈ F, q := by simp
    _ ≤ ∏ d ∈ F, d := Finset.prod_le_prod fun d hd' => F.min'_le d hd'
    _ ≤ _ := Nat.le_of_dvd (by omega) hdv

def common (N : ℕ) :=
  (base N).filter (fun p => ¬ Nat.Coprime (p + 2) (N - p))

theorem common_bound {N : ℕ} (hN : 12 ≤ N) :
    ((common N).card : ℝ) ≤ 12 * (N : ℝ) ^ (11/12 : ℝ) := by
  let X := (N : ℝ) ^ (11/12 : ℝ)
  let D := sharedFactors N ×ˢ Icc 1 ⌊X⌋₊
  have hn : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have sub : common N ⊆ D.image (fun z => z.1 * z.2 - 2) := by
    intro p hp
    obtain ⟨hb,hc⟩ := mem_filter.mp hp
    obtain ⟨_, hle, hs⟩ := (base_ranges hN hb).1
    change p+2 ≤ N at hle
    let d := (Nat.gcd (p+2) (N-p)).minFac
    have hd : d.Prime := Nat.minFac_prime hc
    have h₁ : d ∣ p+2 := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have h₂ : d ∣ N-p := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    have h₃ : d ∣ N+2 := by
      rw [show N+2 = p+2+(N-p) by omega]
      exact Nat.dvd_add h₁ h₂
    have hpow := hs d hd h₁
    have hdF : d ∈ sharedFactors N :=
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hd,h₃,by omega⟩, hpow⟩
    obtain ⟨u,hu⟩ := h₁
    have hu1 : 1 ≤ u := by
      by_contra! h
      rw [show u = 0 by omega, Nat.mul_zero] at hu
      omega
    have huX : (u : ℝ) ≤ X := by
      have hd0 : (N : ℝ)^(1/12 : ℝ) ≤ d := by
        apply le_of_pow_le_pow_left₀ (by decide : (12 : ℕ) ≠ 0) (Nat.cast_nonneg d)
        rw [← Real.rpow_mul_natCast hn.le]
        norm_num
        exact_mod_cast hpow.le
      apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hn (1/12 : ℝ))).mp
      calc
        _ ≤ (d : ℝ) * (u : ℝ) := mul_le_mul_of_nonneg_right hd0 (Nat.cast_nonneg _)
        _ ≤ (N : ℝ) := by exact_mod_cast (hu.symm.le.trans hle)
        _ = _ := by dsimp [X]; rw [← Real.rpow_add hn]; norm_num
    exact mem_image.mpr ⟨(d,u),mem_product.mpr ⟨hdF,mem_Icc.mpr ⟨hu1,Nat.le_floor huX⟩⟩,
      by change d*u-2=p; omega⟩
  have hh : (common N).card ≤ 12 * ⌊X⌋₊ := by
    refine (card_le_card sub).trans (card_image_le.trans ?_)
    rw [show D = _ by rfl, card_product, Nat.card_Icc]
    simpa using Nat.mul_le_mul_right ⌊X⌋₊ (shared_card N)
  have hr : ((common N).card : ℝ) ≤ 12 * (⌊X⌋₊ : ℝ) := by exact_mod_cast hh
  exact hr.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ X))
    (by norm_num))

def moduliCoprime (u : (ℕ × ℕ) × (ℕ × ℕ)) :=
  Nat.Coprime (u.1.1 * u.1.2) (u.2.1 * u.2.2)

def cleanPairs (N : ℕ) := (jointPairs N).filter moduliCoprime

theorem progression {p N d e : ℕ} (hp : p ≤ N) (hc : d.Coprime e) :
    d ∣ p+2 ∧ e ∣ N-p ↔
      Nat.ModEq (d * e) (p+2) (Nat.chineseRemainder hc 0 (N+2)).val := by
  have h : Nat.ModEq e (p+2) (N+2) ↔ e ∣ N-p := by
    rw [Nat.modEq_iff_dvd' (by omega : p+2 ≤ N+2),
      show N+2-(p+2) = N-p by omega]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact Nat.chineseRemainder_modEq_unique hc (Nat.modEq_zero_iff_dvd.mpr h₁) (h.mpr h₂)
  · intro he
    have ht := (Nat.chineseRemainder hc 0 (N+2)).property
    exact ⟨Nat.modEq_zero_iff_dvd.mp ((he.of_dvd (dvd_mul_right d e)).trans ht.1),
      h.mp ((he.of_dvd (dvd_mul_left e d)).trans ht.2)⟩

def removed (N : ℕ) := (bothBad N).filter (fun p => key N p ∉ cleanPairs N)

theorem removed_subset {N : ℕ} (hN : 12 ≤ N) : removed N ⊆ common N := by
  intro p hp
  obtain ⟨hh, hnot⟩ := mem_filter.mp hp
  obtain ⟨hl, hr⟩ := mem_inter.mp hh
  obtain ⟨hb, hlt⟩ := mem_filter.mp hl
  have hrt := (mem_filter.mp hr).2
  obtain ⟨⟨hl₁,hl₂,hls⟩, ⟨hr₁,hr₂,hrs⟩⟩ := base_ranges hN hb
  have hdl := row_dvd (triple_row hl₁ hl₂ hls hlt).2
  have hdr := row_dvd (triple_row hr₁ hr₂ hrs hrt).2
  apply mem_filter.mpr
  refine ⟨hb, fun hc => hnot ?_⟩
  exact mem_filter.mpr ⟨key_mem hN p hh, Nat.Coprime.coprime_dvd_right hdr
    (Nat.Coprime.coprime_dvd_left hdl hc)⟩

def cleanSum (N : ℕ) : ℝ :=
  ((base N).card : ℝ) + ((∑ u ∈ cleanPairs N, (joint N u).card : ℕ) : ℝ)
    - ((∑ z ∈ pairs N, (rows N left z).card : ℕ) : ℝ)
    - ((∑ z ∈ pairs N, (rows N (right N) z).card : ℕ) : ℝ)

theorem clean_exact {N : ℕ} (hN : 12 ≤ N) :
    signedSum N = cleanSum N + (removed N).card := by
  have ha : (∑ u ∈ cleanPairs N, (joint N u).card) + (removed N).card =
      (∑ u ∈ jointPairs N, (joint N u).card) := by
    rw [← joint_sum hN, ← joint_sum_restrict hN (show cleanPairs N ⊆ jointPairs N from
      filter_subset _ _)]
    exact card_filter_add_card_filter_not (s := bothBad N) (fun p => key N p ∈ cleanPairs N)
  rw [signedSum, cleanSum, ← ha, Nat.cast_add]
  ring

theorem clean_bounds {N : ℕ} (hN : 12 ≤ N) :
    ((good N).card : ℝ) - 12 * (N : ℝ)^(11/12 : ℝ) ≤ cleanSum N ∧
    cleanSum N ≤ ((good N).card : ℝ) + 2 * (N.sqrt : ℝ) := by
  have he := clean_exact hN
  rw [signed_eq_net hN, net_exact hN] at he
  have hr : ((removed N).card : ℝ) ≤ 12 * (N : ℝ)^(11/12 : ℝ) :=
    (Nat.cast_le.mpr (card_le_card (removed_subset hN))).trans (common_bound hN)
  have hs : ((squares N).card : ℝ) ≤ 2 * (N.sqrt : ℝ) := by exact_mod_cast square_bound hN
  constructor
  · linarith only [he,hr,Nat.cast_nonneg (α := ℝ) (squares N).card]
  · linarith only [he,hs,Nat.cast_nonneg (α := ℝ) (removed N).card]

theorem removed_cost {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop,
      ((removed N).card : ℝ) ≤ (c/2) * (N : ℝ) / Real.log (N : ℝ) ^ 3 := by
  have h := (isLittleO_log_rpow_rpow_atTop 3
    (show (0 : ℝ) < 1/12 by norm_num)).bound (show 0 < c/24 by positivity)
  filter_upwards [eventually_ge_atTop 12, tendsto_natCast_atTop_atTop.eventually h] with N hN ht
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  change ‖Real.log (N : ℝ) ^ (3 : ℝ)‖ ≤ c/24 * ‖(N : ℝ) ^ (1/12 : ℝ)‖ at ht
  rw [Real.rpow_ofNat, Real.norm_of_nonneg (pow_pos hl 3).le,
    Real.norm_of_nonneg (Real.rpow_nonneg hn.le _)] at ht
  have hr : ((removed N).card : ℝ) ≤ 12 * (N : ℝ)^(11/12 : ℝ) :=
    (Nat.cast_le.mpr (card_le_card (removed_subset hN))).trans (common_bound hN)
  apply (le_div_iff₀ (pow_pos hl 3)).mpr
  calc
    _ ≤ (12 * (N : ℝ)^(11/12 : ℝ)) * (c/24 * (N : ℝ)^(1/12 : ℝ)) :=
      mul_le_mul hr ht (pow_pos hl _).le (by positivity)
    _ = c/2 * ((N : ℝ)^(11/12 : ℝ) * (N : ℝ)^(1/12 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hn]; norm_num

/-- Discarding the noncoprime pairs of moduli preserves the target lower bound
up to a change in the positive constant. -/
theorem frozen_iff_cleanSum : Frozen ↔ lower cleanSum := by
  rw [frozen_iff_signedSum]
  constructor
  · rintro ⟨c, hc, K, hK, H⟩
    obtain ⟨M, hM⟩ := eventually_atTop.mp (removed_cost hc)
    refine ⟨c/2, by positivity, max K M, hK.trans (le_max_left _ _), ?_⟩
    intro N hN ha
    have hm := hM N ((le_max_right _ _).trans hN)
    have hk : K ≤ N := (le_max_left _ _).trans hN
    have h := H N hk ha
    rw [clean_exact (hK.trans hk)] at h
    have he : c * (N : ℝ) / Real.log (N : ℝ) ^ 3 =
        2 * (c/2 * (N : ℝ) / Real.log (N : ℝ) ^ 3) := by ring
    rw [he] at h
    linarith only [hm, h]
  · rintro ⟨c, hc, K, hK, H⟩
    refine ⟨c, hc, K, hK, ?_⟩
    intro N hN ha
    rw [clean_exact (hK.trans hN)]
    exact le_add_of_le_of_nonneg (H N hN ha) (Nat.cast_nonneg _)

def modulus (z : ℕ × ℕ) := z.1 * z.2

def smallPairs (N : ℕ) := (pairs N).filter (fun z => modulus z ^ 2 ≤ N)

def cofactor (m : ℕ) := m / modulus (label m)

def smallPrimes (N : ℕ) := (Icc 2 N.sqrt).filter Nat.Prime

def longSide (N : ℕ) (f : ℕ → ℕ) :=
  ((base N).filter (fun p => triple (f p))).filter
    (fun p => ¬ modulus (label (f p)) ^ 2 ≤ N)

def switched (N : ℕ) (f : ℕ → ℕ) (t : ℕ) :=
  (base N).filter fun p => ∃ z ∈ pairs N,
    N < modulus z ^ 2 ∧ z.2 ≤ t ∧ f p = modulus z * t

/-- If the two smallest factors have product above the square root of N,
the remaining cofactor is prime and lies below that square root. -/
theorem switch_prime {N m : ℕ} {z : ℕ × ℕ} (hz : z ∈ pairs N)
    (hr : row z m) (hm : m ≤ N) (hbig : N < modulus z ^ 2) :
    let t := m / modulus z
    t.Prime ∧ t ^ 2 < N ∧ z.2 ≤ t ∧ m = modulus z * t := by
  obtain ⟨ha,hb,hab,_,_⟩ := (mem_filter.mp hz).2
  obtain ⟨t,hbt,hmf,he⟩ := hr
  have ht : 0 < t := hb.pos.trans_le hbt
  have he' : m = modulus z * t := he.trans (Nat.mul_assoc _ _ _).symm
  have hdt : t < modulus z := by
    by_contra! h
    rw [pow_two] at hbig
    exact hbig.not_ge ((Nat.mul_le_mul_left _ h).trans (he'.symm.le.trans hm))
  have hp : t.Prime := by
    by_contra h
    have h₁ : modulus z ≤ t.minFac ^ 2 := by
      rw [modulus, pow_two]
      exact Nat.mul_le_mul (hab.trans hmf) hmf
    exact hdt.not_ge (h₁.trans (Nat.minFac_sq_le_self ht h))
  have h₂ : t^2 < N := by
    rw [pow_two]
    exact (Nat.mul_lt_mul_of_pos_right hdt ht).trans_le (he'.symm.le.trans hm)
  have hd : m / modulus z = t := by
    rw [he']
    exact Nat.mul_div_cancel_left _ (Nat.mul_pos ha.pos hb.pos)
  dsimp only
  rw [hd]
  exact ⟨hp, h₂, hbt, he'⟩

theorem long_info {N p : ℕ} {f : ℕ → ℕ}
    (hf : ∀ x ∈ base N, 2 ≤ f x ∧ f x ≤ N ∧ sift N (f x))
    (hp : p ∈ longSide N f) :
    cofactor (f p) ∈ smallPrimes N ∧ p ∈ switched N f (cofactor (f p)) := by
  obtain ⟨hb,hl⟩ := mem_filter.mp hp
  obtain ⟨hs,ht⟩ := mem_filter.mp hb
  obtain ⟨h₁,h₂,h₃⟩ := hf p hs
  obtain ⟨hz,hr⟩ := triple_row h₁ h₂ h₃ ht
  obtain ⟨hq,hq₂,hbq,he⟩ := switch_prime hz hr h₂ (lt_of_not_ge hl)
  exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.two_le,Nat.le_sqrt'.mpr hq₂.le⟩,hq⟩,
    mem_filter.mpr ⟨hs, label (f p), hz, lt_of_not_ge hl, hbq, he⟩⟩

theorem long_sum {N : ℕ} {f : ℕ → ℕ}
    (hf : ∀ x ∈ base N, 2 ≤ f x ∧ f x ≤ N ∧ sift N (f x)) :
    (longSide N f).card = ∑ t ∈ smallPrimes N, (switched N f t).card := by
  have H : ∀ p ∈ longSide N f, cofactor (f p) ∈ smallPrimes N :=
    fun _ hp => (long_info hf hp).1
  rw [card_eq_sum_card_fiberwise (f := fun p => cofactor (f p)) (t := smallPrimes N) H]
  refine sum_congr rfl fun t ht => congrArg Finset.card ?_
  ext p
  rw [mem_filter]
  constructor
  · rintro ⟨hp, rfl⟩
    exact (long_info hf hp).2
  · intro hp
    obtain ⟨hb,z,hz,hl,hbt,he⟩ := mem_filter.mp hp
    have htp : t.Prime := (mem_filter.mp ht).2
    have hr : row z (f p) := ⟨t,hbt,hbt.trans_eq htp.minFac_eq.symm,
      he.trans (Nat.mul_assoc _ _ _)⟩
    obtain ⟨htr,hkey⟩ := row_label hz hr
    obtain ⟨ha,hb',_,_,_⟩ := (mem_filter.mp hz).2
    refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hb,htr⟩, ?_⟩, ?_⟩
    · rwa [hkey, not_le]
    · rw [cofactor, hkey, he]
      exact Nat.mul_div_cancel_left _ (Nat.mul_pos ha.pos hb'.pos)

def sideCost (N : ℕ) (f : ℕ → ℕ) : ℕ :=
  (∑ z ∈ smallPairs N, (rows N f z).card) + ∑ t ∈ smallPrimes N, (switched N f t).card

theorem sideCost_eq {N : ℕ} {f : ℕ → ℕ}
    (hf : ∀ x ∈ base N, 2 ≤ f x ∧ f x ≤ N ∧ sift N (f x)) :
    sideCost N f = ((base N).filter (fun p => triple (f p))).card := by
  let B := (base N).filter (fun p => triple (f p))
  have hs : (∑ z ∈ smallPairs N, (rows N f z).card) =
      (B.filter (fun p => modulus (label (f p)) ^ 2 ≤ N)).card := by
    have he : (B.filter (fun p => modulus (label (f p)) ^ 2 ≤ N)) =
        B.filter (fun p => label (f p) ∈ smallPairs N) := by
      ext p
      simp only [B, smallPairs, Finset.mem_filter]
      refine and_congr_right fun hp => ?_
      have hbb := hp
      obtain ⟨h₁,h₂,h₃⟩ := hf p hbb.1
      exact (and_iff_right (triple_row h₁ h₂ h₃ hbb.2).1).symm
    rw [he, ← sum_card_fiberwise_eq_card_filter B (smallPairs N) (fun p => label (f p))]
    exact sum_congr rfl fun z hz =>
      congrArg Finset.card (row_fiber (mem_filter.mp hz).1 hf).symm
  rw [sideCost, hs, ← long_sum hf]
  exact card_filter_add_card_filter_not (s := B) (fun p => modulus (label (f p)) ^ 2 ≤ N)

theorem sideCost_sum {N : ℕ} {f : ℕ → ℕ}
    (hf : ∀ x ∈ base N, 2 ≤ f x ∧ f x ≤ N ∧ sift N (f x)) :
    sideCost N f = ∑ z ∈ pairs N, (rows N f z).card :=
  (sideCost_eq hf).trans (side_sum hf)

def shortJoint (N : ℕ) :=
  (cleanPairs N).filter (fun u => (modulus u.1 * modulus u.2)^2 ≤ N)

theorem pair_size {N : ℕ} {z : ℕ × ℕ} (hz : z ∈ pairs N) :
    N < modulus z ^ 6 ∧ (modulus z) ^ 3 ≤ N ^ 2 := by
  obtain ⟨_, _, hab, hl, hu⟩ := (mem_filter.mp hz).2
  have hh : z.1^2 ≤ modulus z := by
    rw [pow_two]
    exact Nat.mul_le_mul_left _ hab
  refine ⟨?_, (triple_size hab hu).2⟩
  have ht := Nat.pow_le_pow_left hh 6
  rw [← pow_mul] at ht
  exact hl.trans_le ht

theorem short_joint_size {N : ℕ} {u : (ℕ × ℕ) × (ℕ × ℕ)} (hu : u ∈ shortJoint N) :
    N < (modulus u.1 * modulus u.2)^3 ∧ (modulus u.1 * modulus u.2)^2 ≤ N := by
  obtain ⟨hc, hs⟩ := mem_filter.mp hu
  obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hc).1).1
  refine ⟨?_,hs⟩
  have hp := Nat.mul_lt_mul_of_lt_of_lt (pair_size hl).1 (pair_size hr).1
  by_contra! h
  have hd := Nat.mul_le_mul h h
  rw [← pow_two, ← pow_mul, mul_pow] at hd
  exact hp.not_ge hd

theorem short_joint_progression {N : ℕ} {u : (ℕ × ℕ) × (ℕ × ℕ)}
    (hN : 12 ≤ N) (hu : u ∈ shortJoint N) (hne : (joint N u).Nonempty) :
    let D := modulus u.1 * modulus u.2
    ∃ r : ℕ, r < D ∧ r.Coprime D ∧ ∀ p ∈ joint N u, Nat.ModEq D p r := by
  let D := modulus u.1 * modulus u.2
  have hc : Nat.Coprime (modulus u.1) (modulus u.2) :=
    (mem_filter.mp (mem_filter.mp hu).1).2
  have hd : 0 < D := by
    obtain ⟨h₁,h₂⟩ := short_joint_size hu
    change N < D^3 at h₁
    by_contra! h
    rw [show D = 0 by omega] at h₁
    simp at h₁
  have hAll : ∀ p ∈ joint N u, p ∈ base N ∧
      Nat.ModEq D (p+2) (Nat.chineseRemainder hc 0 (N+2)).val := by
    intro p hp
    obtain ⟨hl,hr⟩ := mem_inter.mp hp
    obtain ⟨hb, hrl⟩ := mem_filter.mp hl
    have hi := mem_Icc.mp (mem_filter.mp hb).1
    exact ⟨hb, (progression (by omega : p ≤ N) hc).mp
      ⟨row_dvd hrl,row_dvd (mem_filter.mp hr).2⟩⟩
  obtain ⟨q,hq⟩ := hne
  obtain ⟨hb,hq'⟩ := hAll q hq
  obtain ⟨hi,hprime,_,_⟩ := mem_filter.mp hb
  have hq3 := (mem_Icc.mp hi).1
  have hsq : N < q^2 := by
    have h : 4*q ≤ q^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right q (by omega)
    omega
  have hDq : D < q := by
    by_contra! h
    exact hsq.not_ge ((Nat.pow_le_pow_left h 2).trans (short_joint_size hu).2)
  have hcop := Nat.coprime_of_lt_prime hd.ne' hDq hprime
  have hm : Nat.ModEq D q (q % D) := by rw [Nat.ModEq, Nat.mod_mod]
  refine ⟨q % D, Nat.mod_lt q hd, hm.gcd_eq.symm.trans hcop, ?_⟩
  intro p hp
  exact (Nat.ModEq.add_right_cancel' 2 ((hAll p hp).2.trans hq'.symm)).trans hm

/-- Keep only the short coprime intersection terms. The two subtracted counts
are still exact by the cofactor switch. -/
def shortSum (N : ℕ) : ℝ :=
  ((base N).card : ℝ) + ((∑ u ∈ shortJoint N, (joint N u).card : ℕ) : ℝ)
    - (sideCost N left : ℝ) - (sideCost N (right N) : ℝ)

theorem short_le {N : ℕ} (hN : 12 ≤ N) : shortSum N ≤ cleanSum N := by
  have h : (∑ u ∈ shortJoint N, (joint N u).card) ≤
      ∑ u ∈ cleanPairs N, (joint N u).card :=
    Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  rw [shortSum, cleanSum,
      sideCost_sum (f := left) (fun p hp => (base_ranges hN hp).1),
      sideCost_sum (f := right N) (fun p hp => (base_ranges hN hp).2)]
  exact sub_le_sub (sub_le_sub (add_le_add_right (Nat.cast_le.mpr h) _) le_rfl) le_rfl

theorem short_lower_bound {N : ℕ} (hN : 12 ≤ N) :
    shortSum N - 2 * (N.sqrt : ℝ) ≤ ((good N).card : ℝ) :=
  sub_le_iff_le_add.mpr ((short_le hN).trans (clean_bounds hN).2)

/-- A sufficient analytic input. The argument h still requires a proof. -/
theorem frozen_of_shortSum (h : lower shortSum) : Frozen := by
  apply frozen_iff_cleanSum.mpr
  obtain ⟨c,hc,K,hK,H⟩ := h
  exact ⟨c,hc,K,hK,fun N hN ha => (H N hN ha).trans (short_le (hK.trans hN))⟩

end
end JointChen

namespace JointChen
noncomputable section
open Finset Filter
open scoped Classical

/-- A fixed set of ordinary prime moduli, independent of the candidate p. -/
def band (N : ℕ) :=
  (Icc 2 N).filter (fun q => q.Prime ∧ N < q^12 ∧ q^24 < N^11)

def marks (N m : ℕ) := (band N).filter (fun q => q ∣ m)

def bandPass (N : ℕ) := (base N).filter (fun p =>
  (marks N (left p)).card ≤ 1 ∧ (marks N (right N p)).card ≤ 1)

theorem second_size {N a b : ℕ} (ha : N < a^12) (hm : a*b*b ≤ N)
    (hb : 0 < b) : b^24 < N^11 := by
  have ha' : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at ha)
  have hn : 0 < N := (Nat.mul_pos (Nat.mul_pos ha' hb) hb).trans_le hm
  apply (Nat.mul_lt_mul_left hn).mp
  calc
    N * b^24 < a^12 * b^24 := Nat.mul_lt_mul_of_pos_right ha (pow_pos hb _)
    _ = (a*b*b)^12 := by rw [Nat.mul_assoc, ← pow_two, mul_pow, ← pow_mul]
    _ ≤ N^12 := Nat.pow_le_pow_left hm _
    _ = N * N^11 := by rw [← pow_succ']

theorem first_two_marked {N m a b : ℕ} (hm : 2 ≤ m) (hu : m ≤ N)
    (hs : sift N m) (ha : a.Prime) (hb : b.Prime) (hab : a ≤ b)
    (hd : a*b ∣ m) (hz : a*b*b ≤ m) :
    a ∈ marks N m ∧ b ∈ marks N m := by
  have h₁ := dvd_trans (dvd_mul_right a b) hd
  have h₂ := dvd_trans (dvd_mul_left b a) hd
  have hp := hs a ha h₁
  have hl := second_size hp (hz.trans hu) hb.pos
  have hbN := (Nat.le_of_dvd (by omega : 0 < m) h₂).trans hu
  simp only [marks, band, mem_filter, mem_Icc]
  exact ⟨⟨⟨⟨ha.two_le, hab.trans hbN⟩, ha, hp, (Nat.pow_le_pow_left hab 24).trans_lt hl⟩, h₁⟩,
    ⟨⟨⟨hb.two_le, hbN⟩, hb, hs b hb h₂, hl⟩, h₂⟩⟩

theorem band_small {N m q : ℕ} (hN : 4^12 ≤ N) (hl : N ≤ 4*m) (hq : q ∈ band N) :
    q^2 < m := by
  have hu := (mem_filter.mp hq).2.2.2
  have hn : 0 < N := by omega
  by_contra! he
  have ht := Nat.pow_le_pow_left (hl.trans (Nat.mul_le_mul_left 4 he)) 12
  rw [mul_pow, ← pow_mul] at ht
  have hc : N^12 < N * N^11 := ht.trans_lt
    ((Nat.mul_le_mul_right (q^24) hN).trans_lt (Nat.mul_lt_mul_of_pos_left hu hn))
  exact hc.ne (pow_succ' N 11)

theorem few_marks {N m : ℕ} (hN : 4^12 ≤ N) (hl : N ≤ 4*m)
    (hg : roughTwo N m) : (marks N m).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha', had⟩ := mem_filter.mp ha
  obtain ⟨hb', hbd⟩ := mem_filter.mp hb
  have hpa := (mem_filter.mp ha').2.1
  have hpb := (mem_filter.mp hb').2.1
  have hlt : a*b < m := by
    rcases le_total a b with h | h
    · have hh := band_small hN hl hb'
      rw [pow_two] at hh
      exact (Nat.mul_le_mul_right _ h).trans_lt hh
    · have hh := band_small hN hl ha'
      rw [pow_two] at hh
      exact (Nat.mul_le_mul_left _ h).trans_lt hh
  rcases hg with hp | ⟨x, y, hx, hy, _, _, he⟩
  · exact ((Nat.prime_dvd_prime_iff_eq hpa hp).mp had).trans
      ((Nat.prime_dvd_prime_iff_eq hpb hp).mp hbd).symm
  rw [he] at had hbd hlt
  rw [hpa.dvd_mul, Nat.prime_dvd_prime_iff_eq hpa hx,
      Nat.prime_dvd_prime_iff_eq hpa hy] at had
  rw [hpb.dvd_mul, Nat.prime_dvd_prime_iff_eq hpb hx,
      Nat.prime_dvd_prime_iff_eq hpb hy] at hbd
  rcases had with rfl | rfl <;> rcases hbd with rfl | rfl <;>
    first | rfl | exact False.elim (hlt.ne rfl) | exact False.elim (hlt.ne (mul_comm _ _))

theorem repeated_of_few {N m : ℕ} (hm : 2 ≤ m) (hpow : N < m^12) (hu : m ≤ N)
    (hs : sift N m) (hk : (marks N m).card ≤ 1) (hbad : ¬ roughTwo N m) :
    ∃ q : ℕ, q.Prime ∧ N < q^12 ∧ q^2 ∣ m := by
  rw [roughTwo_iff hm hpow] at hbad
  by_cases h : triple m
  · obtain ⟨a,b,ha,hb,hab,hd,hz⟩ := h
    obtain ⟨h₁,h₂⟩ := first_two_marked hm hu hs ha hb hab hd hz
    have he := card_le_one.mp hk a h₁ b h₂
    subst b
    exact ⟨a, ha, hs a ha (mem_filter.mp h₁).2, by rwa [pow_two]⟩
  have hsq : primeSquare m := by by_contra h'; exact hbad ⟨hs, h, h'⟩
  obtain ⟨q,hq,rfl⟩ := hsq
  exact ⟨q,hq,hs q hq (by rw [pow_two]; exact dvd_mul_right _ _),dvd_refl _⟩

/- Counting multiples of large squares by a discrete telescoping sum. -/
theorem square_div_step (N : ℕ) {k : ℕ} (hk : 0 < k) :
    N / (k+1)^2 + N / (k+1) ≤ N / k := by
  let a := N / (k+1)^2
  let b := N / (k+1)
  have hb : b * (k+1) ≤ N := Nat.div_mul_le_self _ _
  have ha : a * (k+1) ≤ b := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr
    rw [Nat.mul_assoc, ← pow_two]
    exact Nat.div_mul_le_self _ _
  apply (Nat.le_div_iff_mul_le hk).mpr
  change (a+b)*k ≤ N
  rw [Nat.mul_add, Nat.mul_one] at ha hb
  rw [Nat.add_mul, Nat.add_comm]
  exact (Nat.add_le_add_left ((Nat.le_add_right _ _).trans ha) _).trans hb

theorem square_div_tail (N : ℕ) {Z B : ℕ} (hz : 0 < Z) (hb : Z ≤ B) :
    (∑ q ∈ Ioc Z B, N / q^2) + N / B ≤ N / Z := by
  induction B, hb using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hi : Ioc Z (k+1) = insert (k+1) (Ioc Z k) := by
      ext t
      simp only [mem_insert, mem_Ioc]
      omega
    rw [hi, sum_insert (by simp)]
    have h := square_div_step N (hz.trans_le hk)
    omega

def multiples (N Z : ℕ) := (Ioc Z N).biUnion fun q =>
    (Icc 1 (N / q^2)).image fun t => q^2*t

theorem multiples_bound {N Z : ℕ} (hz : 0 < Z) (hZ : Z ≤ N) :
    (multiples N Z).card ≤ N / Z := by
  unfold multiples
  refine card_biUnion_le.trans ((sum_le_sum (g := fun q => N / q^2) ?_).trans
    ((Nat.le_add_right _ _).trans (square_div_tail N hz hZ)))
  intro q _
  apply card_image_le.trans
  simp [Nat.card_Icc]

theorem detected_square {N Z m : ℕ} (hZ : Z^12 ≤ N) (hm : 2 ≤ m) (hu : m ≤ N)
    (hs : sift N m) (hk : (marks N m).card ≤ 1) (hbad : ¬ roughTwo N m) :
    m ∈ multiples N Z := by
  have hpow : N < m^12 := (hs m.minFac (Nat.minFac_prime (by omega))
    (Nat.minFac_dvd m)).trans_le (Nat.pow_le_pow_left (Nat.minFac_le (by omega)) _)
  obtain ⟨q,hq,hl,hd⟩ := repeated_of_few hm hpow hu hs hk hbad
  have hzq : Z < q := by
    by_contra! h
    exact hl.not_ge ((Nat.pow_le_pow_left h 12).trans hZ)
  have hb := Nat.le_of_dvd (by omega : 0 < m) hd
  have hqN := (Nat.le_self_pow (by decide : 2 ≠ 0) q).trans (hb.trans hu)
  refine mem_biUnion.mpr ⟨q,mem_Ioc.mpr ⟨hzq,hqN⟩,mem_image.mpr
    ⟨m / q^2,mem_Icc.mpr ⟨?_,Nat.div_le_div_right hu⟩,Nat.mul_div_cancel' hd⟩⟩
  exact Nat.div_pos hb (pow_pos hq.pos _)

theorem bandPass_lower {N : ℕ} (hN : 4^12 ≤ N) : good N ⊆ bandPass N := by
  intro p hp
  obtain ⟨hi,hpr,hl,hr⟩ := mem_filter.mp hp
  have hb := mem_Icc.mp hi
  have hb' := mem_sdiff.mp ((good_eq (by omega : 12 ≤ N)) ▸ hp : p ∈ survivors N \ squares N)
  exact mem_filter.mpr ⟨(mem_sdiff.mp hb'.1).1,few_marks hN (by omega : N ≤ 4*(p+2)) hl,
    few_marks hN (by omega : N ≤ 4*(N-p)) hr⟩

theorem bandPass_upper {N Z : ℕ} (hN : 12 ≤ N) (hz : 0 < Z) (hZ : Z^12 ≤ N) :
    (bandPass N).card ≤ (good N).card + 2 * (N / Z) := by
  let E := multiples N Z
  let L := E.image fun m => m-2
  let R := E.image fun m => N-m
  have hsub : bandPass N ⊆ good N ∪ (L ∪ R) := by
    intro p hp
    obtain ⟨hb,h₁,h₂⟩ := mem_filter.mp hp
    obtain ⟨⟨hl,hl',hsl⟩,⟨hr,hr',hsr⟩⟩ := base_ranges hN hb
    obtain ⟨hi,hpr,_⟩ := mem_filter.mp hb
    have hpi := mem_Icc.mp hi
    rw [mem_union, mem_union]
    by_cases hgl : roughTwo N (left p)
    · by_cases hgr : roughTwo N (right N p)
      · exact Or.inl (mem_filter.mpr ⟨hi,hpr,hgl,hgr⟩)
      · exact Or.inr (Or.inr (mem_image.mpr ⟨right N p,
          detected_square hZ hr hr' hsr h₂ hgr, by change N-(N-p)=p; omega⟩))
    · exact Or.inr (Or.inl (mem_image.mpr ⟨left p,
        detected_square hZ hl hl' hsl h₁ hgl, by change p+2-2=p; omega⟩))
  have he : E.card ≤ N / Z :=
    multiples_bound hz ((Nat.le_self_pow (by decide : 12 ≠ 0) Z).trans hZ)
  apply (card_le_card hsub).trans
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add_left
    ((card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans he) (card_image_le.trans he))) _)

theorem square_budget {N : ℕ} (hN : 1 ≤ N) :
    ∃ Z : ℕ, 0 < Z ∧ Z^12 ≤ N ∧ ((N / Z : ℕ) : ℝ) ≤ 2 * (N : ℝ)^(11/12 : ℝ) := by
  let x := (N : ℝ)^(1/12 : ℝ)
  let Z := ⌊x⌋₊
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := zero_lt_one.trans_le hn
  have hx : 1 ≤ x := Real.one_le_rpow hn (by norm_num)
  have hz : 1 ≤ Z := Nat.le_floor (by simpa using hx)
  have he : x ^ (12 : ℕ) = (N : ℝ) := by
    dsimp [x]
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  refine ⟨Z,hz,?_,?_⟩
  · have hs : (Z : ℝ)^12 ≤ (N : ℝ) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg Z) (Nat.floor_le (zero_le_one.trans hx)) 12).trans_eq he
    exact_mod_cast hs
  · have hzx : x ≤ 2 * (Z : ℝ) := by
      have h₁ : (1:ℝ) ≤ Z := by exact_mod_cast hz
      have h₂ : x < (Z : ℝ) + 1 := Nat.lt_floor_add_one x
      linarith
    have hd : ((N / Z : ℕ) : ℝ) * (Z : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self N Z
    apply (mul_le_mul_iff_left₀ (zero_lt_one.trans_le hx)).mp
    calc
      _ ≤ ((N / Z : ℕ) : ℝ) * (2 * Z) :=
        mul_le_mul_of_nonneg_left hzx (Nat.cast_nonneg _)
      _ = 2 * (((N / Z : ℕ) : ℝ) * Z) := by ring
      _ ≤ 2 * N := by gcongr
      _ = _ := by dsimp [x]; rw [mul_assoc, ← Real.rpow_add hp]; norm_num

theorem bandPass_bounds {N : ℕ} (hN : 4^12 ≤ N) :
    ((good N).card : ℝ) ≤ (bandPass N).card ∧
    ((bandPass N).card : ℝ) ≤ (good N).card + 4 * (N : ℝ)^(11/12 : ℝ) := by
  obtain ⟨Z,hz,hZ,h⟩ := square_budget (by omega : 1 ≤ N)
  have hu := Nat.cast_le (α := ℝ) |>.mpr (bandPass_upper (by omega : 12 ≤ N) hz hZ)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hu
  exact ⟨Nat.cast_le.mpr (card_le_card (bandPass_lower hN)), by linarith only [hu,h]⟩

theorem lower_transfer {f g : ℕ → ℝ} (h : lower f)
    (hu : ∀ᶠ N : ℕ in atTop, f N ≤ g N + 4 * (N : ℝ)^(11/12 : ℝ)) :
    lower g := by
  obtain ⟨c,hc,K,hK,H⟩ := h
  have hlog := (isLittleO_log_rpow_rpow_atTop 3
    (show (0 : ℝ) < 1/12 by norm_num)).bound (show 0 < c/8 by positivity)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hu.and (tendsto_natCast_atTop_atTop.eventually hlog))
  refine ⟨c/2, by positivity,max K M,hK.trans (le_max_left _ _),?_⟩
  intro N hN ha
  have hk : K ≤ N := (le_max_left _ _).trans hN
  obtain ⟨hb,ht⟩ := hM N ((le_max_right _ _).trans hN)
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  change ‖Real.log (N : ℝ) ^ (3 : ℝ)‖ ≤ c/8 * ‖(N : ℝ) ^ (1/12 : ℝ)‖ at ht
  rw [Real.rpow_ofNat, Real.norm_of_nonneg (pow_pos hl 3).le,
    Real.norm_of_nonneg (Real.rpow_nonneg hn.le _)] at ht
  have hsmall : 4 * (N : ℝ)^(11/12 : ℝ) ≤ c/2 * (N : ℝ) / Real.log (N : ℝ)^3 := by
    apply (le_div_iff₀ (pow_pos hl 3)).mpr
    calc
      _ ≤ 4 * (N : ℝ)^(11/12 : ℝ) * (c/8 * (N : ℝ)^(1/12 : ℝ)) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = c/2 * ((N : ℝ)^(11/12 : ℝ) * (N : ℝ)^(1/12 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hn]; norm_num
  have he : c * (N : ℝ) / Real.log (N : ℝ) ^ 3 =
      2 * (c/2 * (N : ℝ) / Real.log (N : ℝ) ^ 3) := by ring
  have hbase := H N hk ha
  rw [he] at hbase
  linarith only [hbase, hb, hsmall]

theorem frozen_iff_bandPass : Frozen ↔ lower (fun N => ((bandPass N).card : ℝ)) := by
  rw [frozen_iff_net, ← lower_iff]
  constructor
  · intro h
    apply lower_transfer h
    filter_upwards [eventually_ge_atTop (4^12)] with N hN
    exact le_add_of_le_of_nonneg (bandPass_bounds hN).1 (by positivity)
  · intro h
    apply lower_transfer h
    filter_upwards [eventually_ge_atTop (4^12)] with N hN
    exact (bandPass_bounds hN).2

end
end JointChen

namespace JointChen
open Finset
noncomputable section
open scoped Classical

/-! Partition the sifted primes before subtracting the two losses.
A set A of certified joint failures may be counted back in each block. -/

def blockCount (S : Finset ℕ) (f : ℕ → ℕ) (i : ℕ) : ℝ :=
  ((S.filter (fun p => f p = i)).card : ℝ)

def blockBalance (N : ℕ) (f : ℕ → ℕ) (A : Finset ℕ) (i : ℕ) : ℝ :=
  blockCount (base N) f i + blockCount A f i -
    blockCount (leftBad N) f i - blockCount (rightBad N) f i

def blockSum (N : ℕ) (f : ℕ → ℕ) (A : Finset ℕ) : ℝ :=
  ∑ i ∈ (base N).image f, max 0 (blockBalance N f A i)

def partitionSum (N : ℕ) (f : ℕ → ℕ) : ℝ := blockSum N f ∅

theorem blockCount_sum {S T : Finset ℕ} (h : S ⊆ T) (f : ℕ → ℕ) :
    ∑ i ∈ T.image f, blockCount S f i = (S.card : ℝ) := by
  have H : ∀ p ∈ S, f p ∈ T.image f := fun _ hp => mem_image_of_mem f (h hp)
  unfold blockCount
  rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise H]

theorem blockBalance_exact (N : ℕ) (f : ℕ → ℕ) (A : Finset ℕ) (i : ℕ) :
    blockBalance N f A i = blockCount (survivors N) f i -
      (blockCount (bothBad N) f i - blockCount A f i) := by
  let P : ℕ → Prop := fun p => f p = i
  let S := (base N).filter P
  let L := (leftBad N).filter P
  let R := (rightBad N).filter P
  have hs : (survivors N).filter P = S \ (L ∪ R) := by
    ext p
    simp only [S, L, R, survivors, mem_sdiff, mem_filter, mem_union]
    tauto
  have hj : (bothBad N).filter P = L ∩ R := by
    ext p
    simp only [L, R, bothBad, mem_inter, mem_filter]
    tauto
  have hu : L ∪ R ⊆ S := by
    intro p hp
    rcases mem_union.mp hp with hl | hr
    · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hl).1).1, (mem_filter.mp hl).2⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hr).1).1, (mem_filter.mp hr).2⟩
  have h : (S.card : ℝ) + (L ∩ R).card =
      ((S \ (L ∪ R)).card : ℝ) + L.card + R.card := by
    have h₁ := card_sdiff_add_card_eq_card hu
    have h₂ := card_union_add_card_inter L R
    exact_mod_cast (by omega : S.card + (L ∩ R).card =
      (S \ (L ∪ R)).card + L.card + R.card)
  rw [← hs, ← hj] at h
  unfold blockBalance blockCount
  change (S.card : ℝ) + (A.filter P).card - L.card - R.card =
    ((survivors N).filter P).card - (((bothBad N).filter P).card - ((A.filter P).card : ℝ))
  linarith only [h]

theorem blockSum_bounds {N : ℕ} (f : ℕ → ℕ) {A : Finset ℕ} (ha : A ⊆ bothBad N) :
    ((base N).card : ℝ) + A.card - (leftBad N).card - (rightBad N).card ≤
      blockSum N f A ∧ blockSum N f A ≤ net N := by
  have hl : leftBad N ⊆ base N := filter_subset _ _
  have hr : rightBad N ⊆ base N := filter_subset _ _
  have hj : bothBad N ⊆ base N := (inter_subset_left).trans hl
  have total : ∀ B : Finset ℕ, B ⊆ bothBad N →
      (∑ i ∈ (base N).image f, blockBalance N f B i) =
        ((base N).card : ℝ) + B.card - (leftBad N).card - (rightBad N).card := by
    intro B hb
    simp only [blockBalance, sum_sub_distrib, sum_add_distrib,
      blockCount_sum (Finset.Subset.refl (base N)), blockCount_sum (hb.trans hj),
      blockCount_sum hl, blockCount_sum hr]
  constructor
  · rw [← total A ha]
    exact sum_le_sum fun i _ => le_max_right _ _
  · rw [net, ← total (bothBad N) (Finset.Subset.refl _)]
    apply sum_le_sum
    intro i _
    rw [blockBalance_exact, blockBalance_exact, sub_self, sub_zero]
    apply max_le
    · exact Nat.cast_nonneg _
    · exact sub_le_self _ (sub_nonneg.mpr (Nat.cast_le.mpr
        (card_le_card (filter_subset_filter _ ha))))

theorem partitionSum_bounds (N : ℕ) (f : ℕ → ℕ) :
    ((base N).card : ℝ) - (leftBad N).card - (rightBad N).card ≤
      partitionSum N f ∧ partitionSum N f ≤ net N := by
  simpa only [partitionSum, card_empty, Nat.cast_zero, add_zero] using
    blockSum_bounds f (empty_subset (bothBad N))

theorem blockSum_mono (N : ℕ) (f : ℕ → ℕ) {A B : Finset ℕ} (h : A ⊆ B) :
    blockSum N f A ≤ blockSum N f B := by
  apply sum_le_sum
  intro i _
  have h' : blockCount A f i ≤ blockCount B f i :=
    Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h))
  exact max_le_max le_rfl (sub_le_sub (sub_le_sub (add_le_add_right h' _) le_rfl) le_rfl)

theorem blockCount_group {S T : Finset ℕ} (h : S ⊆ T) (f g : ℕ → ℕ) (i : ℕ) :
    (∑ j ∈ (T.image f).filter (fun j => g j = i), blockCount S f j) =
      blockCount S (g ∘ f) i := by
  unfold blockCount
  rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
  congr 2
  ext p
  simp only [mem_filter, Function.comp_apply]
  exact and_congr_right fun hp => and_iff_right (mem_image_of_mem f (h hp))

/-- A refinement can only improve the bound. The coarser label is g ∘ f. -/
theorem blockSum_refine {N : ℕ} (f g : ℕ → ℕ) {A : Finset ℕ} (ha : A ⊆ bothBad N) :
    blockSum N (g ∘ f) A ≤ blockSum N f A := by
  have hl : leftBad N ⊆ base N := filter_subset _ _
  have hr : rightBad N ⊆ base N := filter_subset _ _
  have hb : A ⊆ base N := ha.trans (inter_subset_left.trans hl)
  have hg : ∀ j ∈ (base N).image f, g j ∈ (base N).image (g ∘ f) := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    exact mem_image_of_mem (g ∘ f) hp
  unfold blockSum
  rw [← sum_fiberwise_of_maps_to hg (fun j => max 0 (blockBalance N f A j))]
  apply sum_le_sum
  intro i _
  refine max_le (sum_nonneg fun _ _ => le_max_left _ _) ?_
  have he : (∑ j ∈ ((base N).image f).filter (fun j => g j = i),
      blockBalance N f A j) = blockBalance N (g ∘ f) A i := by
    simp only [blockBalance, sum_sub_distrib, sum_add_distrib,
      blockCount_group (Finset.Subset.refl (base N)), blockCount_group hb,
      blockCount_group hl, blockCount_group hr]
  rw [← he]
  exact sum_le_sum fun _ _ => le_max_right _ _

def shortOverlap (N : ℕ) := (bothBad N).filter (fun p => key N p ∈ shortJoint N)

def partitionShort (N : ℕ) (f : ℕ → ℕ) : ℝ := blockSum N f (shortOverlap N)

theorem partitionShort_bounds {N : ℕ} (hN : 12 ≤ N) (f : ℕ → ℕ) :
    max (partitionSum N f) (shortSum N) ≤ partitionShort N f ∧
      partitionShort N f ≤ net N := by
  have h := blockSum_bounds f (show shortOverlap N ⊆ bothBad N from filter_subset _ _)
  refine ⟨max_le (blockSum_mono N f (empty_subset _)) ?_, h.2⟩
  have hT : shortJoint N ⊆ jointPairs N :=
    (filter_subset _ _).trans (show cleanPairs N ⊆ jointPairs N from filter_subset _ _)
  have hj : (shortOverlap N).card = ∑ u ∈ shortJoint N, (joint N u).card :=
    joint_sum_restrict hN hT
  have hl : sideCost N left = (leftBad N).card :=
    sideCost_eq (fun p hp => (base_ranges hN hp).1)
  have hr : sideCost N (right N) = (rightBad N).card :=
    sideCost_eq (fun p hp => (base_ranges hN hp).2)
  rw [shortSum, ← hj, hl, hr]
  exact h.1

theorem frozen_of_blockSum (f : ℕ → ℕ → ℕ) (A : ℕ → Finset ℕ)
    (ha : ∀ N, A N ⊆ bothBad N) (h : lower (fun N => blockSum N (f N) (A N))) :
    Frozen := by
  apply frozen_iff_net.mpr
  obtain ⟨c,hc,K,hK,H⟩ := h
  exact ⟨c,hc,K,hK,fun N hN ha' => (H N hN ha').trans (blockSum_bounds (f N) (ha N)).2⟩

theorem frozen_of_partitionSum (f : ℕ → ℕ → ℕ)
    (h : lower (fun N => partitionSum N (f N))) : Frozen :=
  frozen_of_blockSum f (fun _ => ∅) (fun _ => empty_subset _) h

theorem frozen_of_partitionShort (f : ℕ → ℕ → ℕ)
    (h : lower (fun N => partitionShort N (f N))) : Frozen :=
  frozen_of_blockSum f shortOverlap (fun _ => filter_subset _ _) h

end
end JointChen

namespace JointChen
noncomputable section
open Finset Filter
open scoped Classical

/-- Two blocks defined using only divisibility tests on the left shift. -/
def leftBit (N p : ℕ) := if (marks N (left p)).card ≤ 1 then 1 else 0

def leftBalance (N : ℕ) := blockBalance N (leftBit N) ∅ 1

theorem leftBalance_le (N : ℕ) :
    leftBalance N ≤ partitionSum N (leftBit N) := by
  unfold leftBalance partitionSum blockSum
  by_cases h : 1 ∈ (base N).image (leftBit N)
  · exact (le_max_right _ _).trans (Finset.single_le_sum (f := fun i =>
      max 0 (blockBalance N (leftBit N) ∅ i)) (fun i _ => le_max_left _ _) h)
  · have he : (base N).filter (fun p => leftBit N p = 1) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hb,hp'⟩ := mem_filter.mp hp
      exact h (mem_image.mpr ⟨p,hb,hp'⟩)
    refine le_trans ?_ (Finset.sum_nonneg (fun _ _ => le_max_left _ _))
    simp only [blockBalance,blockCount,he,filter_empty,card_empty,Nat.cast_zero]
    linarith [Nat.cast_nonneg (α := ℝ) ((leftBad N).filter (fun p => leftBit N p = 1)).card,
      Nat.cast_nonneg (α := ℝ) ((rightBad N).filter (fun p => leftBit N p = 1)).card]

theorem bothBad_leftBit_bound {N Z : ℕ} (hN : 12 ≤ N) (hz : 0 < Z) (hZ : Z^12 ≤ N) :
    ((bothBad N).filter fun p => leftBit N p = 1).card ≤ N / Z := by
  have hs : ((bothBad N).filter fun p => leftBit N p = 1) ⊆
      (multiples N Z).image (fun m => m - 2) := by
    intro p hp
    obtain ⟨hb,hb'⟩ := mem_filter.mp hp
    obtain ⟨hp',htr⟩ := mem_filter.mp (mem_inter.mp hb).1
    obtain ⟨hm, hu, hsf⟩ := (base_ranges hN hp').1
    have hpow : N < (left p)^12 :=
      (hsf _ (Nat.minFac_prime (by omega : left p ≠ 1)) (Nat.minFac_dvd _)).trans_le
        (Nat.pow_le_pow_left (Nat.minFac_le (by omega)) _)
    have hbad : ¬ roughTwo N (left p) :=
      fun h => ((roughTwo_iff hm hpow).mp h).2.1 htr
    have hk : (marks N (left p)).card ≤ 1 := by
      by_contra h
      simp [leftBit, h] at hb'
    exact mem_image.mpr ⟨left p,detected_square hZ hm hu hsf hk hbad,
      by change p+2-2=p; omega⟩
  exact (card_le_card hs).trans (card_image_le.trans
    (multiples_bound hz ((Nat.le_self_pow (by decide : 12 ≠ 0) Z).trans hZ)))

theorem leftBalance_bounds {N : ℕ} (hN : 4^12 ≤ N) :
    ((good N).card : ℝ) - 2 * (N : ℝ)^(11/12 : ℝ) ≤ leftBalance N ∧
    leftBalance N ≤ partitionSum N (leftBit N) ∧
    partitionSum N (leftBit N) ≤ ((good N).card : ℝ) + 2 * (N.sqrt : ℝ) := by
  have hN' : 12 ≤ N := by omega
  have hs : good N ⊆ ((survivors N).filter fun p => leftBit N p = 1) := by
    intro p hp
    have hk := (mem_filter.mp (bandPass_lower hN hp)).2.1
    rw [good_eq hN'] at hp
    exact mem_filter.mpr ⟨(mem_sdiff.mp hp).1,by simp [leftBit,hk]⟩
  have hg : ((good N).card : ℝ) ≤ blockCount (survivors N) (leftBit N) 1 :=
    Nat.cast_le.mpr (card_le_card hs)
  obtain ⟨Z,hz,hZ,h⟩ := square_budget (by omega : 1 ≤ N)
  have hj : blockCount (bothBad N) (leftBit N) 1 ≤ 2 * (N : ℝ)^(11/12 : ℝ) :=
    (Nat.cast_le.mpr (bothBad_leftBit_bound hN' hz hZ)).trans h
  refine ⟨?_, leftBalance_le N, (partitionSum_bounds N (leftBit N)).2.trans ?_⟩
  · rw [leftBalance,blockBalance_exact,show blockCount ∅ (leftBit N) 1 = 0 by simp [blockCount],
      sub_zero]
    exact sub_le_sub hg hj
  · rw [net_exact hN']
    have he : ((squares N).card : ℝ) ≤ 2 * (N.sqrt : ℝ) := by exact_mod_cast square_bound hN'
    exact add_le_add_right he _

theorem frozen_iff_leftBalance : Frozen ↔ lower leftBalance := by
  constructor
  · rw [frozen_iff_net, ← lower_iff]
    intro h
    apply lower_transfer h
    filter_upwards [eventually_ge_atTop (4^12)] with N hN
    have hb := (leftBalance_bounds hN).1
    have hp : 0 ≤ (N : ℝ)^(11/12 : ℝ) := by positivity
    linarith only [hb,hp]
  · rintro ⟨c,hc,K,hK,H⟩
    exact frozen_of_partitionSum leftBit
      ⟨c,hc,K,hK,fun N hN ha => (H N hN ha).trans (leftBalance_le N)⟩

theorem frozen_iff_two_blocks :
    Frozen ↔ lower (fun N => partitionSum N (leftBit N)) := by
  refine ⟨?_,frozen_of_partitionSum leftBit⟩
  rw [frozen_iff_leftBalance]
  rintro ⟨c,hc,K,hK,H⟩
  exact ⟨c,hc,K,hK,fun N hN ha => (H N hN ha).trans (leftBalance_le N)⟩

end
end JointChen

namespace JointChen
noncomputable section
open Finset Filter
open scoped Classical

/-! What can be proved from separate one-prime counts?

Subtract a nonnegative weight for each distinct mark. Impose the covering
inequality on every pair of distinct possible marks on that side. This is a
specific class of lower bounds. No independence hypothesis is used. -/

def coversPairs (F : Finset ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ q ∈ F, 0 ≤ w q) ∧ (∀ a ∈ F, ∀ b ∈ F, a ≠ b → 1 ≤ w a + w b)

def price (F : Finset ℕ) (μ w : ℕ → ℝ) := ∑ q ∈ F, μ q * w q

/-- The minimum cost is attained either by weight 1/2 everywhere, or by
charging 1 outside a single point of maximum mass. -/
theorem price_lower {F : Finset ℕ} {μ w : ℕ → ℝ} {a : ℕ}
    (hμ : ∀ i ∈ F, 0 ≤ μ i) (ha : ∀ i ∈ F, μ i ≤ μ a) (hw : coversPairs F w) :
    min ((∑ q ∈ F, μ q) / 2) ((∑ q ∈ F, μ q) - μ a) ≤ price F μ w := by
  by_cases h : ∀ i ∈ F, 1/2 ≤ w i
  · refine (min_le_left _ _).trans ?_
    rw [price, show (∑ q ∈ F, μ q) / 2 = ∑ q ∈ F, μ q * (1/2) by rw [← sum_mul]; ring]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hμ i hi)
  push Not at h
  obtain ⟨b,hb,hb'⟩ := h
  let S := ∑ q ∈ F, μ q
  have hprice : (S - μ b) * (1-w b) ≤ ∑ q ∈ F.erase b, μ q * w q := by
    have he : S - μ b = ∑ q ∈ F.erase b, μ q :=
      sub_eq_of_eq_add (sum_erase_add _ _ hb).symm
    rw [he,sum_mul]
    apply sum_le_sum
    intro q hq
    obtain ⟨hne,hq⟩ := mem_erase.mp hq
    exact mul_le_mul_of_nonneg_left (by linarith only [hw.2 q hq b hb hne]) (hμ q hq)
  rw [price, ← sum_erase_add F (fun i => μ i * w i) hb]
  have hm := ha b hb
  have hw₀ := hw.1 b hb
  change min (S/2) (S-μ a) ≤ _
  by_cases hS : 2 * μ b ≤ S
  · apply (min_le_left _ _).trans
    linarith only [hprice, mul_nonneg (sub_nonneg.mpr hS) (sub_nonneg.mpr hb'.le)]
  · apply (min_le_right _ _).trans
    linarith only [hprice,hm,mul_nonneg (sub_nonneg.mpr (lt_of_not_ge hS).le) hw₀]

theorem optimal_price {F : Finset ℕ} {μ : ℕ → ℝ} {a : ℕ} (ha : a ∈ F)
    (hmax : ∀ i ∈ F, μ i ≤ μ a) (hμ : ∀ i ∈ F, 0 ≤ μ i) :
    ∃ w, coversPairs F w ∧
      price F μ w = min ((∑ q ∈ F, μ q)/2) ((∑ q ∈ F, μ q) - μ a) ∧
      ∀ v, coversPairs F v → price F μ w ≤ price F μ v := by
  suffices ∃ w, coversPairs F w ∧
      price F μ w = min ((∑ q ∈ F, μ q)/2) ((∑ q ∈ F, μ q) - μ a) by
    obtain ⟨w,hw,he⟩ := this
    exact ⟨w,hw,he,fun _ hv => he.le.trans (price_lower hμ hmax hv)⟩
  rcases le_total ((∑ q ∈ F, μ q)/2) ((∑ q ∈ F, μ q) - μ a) with h | h
  · rw [min_eq_left h]
    refine ⟨fun _ => 1/2, ⟨fun _ _ => by norm_num,fun _ _ _ _ _ => by norm_num⟩,?_⟩
    rw [price, ← sum_mul]
    ring
  · rw [min_eq_right h]
    refine ⟨fun i => if i = a then 0 else 1, ⟨?_,?_⟩,?_⟩
    · intro i _
      dsimp only
      split <;> norm_num
    · intro i _ j _ hij
      by_cases hi : i = a
      · have hj : j ≠ a := fun h' => hij (hi.trans h'.symm)
        simp [hi,hj]
      · by_cases hj : j = a <;> norm_num [hi,hj]
    · rw [price, ← sum_erase_add _ _ ha, ite_eq_left rfl, mul_zero, add_zero,
        ← sum_erase_add F μ ha, add_sub_cancel_right]
      exact sum_congr rfl fun i hi => by rw [ite_eq_right (mem_erase.mp hi).1, mul_one]

def hitMass (N : ℕ) (f : ℕ → ℕ) (q : ℕ) : ℝ :=
  ((base N).filter (fun p => q ∣ f p)).card

def linearSum (N : ℕ) (u v : ℕ → ℝ) :=
  ((base N).card : ℝ) - price (band N) (hitMass N left) u -
    price (band N) (hitMass N (right N)) v

theorem price_eq_marks (N : ℕ) (f : ℕ → ℕ) (w : ℕ → ℝ) :
    price (band N) (hitMass N f) w =
      ∑ p ∈ base N, ∑ q ∈ marks N (f p), w q := by
  unfold price hitMass marks
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    sum_mul, ite_mul, one_mul, zero_mul, sum_filter]
  rw [sum_comm]

theorem price_covers {N : ℕ} (f : ℕ → ℕ) {w : ℕ → ℝ} (hw : coversPairs (band N) w) :
    ((((base N).filter fun p => 1 < (marks N (f p)).card).card) : ℝ) ≤
      price (band N) (hitMass N f) w := by
  rw [price_eq_marks, card_filter,Nat.cast_sum]
  apply sum_le_sum
  intro p _
  have hs : marks N (f p) ⊆ band N := filter_subset _ _
  split
  next h =>
    obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp h
    have hj : ({a,b} : Finset ℕ) ⊆ marks N (f p) := by
      intro q hq
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact ha
      · exact hb
    rw [Nat.cast_one]
    apply (hw.2 a (hs ha) b (hs hb) hne).trans
    have he : w a + w b = ∑ q ∈ ({a,b} : Finset ℕ), w q := by simp [hne]
    rw [he]
    exact sum_le_sum_of_subset_of_nonneg hj fun i hi _ => hw.1 _ (hs hi)
  next =>
    rw [Nat.cast_zero]
    exact sum_nonneg fun i hi => hw.1 _ (hs hi)

theorem linearSum_le {N : ℕ} {u v : ℕ → ℝ}
    (hu : coversPairs (band N) u) (hv : coversPairs (band N) v) :
    linearSum N u v ≤ ((bandPass N).card : ℝ) := by
  let L := (base N).filter fun p => 1 < (marks N (left p)).card
  let R := (base N).filter fun p => 1 < (marks N (right N p)).card
  have hs : base N ⊆ bandPass N ∪ (L ∪ R) := by
    intro p hp
    simp only [bandPass, L, R, mem_union, mem_filter, hp, true_and]
    omega
  have hcard : (base N).card ≤ (bandPass N).card + (L.card + R.card) :=
    (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  have hr : ((base N).card : ℝ) ≤ (bandPass N).card + ((L.card : ℝ) + R.card) := by
    exact_mod_cast hcard
  have hl : (L.card : ℝ) ≤ price (band N) (hitMass N left) u := price_covers left hu
  have hrr : (R.card : ℝ) ≤ price (band N) (hitMass N (right N)) v :=
    price_covers (right N) hv
  unfold linearSum
  linarith only [hr,hl,hrr]

def spread (N : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ a ∈ band N, 2 * hitMass N f a ≤ ∑ q ∈ band N, hitMass N f q

theorem half_price {N : ℕ} {f : ℕ → ℕ} {w : ℕ → ℝ} (h : spread N f)
    (hw : coversPairs (band N) w) :
    (∑ q ∈ band N, hitMass N f q) / 2 ≤ price (band N) (hitMass N f) w := by
  rcases (band N).eq_empty_or_nonempty with he | hn
  · simp [price,he]
  obtain ⟨a,ha,hmax⟩ := exists_max_image (band N) (hitMass N f) hn
  have he := price_lower (fun i _ => (show 0 ≤ hitMass N f i from Nat.cast_nonneg _)) hmax hw
  rw [min_eq_left (by linarith only [h a ha])] at he
  exact he

/-- A finite obstruction to positive bounds based on separate first moments
with all pairs covered. Does not address weights using joint information. -/
theorem linearSum_nonpos {N : ℕ} {u v : ℕ → ℝ}
    (hu : coversPairs (band N) u) (hv : coversPairs (band N) v)
    (hl : spread N left) (hr : spread N (right N))
    (hm : 2 * ((base N).card : ℝ) ≤ (∑ q ∈ band N, hitMass N left q) +
      ∑ q ∈ band N, hitMass N (right N) q) :
    linearSum N u v ≤ 0 := by
  unfold linearSum
  linarith only [half_price hl hu,half_price hr hv,hm]

end
end JointChen

namespace JointChen

open Finset

/-!
A counting bound for small divisors of a product of large factors.

The subsets are subsets of the *indices*. For pairwise distinct prime factors
unique factorisation turns the count into a count of distinct divisors.
-/

/-- At least `(K-1).choose t` subsets of size `t` have small product. Two disjoint
subsets violating the cutoff would already exceed the available product once
the remaining factors are included. Erdős–Ko–Rado bounds their number. -/
theorem short_product_multiplicity {N K t : ℕ} (f : Fin K → ℕ)
    (hf : ∀ i, N < f i ^ 12) (hprod : (∏ i, f i) ≤ N)
    (ht : 1 ≤ t) (htK : 2 * t ≤ K) (hK : K ≤ 12) :
    (K - 1).choose t ≤
      ((univ.powersetCard t).filter fun s : Finset (Fin K) =>
        (∏ i ∈ s, f i) ^ 24 ≤ N ^ (2*t + 12 - K)).card := by
  let b := 2*t + 12 - K
  let good (s : Finset (Fin K)) := (∏ i ∈ s, f i) ^ 24 ≤ N ^ b
  let allSets := (univ : Finset (Fin K)).powersetCard t
  let badSets := allSets.filter fun s => ¬good s
  have size : (badSets : Set (Finset (Fin K))).Sized t := by
    intro s hs
    exact (mem_powersetCard.mp (mem_filter.mp hs).1).2
  have hfpos (i : Fin K) : 0 < f i := by
    by_contra h
    have hi := hf i
    rw [Nat.eq_zero_of_not_pos h] at hi
    simp at hi
  have inter : (badSets : Set (Finset (Fin K))).Intersecting := by
    intro s hs u hu hdis
    have h₁ : N ^ b < (∏ i ∈ s, f i) ^ 24 :=
      lt_of_not_ge (mem_filter.mp hs).2
    have h₂ : N ^ b < (∏ i ∈ u, f i) ^ 24 :=
      lt_of_not_ge (mem_filter.mp hu).2
    let r := (s ∪ u)ᶜ
    have hcard : r.card = K - 2 * t := by
      dsimp [r]
      rw [card_compl, Fintype.card_fin, card_union_of_disjoint hdis, size hs, size hu,
        two_mul]
    have hr : N ^ (K - 2*t) ≤ (∏ i ∈ r, f i) ^ 12 := by
      rw [← hcard, ← prod_const, ← prod_pow]
      exact prod_le_prod (fun i _ => (hf i).le)
    have hr' : N ^ ((K - 2*t) * 2) ≤ (∏ i ∈ r, f i) ^ 24 := by
      simpa only [pow_mul, show (24 : ℕ) = 12 * 2 by decide] using
        (Nat.pow_le_pow_left hr 2)
    have hrpos : 0 < (∏ i ∈ r, f i) ^ 24 :=
      Nat.pow_pos (show 1 ≤ ∏ i ∈ r, f i from
        (by simpa using (prod_le_prod (s := r) (f := fun _ => 1) (g := f)
          (fun i _ => show 1 ≤ f i from hfpos i))))
    have hexp : 24 = (b+b) + (K - 2*t) * 2 := by dsimp [b]; omega
    have hp : (∏ i ∈ s, f i) * (∏ i ∈ u, f i) * (∏ i ∈ r, f i) = ∏ i, f i := by
      rw [← prod_union hdis]
      exact prod_mul_prod_compl _ _
    have hlt : N ^ 24 < N ^ 24 := calc
      N ^ 24 = N ^ b * N ^ b * N ^ ((K - 2*t) * 2) := by
        rw [← pow_add, ← pow_add, ← hexp]
      _ < (∏ i ∈ s, f i) ^ 24 * (∏ i ∈ u, f i) ^ 24 * (∏ i ∈ r, f i) ^ 24 :=
        Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt h₁ h₂) hr' hrpos
      _ = (∏ i, f i) ^ 24 := by rw [← mul_pow, ← mul_pow, hp]
      _ ≤ N ^ 24 := Nat.pow_le_pow_left hprod _
    exact lt_irrefl _ hlt
  have hbad := erdos_ko_rado inter size (by omega)
  have split : (allSets.filter good).card + badSets.card = K.choose t := by
    unfold badSets
    rw [card_filter_add_card_filter_not]
    simp [allSets]
  have hchoose : K.choose t = (K - 1).choose (t - 1) + (K - 1).choose t := by
    have h := Nat.choose_succ_succ (K - 1) (t - 1)
    rw [show (K - 1).succ = K by omega, show (t - 1).succ = t by omega] at h
    exact h
  change (K - 1).choose t ≤ (allSets.filter good).card
  omega

/-- Among eight factors, at least 35 products of four have square at most N. -/
theorem short_product_eight_four {N : ℕ} (f : Fin 8 → ℕ)
    (hf : ∀ i, N < f i ^ 12) (hprod : (∏ i, f i) ≤ N) :
    35 ≤ ((univ.powersetCard 4).filter fun s : Finset (Fin 8) =>
      (∏ i ∈ s, f i) ^ 2 ≤ N).card := by
  have h := short_product_multiplicity (t := 4) f hf hprod (by decide) (by decide) (by decide)
  apply le_trans h
  apply card_le_card
  intro s hs
  obtain ⟨hs, hpow⟩ := mem_filter.mp hs
  refine mem_filter.mpr ⟨hs, (Nat.pow_le_pow_iff_left (by decide : 12 ≠ 0)).mp ?_⟩
  rw [← pow_mul]
  exact hpow

/-- Among seven factors, at least 20 products of three have 24th power at most N¹¹. -/
theorem short_product_seven_three {N : ℕ} (f : Fin 7 → ℕ)
    (hf : ∀ i, N < f i ^ 12) (hprod : (∏ i, f i) ≤ N) :
    20 ≤ ((univ.powersetCard 3).filter fun s : Finset (Fin 7) =>
      (∏ i ∈ s, f i) ^ 24 ≤ N ^ 11).card :=
  short_product_multiplicity (t := 3) f hf hprod (by decide) (by decide) (by decide)

noncomputable section
open scoped Classical

/-- Squarefree moduli with exactly `t` large prime factors, independent of the
integer at which a divisibility condition will be imposed. -/
def shortModuli (N K t : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun d =>
    Squarefree d ∧ d.primeFactors.card = t ∧ sift N d ∧ d ^ 24 ≤ N ^ (2*t + 12 - K)

/-- Counting distinct short divisors of a sifted integer. The integer itself
need not be squarefree. Only its distinct prime factors are used. -/
theorem short_divisor_multiplicity {N K t m : ℕ} (hm : 0 < m) (hmN : m ≤ N)
    (hs : sift N m) (hk : K ≤ m.primeFactors.card)
    (ht : 1 ≤ t) (htK : 2*t ≤ K) (hK : K ≤ 12) :
    (K - 1).choose t ≤ ((shortModuli N K t).filter fun d => d ∣ m).card := by
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (show Fintype.card (Fin K) ≤ m.primeFactors.card by simpa using hk)
  have hmem (i : Fin K) : f i ∈ m.primeFactors := hf ⟨i, rfl⟩
  have hlarge (i : Fin K) : N < f i ^ 12 :=
    hs _ (Nat.prime_of_mem_primeFactors (hmem i)) (Nat.dvd_of_mem_primeFactors (hmem i))
  let D (s : Finset (Fin K)) := ∏ i ∈ s, f i
  have hsub (s : Finset (Fin K)) : s.map f ⊆ m.primeFactors := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := mem_map.mp hq
    exact hmem i
  have prod_eq (s : Finset (Fin K)) : D s = ∏ q ∈ s.map f, q :=
    (prod_map s f (fun q => q)).symm
  have hdiv (s : Finset (Fin K)) : D s ∣ ∏ q ∈ m.primeFactors, q := by
    rw [prod_eq]
    exact prod_dvd_prod_of_subset _ _ _ (hsub s)
  have hdivm (s : Finset (Fin K)) : D s ∣ m := (hdiv s).trans m.prod_primeFactors_dvd
  have hfac (s : Finset (Fin K)) : (D s).primeFactors = s.map f := by
    rw [prod_eq]
    exact Nat.primeFactors_prod fun _ hq => Nat.prime_of_mem_primeFactors (hsub s hq)
  have hinj : Function.Injective D := by
    intro s u he
    apply map_injective f
    rw [← hfac, ← hfac, he]
  have htotal : (∏ i, f i) ≤ N := (Nat.le_of_dvd hm (hdivm univ)).trans hmN
  apply le_trans (short_product_multiplicity f hlarge htotal ht htK hK)
  rw [← card_image_of_injective _ hinj]
  apply card_le_card
  intro d hd
  obtain ⟨s, hs', rfl⟩ := mem_image.mp hd
  obtain ⟨hc, hshort⟩ := mem_filter.mp hs'
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (hdivm s) hm,
    (Nat.le_of_dvd hm (hdivm s)).trans hmN⟩,
    (Nat.squarefree_prod_primeFactors m).squarefree_of_dvd (hdiv s), ?_, ?_, hshort⟩, hdivm s⟩
  · rw [hfac, card_map, (mem_powersetCard.mp hc).2]
  · exact fun q hq hd => hs q hq (hd.trans (hdivm s))

/-- Sifted candidates with too many distinct prime factors on at least one side. -/
def manyDistinct (N K : ℕ) : Finset ℕ :=
  (base N).filter fun p =>
    K ≤ (left p).primeFactors.card ∨ K ≤ (right N p).primeFactors.card

/-- Count each (p,d) pair just once, even when both shifts are multiples of d. -/
theorem two_sided_short_divisor_bound {N K t : ℕ} (hN : 12 ≤ N)
    (ht : 1 ≤ t) (htK : 2*t ≤ K) (hK : K ≤ 12) :
    (K - 1).choose t * (manyDistinct N K).card ≤
      ∑ d ∈ shortModuli N K t, ((base N).filter fun p => d ∣ left p ∨ d ∣ right N p).card := by
  let hits (p : ℕ) := ((shortModuli N K t).filter fun d => d ∣ left p ∨ d ∣ right N p).card
  have hhit (p : ℕ) (hp : p ∈ manyDistinct N K) : (K - 1).choose t ≤ hits p := by
    obtain ⟨hb, hor⟩ := mem_filter.mp hp
    obtain ⟨⟨hl, hlu, hls⟩, hr, hru, hrs⟩ := base_ranges hN hb
    rcases hor with h | h
    · apply le_trans (short_divisor_multiplicity (by omega) hlu hls h ht htK hK)
      apply card_le_card
      intro d hd
      exact mem_filter.mpr ⟨(mem_filter.mp hd).1, Or.inl (mem_filter.mp hd).2⟩
    · apply le_trans (short_divisor_multiplicity (by omega) hru hrs h ht htK hK)
      apply card_le_card
      intro d hd
      exact mem_filter.mpr ⟨(mem_filter.mp hd).1, Or.inr (mem_filter.mp hd).2⟩
  calc
    _ = ∑ _p ∈ manyDistinct N K, (K - 1).choose t := by simp [mul_comm]
    _ ≤ ∑ p ∈ manyDistinct N K, hits p := sum_le_sum hhit
    _ ≤ ∑ p ∈ base N, hits p := sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := by simp only [hits, card_filter]; rw [sum_comm]

/-- For eight distinct factors, it suffices to sift the quotient progressions
corresponding to four-prime moduli no larger than the square root. -/
theorem short_four_moduli (N : ℕ) :
    shortModuli N 8 4 = (Icc 1 N).filter fun d =>
      Squarefree d ∧ d.primeFactors.card = 4 ∧ sift N d ∧ d ^ 2 ≤ N := by
  ext d
  have eq : d ^ 24 ≤ N ^ (2*4 + 12 - 8) ↔ d ^ 2 ≤ N := by
    rw [← Nat.pow_le_pow_iff_left (by decide : 12 ≠ 0) (a := d ^ 2) (b := N), ← pow_mul]
  simp only [shortModuli, mem_filter, eq]

theorem eight_factor_loss {N : ℕ} (hN : 12 ≤ N) :
    35 * (manyDistinct N 8).card ≤
      ∑ d ∈ shortModuli N 8 4, ((base N).filter fun p => d ∣ left p ∨ d ∣ right N p).card :=
  two_sided_short_divisor_bound (K := 8) (t := 4) hN (by decide) (by decide) (by decide)

theorem seven_factor_loss {N : ℕ} (hN : 12 ≤ N) :
    20 * (manyDistinct N 7).card ≤
      ∑ d ∈ shortModuli N 7 3, ((base N).filter fun p => d ∣ left p ∨ d ∣ right N p).card :=
  two_sided_short_divisor_bound (K := 7) (t := 3) hN (by decide) (by decide) (by decide)

end
end JointChen

namespace JointChen
noncomputable section
open Finset Filter
open scoped Classical

/-! Vary the upper cutoff for single prime tests. On the retained candidates,
the single-side loss becomes a sum over exactly three prime factors once
the cutoff reaches N^(11/36). -/

def screen (N : ℕ) (P : ℕ → Prop) (m : ℕ) : Prop :=
  ((marks N m).filter P).card ≤ 1 ∧
  ∀ q ∈ (marks N m).filter P, ¬ q^2 ∣ m

def keep (N : ℕ) (P : ℕ → Prop) (p : ℕ) :=
  screen N P (left p) ∧ screen N P (right N p)

def selected (N : ℕ) (P : ℕ → Prop) := (base N).filter (keep N P)

def omitted (N : ℕ) (P : ℕ → Prop) := (bothBad N).filter (keep N P)

def screenedSum (N : ℕ) (P : ℕ → Prop) : ℝ :=
  ((selected N P).card : ℝ) -
    ((selected N P).filter fun p => triple (left p)).card -
    ((selected N P).filter fun p => triple (right N p)).card

theorem no_repeated_mark {N m q : ℕ} (hN : 4^12 ≤ N) (hl : N ≤ 4*m)
    (hq : q ∈ marks N m) (ht : ¬triple m) : ¬q^2 ∣ m := by
  obtain ⟨hb,_⟩ := mem_filter.mp hq
  have hq' := (mem_filter.mp hb).2.1
  have hs := band_small hN hl hb
  rintro ⟨u,he⟩
  have hu : 1 < u := by
    by_contra! hu
    have h := Nat.mul_le_mul_left (q^2) hu
    rw [← he, Nat.mul_one] at h
    exact hs.not_ge h
  have ha := Nat.minFac_prime (by omega : u ≠ 1)
  have hd := Nat.minFac_dvd u
  have ha' := Nat.le_of_dvd (by omega : 0 < u) hd
  apply ht
  rw [pow_two] at he
  rw [he]
  rcases le_total q u with h | h
  · exact ⟨q,q,hq',hq',le_rfl,dvd_mul_right _ _,Nat.mul_le_mul_left _ h⟩
  · rw [mul_comm (q*q) u, ← mul_assoc]
    exact ⟨u.minFac,q,ha,hq',ha'.trans h,
      (Nat.mul_dvd_mul_right hd q).trans (dvd_mul_right _ _),
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha')⟩

theorem screen_of_no_triple {N m : ℕ} (hN : 4^12 ≤ N) (hl : N ≤ 4*m)
    (hm : 2 ≤ m) (hs : sift N m) (ht : ¬triple m) (P : ℕ → Prop) :
    screen N P m := by
  refine ⟨(card_le_card (filter_subset _ _)).trans ?_,
    fun q hq => no_repeated_mark hN hl (mem_filter.mp hq).1 ht⟩
  by_cases hsq : primeSquare m
  · obtain ⟨a,ha,rfl⟩ := hsq
    have he : marks N (a^2) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨hb,hd⟩ := mem_filter.mp hq
      have hq' := (mem_filter.mp hb).2.1
      have hqa := (Nat.prime_dvd_prime_iff_eq hq' ha).mp (hq'.dvd_of_dvd_pow hd)
      exact (band_small hN hl hb).ne (congrArg (· ^ 2) hqa)
    simp [he]
  have hpow : N < m^12 := (hs m.minFac (Nat.minFac_prime (by omega))
    (Nat.minFac_dvd m)).trans_le (Nat.pow_le_pow_left (Nat.minFac_le (by omega)) _)
  exact few_marks hN hl ((roughTwo_iff hm hpow).mpr ⟨hs,ht,hsq⟩)

theorem screenedSum_identity {N : ℕ} (hN : 4^12 ≤ N) (P : ℕ → Prop) :
    screenedSum N P = net N - (omitted N P).card := by
  let f (p : ℕ) : ℕ := if keep N P p then 1 else 0
  have hf (p) : f p = 1 ↔ keep N P p := by simp [f]
  have he : (survivors N).filter (keep N P) = survivors N := by
    apply filter_true_of_mem
    intro p hp
    obtain ⟨hb,hn⟩ := mem_sdiff.mp hp
    have hi := mem_Icc.mp (mem_filter.mp hb).1
    obtain ⟨⟨hl,_,hsl⟩,hr,_,hsr⟩ := base_ranges (by omega : 12 ≤ N) hb
    simp only [leftBad,rightBad,mem_union,mem_filter,hb,true_and,not_or] at hn
    exact ⟨screen_of_no_triple hN (by unfold left; omega) hl hsl hn.1 P,
      screen_of_no_triple hN (by unfold right; omega) hr hsr hn.2 P⟩
  have hl : (selected N P).filter (fun p => triple (left p)) =
      (leftBad N).filter (keep N P) := by
    ext p
    rw [selected, mem_filter, mem_filter, mem_filter, leftBad, mem_filter, left]
    tauto
  have hr : (selected N P).filter (fun p => triple (right N p)) =
      (rightBad N).filter (keep N P) := by
    ext p
    rw [selected, mem_filter, mem_filter, mem_filter, rightBad, mem_filter, right]
    tauto
  have h := blockBalance_exact N f ∅ 1
  simp only [blockBalance,blockCount,hf,filter_empty,card_empty,Nat.cast_zero,add_zero,
    sub_zero,he] at h
  rw [screenedSum,hl,hr,selected,omitted,h]
  have hh := blockBalance_exact N (fun _ => 0) (bothBad N) 0
  simp only [blockBalance,blockCount,filter_true,sub_self,sub_zero] at hh
  rw [net,hh]

theorem cutoff_mono {N : ℕ} (hN : 4^12 ≤ N) {P Q : ℕ → Prop}
    (hpq : ∀ q, P q → Q q) :
    screenedSum N P ≤ screenedSum N Q := by
  have hs (m : ℕ) (h : screen N Q m) : screen N P m := by
    have hu : (marks N m).filter P ⊆ (marks N m).filter Q := by
      intro q hq
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨h₁,hpq _ h₂⟩
    exact ⟨(card_le_card hu).trans h.1,fun q hq => h.2 q (hu hq)⟩
  rw [screenedSum_identity hN, screenedSum_identity hN]
  apply sub_le_sub_left
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hb,hl,hr⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hb,hs _ hl,hs _ hr⟩

theorem second_outside {N m a b : ℕ} {P : ℕ → Prop}
    (hP : ∀ x y, x ≤ y → P y → P x) (hm : 2 ≤ m) (hu : m ≤ N) (hs : sift N m)
    (hk : screen N P m) (ha : a.Prime) (hb : b.Prime) (hab : a ≤ b)
    (hd : a*b ∣ m) (hz : a*b*b ≤ m) : ¬ P b := by
  intro h
  obtain ⟨h₁,h₂⟩ := first_two_marked hm hu hs ha hb hab hd hz
  have hba : a ∈ (marks N m).filter P := mem_filter.mpr ⟨h₁,hP _ _ hab h⟩
  have he := card_le_one.mp hk.1 a hba b (mem_filter.mpr ⟨h₂,h⟩)
  subst b
  exact hk.2 a hba (by rwa [pow_two])

theorem full_screen {N : ℕ} (hN : 4^12 ≤ N) :
    screenedSum N (fun _ => True) = net N := by
  rw [screenedSum_identity hN]
  have he : omitted N (fun _ => True) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hb,hk,_⟩ := mem_filter.mp hp
    obtain ⟨hb',a,b,ha,hb,hab,hd,hz⟩ := mem_filter.mp (mem_inter.mp hb).1
    obtain ⟨hm,hu,hs⟩ := (base_ranges (by omega : 12 ≤ N) hb').1
    exact second_outside (fun _ _ _ _ => trivial) hm hu hs hk ha hb hab hd hz trivial
  rw [he,card_empty,Nat.cast_zero,sub_zero]

def tailThree (N : ℕ) (P : ℕ → Prop) (m : ℕ) : Prop :=
  ∃ a b t : ℕ, a.Prime ∧ b.Prime ∧ t.Prime ∧ a ≤ b ∧ b ≤ t ∧
    N < a^12 ∧ a^3 ≤ N ∧ b^24 < N^11 ∧ ¬P b ∧ m = a*b*t

/-- A fourth factor would require at least a*b^3. This exceeds N as soon as
the first prime exceeds N^(1/12) and the second is at least N^(11/36). -/
theorem tailThree_iff {N m : ℕ} {P : ℕ → Prop}
    (hP : ∀ x y, x ≤ y → P y → P x) (hcut : ∀ b, ¬P b → N^11 ≤ b^36)
    (hm : 2 ≤ m) (hu : m ≤ N) (hs : sift N m) (hk : screen N P m) :
    triple m ↔ tailThree N P m := by
  constructor
  · intro ht
    obtain ⟨hz,hr⟩ := triple_row hm hu hs ht
    let a := (label m).1
    let b := (label m).2
    obtain ⟨ha,hb,hab,haN,hsize⟩ := (mem_filter.mp hz).2
    obtain ⟨t,hbt,htm,he⟩ := hr
    have he' : m = a*b*t := he.trans (mul_assoc _ _ _).symm
    have hd : a*b ∣ m := ⟨t,he'⟩
    have hsz : a*b*b ≤ m := (Nat.mul_le_mul_left _ hbt).trans_eq he'.symm
    have hexc := second_outside hP hm hu hs hk ha hb hab hd hsz
    have htpos : 0 < t := hb.pos.trans_le hbt
    have hprime : t.Prime := by
      by_contra ht'
      have hb2 : b^2 ≤ t := (Nat.pow_le_pow_left htm _).trans (Nat.minFac_sq_le_self htpos ht')
      have hbound : a*b^3 ≤ N := by
        rw [show b^3 = b*b^2 by ring, ← mul_assoc]
        exact (Nat.mul_le_mul_left _ hb2).trans (he'.symm.le.trans hu)
      have hp : N^12 < (a*b^3)^12 := by
        rw [mul_pow, ← pow_mul]
        calc
          N^12 = N * N^11 := pow_succ' _ _
          _ ≤ N * b^36 := Nat.mul_le_mul_left _ (hcut _ hexc)
          _ < a^12 * b^36 := Nat.mul_lt_mul_of_pos_right haN (pow_pos hb.pos _)
      exact hp.not_ge (Nat.pow_le_pow_left hbound 12)
    exact ⟨a,b,t,ha,hb,hprime,hab,hbt,haN,(triple_size hab hsize).1,
      second_size haN hsize hb.pos,hexc,he'⟩
  · rintro ⟨a,b,t,ha,hb,_,hab,hbt,_,_,_,_,he⟩
    exact ⟨a,b,ha,hb,hab,⟨t,he⟩,(Nat.mul_le_mul_left _ hbt).trans_eq he.symm⟩

def tripleCost (N : ℕ) (P : ℕ → Prop) (f : ℕ → ℕ) :=
  ((selected N P).filter fun p => tailThree N P (f p)).card

def tripleBalance (N : ℕ) (P : ℕ → Prop) :=
  ((selected N P).card : ℝ) - tripleCost N P left - tripleCost N P (right N)

theorem tripleBalance_eq {N : ℕ} {P : ℕ → Prop} (hN : 12 ≤ N)
    (hP : ∀ x y, x ≤ y → P y → P x) (hcut : ∀ b, ¬P b → N^11 ≤ b^36) :
    tripleBalance N P = screenedSum N P := by
  have he (f : ℕ → ℕ)
      (hf : ∀ p ∈ selected N P, (2 ≤ f p ∧ f p ≤ N ∧ sift N (f p)) ∧ screen N P (f p)) :
      tripleCost N P f = ((selected N P).filter fun p => triple (f p)).card := by
    apply congrArg Finset.card
    ext p
    rw [mem_filter,mem_filter]
    refine and_congr_right fun hp => ?_
    obtain ⟨⟨hm,hu,hs⟩,hk⟩ := hf p hp
    exact (tailThree_iff hP hcut hm hu hs hk).symm
  rw [tripleBalance,screenedSum, he left (fun _ hp =>
    ⟨(base_ranges hN (mem_filter.mp hp).1).1,(mem_filter.mp hp).2.1⟩),
    he (right N) (fun _ hp =>
    ⟨(base_ranges hN (mem_filter.mp hp).1).2,(mem_filter.mp hp).2.2⟩)]

def cubeBand (N q : ℕ) := q^3 ≤ N

theorem cube_identity {N : ℕ} (hN : 4^12 ≤ N) :
    tripleBalance N (cubeBand N) = ((good N).card : ℝ) + (squares N).card -
      (omitted N (cubeBand N)).card := by
  have h₁ : ∀ a b, a ≤ b → cubeBand N b → cubeBand N a :=
    fun _ _ hab h => (Nat.pow_le_pow_left hab 3).trans h
  have h₂ : ∀ b, ¬cubeBand N b → N^11 ≤ b^36 := by
    intro b h
    have hb : N ≤ b^3 := (lt_of_not_ge h).le
    have hn : 0 < N := by omega
    have hh := Nat.pow_le_pow_left hb 12
    rw [← pow_mul] at hh
    exact (Nat.pow_le_pow_right hn (by decide : 11 ≤ 12)).trans hh
  have hN' : 12 ≤ N := by omega
  rw [tripleBalance_eq hN' h₁ h₂,screenedSum_identity hN,net_exact hN']

theorem frozen_of_cube (h : lower (fun N => tripleBalance N (cubeBand N))) : Frozen := by
  rw [frozen_iff_net]
  obtain ⟨c,hc,K,hK,H⟩ := h
  refine ⟨c,hc,max K (4^12),hK.trans (le_max_left _ _),?_⟩
  intro N hN ha
  have hk : K ≤ N := (le_max_left _ _).trans hN
  have hcut : 4^12 ≤ N := (le_max_right _ _).trans hN
  apply (H N hk ha).trans
  change tripleBalance N (cubeBand N) ≤ net N
  rw [cube_identity hcut,net_exact (hK.trans hk)]
  exact sub_le_self _ (Nat.cast_nonneg _)

end
end JointChen

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat

namespace DoubleChen

def roughTwo (N m : ℕ) : Prop :=
  m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ N < q ^ 12 ∧ m = q * r

def roughTwoWithSquares (N m : ℕ) : Prop :=
  m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≤ r ∧ N < q ^ 12 ∧ m = q * r

noncomputable def candidates (P : ℕ → ℕ → Prop) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc (N / 3) (2 * N / 3)).filter
    (fun p => p.Prime ∧ P N (p + 2) ∧ P N (N - p))

private theorem rough_or_square {N m : ℕ} (h : roughTwoWithSquares N m) :
    roughTwo N m ∨ ∃ q : ℕ, q.Prime ∧ m = q * q := by
  rcases h with hp | ⟨q, r, hq, hr, hqr, hsize, hm⟩
  · exact Or.inl (Or.inl hp)
  · rcases lt_or_eq_of_le hqr with hlt | rfl
    · exact Or.inl (Or.inr ⟨q, r, hq, hr, hlt, hsize, hm⟩)
    · exact Or.inr ⟨q, hq, hm⟩

/-- Uniform finite loss from allowing a repeated prime factor in either shifted value. -/
theorem square_loss {N : ℕ} (hN : 6 ≤ N) :
    (candidates roughTwoWithSquares N).card ≤ (candidates roughTwo N).card + 2 * N.sqrt := by
  classical
  let roots := Finset.Icc 1 N.sqrt
  let leftSquares := roots.image (fun q => q * q - 2)
  let rightSquares := roots.image (fun q => N - q * q)
  have subset : candidates roughTwoWithSquares N ⊆
      (candidates roughTwo N ∪ leftSquares) ∪ rightSquares := by
    intro p hp
    obtain ⟨hI, hpPrime, hleft, hright⟩ := Finset.mem_filter.mp hp
    have hi := (Finset.mem_Icc.mp hI).2
    have hpN : p + 2 ≤ N := by omega
    rcases rough_or_square hleft with hl | ⟨q, hq, hsq⟩
    · rcases rough_or_square hright with hr | ⟨q, hq, hsq⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hI, hpPrime, hl, hr⟩))
      · have hroot : q ∈ roots :=
          Finset.mem_Icc.mpr ⟨hq.one_lt.le, Nat.le_sqrt.mpr (by omega)⟩
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, hroot, by omega⟩)
    · have hroot : q ∈ roots :=
        Finset.mem_Icc.mpr ⟨hq.one_lt.le, Nat.le_sqrt.mpr (by omega)⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨q, hroot, by omega⟩))
  have hroots : roots.card = N.sqrt := by simp [roots]
  have hl : leftSquares.card ≤ roots.card := Finset.card_image_le
  have hr : rightSquares.card ≤ roots.card := Finset.card_image_le
  have h₁ := Finset.card_le_card subset
  have h₂ := Finset.card_union_le (candidates roughTwo N ∪ leftSquares) rightSquares
  have h₃ := Finset.card_union_le (candidates roughTwo N) leftSquares
  omega

def rough (N m : ℕ) : Prop := 1 < m ∧ N < m.minFac ^ 12

def compositeCofactor (m : ℕ) : Prop := ¬ m.Prime ∧ ¬ (m / m.minFac).Prime

private theorem rough_classification {N m : ℕ} (h : rough N m) :
    roughTwoWithSquares N m ∨ compositeCofactor m := by
  by_cases hp : m.Prime
  · exact Or.inl (Or.inl hp)
  by_cases hr : (m / m.minFac).Prime
  · have hq := Nat.minFac_prime (show m ≠ 1 from ne_of_gt h.1)
    have hqr := Nat.minFac_le_of_dvd hr.two_le (Nat.div_dvd_of_dvd (Nat.minFac_dvd m))
    exact Or.inl (Or.inr ⟨m.minFac, m / m.minFac, hq, hr, hqr, h.2,
      (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm⟩)
  · exact Or.inr ⟨hp, hr⟩

noncomputable def cofactorExceptions (s : Finset ℕ) (shift : ℕ → ℕ) : Finset ℕ := by
  classical
  exact s.filter (fun p => compositeCofactor (shift p))

/-- A finite lower-sieve criterion. Each cofactor error retains both roughness conditions. -/
theorem joint_sieve_bound {N : ℕ} (hN : 6 ≤ N) :
    let s := candidates rough N
    s.card ≤ (candidates roughTwo N).card + 2 * N.sqrt +
      (cofactorExceptions s (fun p => p + 2)).card +
      (cofactorExceptions s (fun p => N - p)).card := by
  classical
  let s := candidates rough N
  let leftBad := cofactorExceptions s (fun p => p + 2)
  let rightBad := cofactorExceptions s (fun p => N - p)
  have sub : s ⊆ (candidates roughTwoWithSquares N ∪ leftBad) ∪ rightBad := by
    intro p hp
    obtain ⟨hI, hprime, hleft, hright⟩ := Finset.mem_filter.mp hp
    rcases rough_classification hleft with hl | hl
    · rcases rough_classification hright with hr | hr
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hI, hprime, hl, hr⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hr⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hl⟩))
  change s.card ≤ (candidates roughTwo N).card + 2 * N.sqrt + leftBad.card + rightBad.card
  have h₁ := Finset.card_le_card sub
  have h₂ := Finset.card_union_le (candidates roughTwoWithSquares N ∪ leftBad) rightBad
  have h₃ := Finset.card_union_le (candidates roughTwoWithSquares N) leftBad
  have h₄ := square_loss hN
  omega

/-- Local admissibility of the three linear forms, with the two candidate residues explicit. -/
theorem admissible_iff (N : ℕ) :
    (∀ q : ℕ, q.Prime → ∃ a : ℕ, a < q ∧ a % q ≠ 0 ∧
      (a + 2) % q ≠ 0 ∧ a % q ≠ N % q) ↔ N % 6 = 0 ∨ N % 6 = 4 := by
  constructor
  · intro h
    obtain ⟨a, ha, h₁, h₂, h₃⟩ := h 2 Nat.prime_two
    obtain ⟨b, hb, h₄, h₅, h₆⟩ := h 3 Nat.prime_three
    omega
  · intro h q hq
    have hmin := hq.two_le
    by_cases h2 : q = 2
    · subst q
      exact ⟨1, by decide, by decide, by decide, by omega⟩
    by_cases h3 : q = 3
    · subst q
      exact ⟨2, by decide, by decide, by decide, by omega⟩
    have h4 : q ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hq
    have hq5 : 5 ≤ q := by omega
    by_cases hN : N % q = 1
    · refine ⟨2, by omega, ?_, ?_, ?_⟩ <;>
        simp [Nat.mod_eq_of_lt (show 2 < q by omega), Nat.mod_eq_of_lt (show 4 < q by omega), hN]
    · refine ⟨1, by omega, ?_, ?_, ?_⟩ <;>
        simp [Nat.mod_eq_of_lt (show 1 < q by omega), Nat.mod_eq_of_lt (show 3 < q by omega),
          Ne.symm hN]

end DoubleChen

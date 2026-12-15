import ModError
import BoundAP

namespace JointChen
open DoubleChen.PrimeSieve Finset
noncomputable section
open scoped Classical

def bandSet (N : ℕ) := (DoubleChen.PrimeSieve.base N).filter fun p =>
  ∀ q : ℕ, q.Prime → 5 ≤ q → q < cut N → ¬ q ∣ shiftProduct N p

def logMass (S : Finset ℕ) := ∑ p ∈ S, Real.log p

def side (N : ℕ) (b : Bool) (p : ℕ) : ℕ := if b then p+2 else N-p
def rowHits (N : ℕ) (b : Bool) (d : ℕ) := (bandSet N).filter fun p => d ∣ side N b p
def heavy (N : ℕ) (b : Bool) :=
  (bandSet N).filter fun p => 8 ≤ (side N b p).primeFactors.card
def retained (N : ℕ) := bandSet N \ (heavy N true ∪ heavy N false)

variable {N p d : ℕ}

theorem band_data (hp : p ∈ bandSet N) :
    N/3 < p ∧ p ≤ 2*N/3 ∧ p.Prime ∧ p%6=5 := by
  obtain ⟨hi,hpr,h5⟩ := mem_filter.mp (mem_filter.mp hp).1
  exact ⟨(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2,hpr,h5⟩

theorem band_side (ha : N%6=0 ∨ N%6=4) (hp : p ∈ bandSet N) (b : Bool) :
    sift N (side N b p) := by
  obtain ⟨_,hu,_,h5⟩ := band_data hp
  intro q hq hd
  have hq2 := hq.two_le
  have hq5 : 5≤q := by
    by_contra! hlt
    have : q=2 ∨ q=3 ∨ q=4 := by omega
    rcases this with rfl|rfl|rfl
    · cases b <;> simp only [side,Bool.false_eq_true,↓reduceIte] at hd <;> omega
    · cases b <;> simp only [side,Bool.false_eq_true,↓reduceIte] at hd <;> omega
    · exact (by decide : ¬ Nat.Prime 4) hq
  have hdiv : q ∣ shiftProduct N p := by
    cases b
    · exact dvd_mul_of_dvd_right hd _
    · exact dvd_mul_of_dvd_left hd _
  exact lt_of_not_ge fun h => (mem_filter.mp hp).2 q hq hq5 (below_cut_iff.mpr h) hdiv

theorem band_rough (_hN : 12≤N) (ha : N%6=0 ∨ N%6=4) :
    bandSet N ⊆ DoubleChen.candidates DoubleChen.rough N := by
  intro p hp
  obtain ⟨hl,hu,hpr,_⟩ := band_data hp
  have hs (b) : DoubleChen.rough N (side N b p) := by
    have hm : 1 < side N b p := by cases b <;> simp [side]; omega
    exact ⟨hm,band_side ha hp b _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _)⟩
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl.le,hu⟩,hpr,hs true,hs false⟩

theorem row_congruent {p' : ℕ} {b : Bool} (hp : p ∈ rowHits N b d)
    (hp' : p' ∈ rowHits N b d) : Nat.ModEq d p p' := by
  obtain ⟨hp0,h⟩ := mem_filter.mp hp
  obtain ⟨hp1,h'⟩ := mem_filter.mp hp'
  have he := (Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr h').symm
  cases b
  · have hu := (band_data hp0).2.1
    have hu' := (band_data hp1).2.1
    apply Nat.ModEq.add_left_cancel he
    change Nat.ModEq d (N-p+p) (N-p'+p')
    rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)]
  · exact Nat.ModEq.add_right_cancel' 2 he

theorem row_prime_coprime {b : Bool} (hp : p ∈ rowHits N b d) (hd : d ∈ tripleModuli N)
    (h6 : 6*d≤N) : p.Coprime d := by
  obtain ⟨hl,_,hpr,_⟩ := band_data (mem_filter.mp hp).1
  apply hpr.coprime_iff_not_dvd.mpr
  intro h
  have := Nat.le_of_dvd (triple_mod_props hd).1 h
  omega

theorem mass_mono {S T : Finset ℕ} (hs : S ⊆ T) : logMass S ≤ logMass T :=
  sum_le_sum_of_subset_of_nonneg hs fun p _ _ => Real.log_natCast_nonneg p

theorem mass_nn (S : Finset ℕ) : 0 ≤ logMass S := sum_nonneg fun p _ => Real.log_natCast_nonneg p

theorem heavy_dominated (_hN : 12≤N) (ha : N%6=0 ∨ N%6=4) (b : Bool) :
    35 * logMass (heavy N b) ≤ ∑ d ∈ tripleModuli N, logMass (rowHits N b d) := by
  let cost (p d : ℕ) := if d ∣ side N b p then Real.log (p:ℝ) else 0
  have hc (p : ℕ) (hp : p ∈ heavy N b) :
      35*Real.log p ≤ ∑ d ∈ tripleModuli N, cost p d := by
    obtain ⟨hp,hh⟩ := mem_filter.mp hp
    obtain ⟨hl,hu,_,_⟩ := band_data hp
    have hs : 0 < side N b p ∧ side N b p ≤ N := by cases b <;> simp [side] <;> omega
    have hn : 35 ≤ ((tripleModuli N).filter fun d => d ∣ side N b p).card :=
      short_divisor_multiplicity hs.1 hs.2 (band_side ha hp b) hh
        (by decide : 1≤3) (by decide) (by decide)
    simp only [cost,←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (Real.log_natCast_nonneg _)
  unfold logMass
  rw [mul_sum]
  apply (sum_le_sum hc).trans
  rw [sum_comm]
  apply sum_le_sum
  intro d hd
  simp only [cost,←sum_filter]
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => Real.log_natCast_nonneg i)
  exact filter_subset_filter _ (filter_subset _ _)

theorem retained_split (N : ℕ) :
    logMass (bandSet N) ≤ logMass (retained N) + logMass (heavy N true) + logMass (heavy N false) := by
  have hs : bandSet N ⊆ retained N ∪ (heavy N true ∪ heavy N false) := by
    intro p hp
    by_cases h : p ∈ heavy N true ∪ heavy N false
    · exact mem_union.mpr (Or.inr h)
    · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hp,h⟩))
  have hu (A B : Finset ℕ) : logMass (A ∪ B) ≤ logMass A + logMass B := by
    have he : logMass (A ∪ B) + logMass (A ∩ B) = logMass A + logMass B := sum_union_inter
    linarith only [he,mass_nn (A ∩ B)]
  linarith only [mass_mono hs,hu (retained N) (heavy N true ∪ heavy N false),
    hu (heavy N true) (heavy N false)]

end
end JointChen

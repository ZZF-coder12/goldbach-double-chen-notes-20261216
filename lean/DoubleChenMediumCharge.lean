import DoubleChenPowerSplit
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod

namespace DoubleChen
open Finset

def mediumPool (N : ℕ) :=
  (Icc 2 N).filter (fun q => q.Prime ∧ N<q^12 ∧ q^3≤N)

def switchedTriple (N m : ℕ) : Prop :=
  ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a≤b ∧ b≤c ∧
    N<a^12 ∧ a^3≤N ∧ N<b^3 ∧ a*b*c=m

/-- Two charges suffice for every composite cofactor. Only the case of one
    medium factor and two prime factors above the cube root needs switching. -/
theorem two_medium_charges {N m : ℕ} (hm : m≤N) (hr : rough N m) (hx : compositeCofactor m) :
    let P := mediumPool N
    2 ≤ (P.filter (fun q => q ∣ m)).card + (P.filter (fun q => q*q ∣ m)).card +
      (by classical exact if switchedTriple N m then 1 else 0 : ℕ) := by
  classical
  let a := m.minFac
  let k := m/a
  let b := k.minFac
  let c := lastCofactor m
  obtain ⟨ha,hb,hab,hbc,hsize,hprod,_⟩ := canonical_factors hr hx
  change a*b*c=m at hprod
  have ha3 : a^3≤N := by
    calc a^3 = a*a*a := by ring
         _ ≤ a*b*c := Nat.mul_le_mul (Nat.mul_le_mul_left a hab) (hab.trans hbc)
         _ ≤ _ := hprod ▸ hm
  have had : a ∣ m := Nat.minFac_dvd m
  have hbd : b ∣ m := ⟨a*c, by rw [← hprod]; ring⟩
  have haP : a ∈ mediumPool N := mem_filter.mpr ⟨mem_Icc.mpr ⟨ha.two_le,
    (Nat.le_of_dvd (by have := hr.1; omega) had).trans hm⟩,ha,hsize,ha3⟩
  let P := mediumPool N
  let D := P.filter (fun q => q ∣ m)
  let R := P.filter (fun q => q*q ∣ m)
  change 2 ≤ D.card + R.card + _
  have haD : a ∈ D := mem_filter.mpr ⟨haP,had⟩
  have h1 : 0<D.card := card_pos.mpr ⟨a,haD⟩
  by_cases hsmall : b^3≤N
  · have hbP : b ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨hb.two_le,
        (Nat.le_of_dvd (by have := hr.1; omega) hbd).trans hm⟩,hb,
        hsize.trans_le (Nat.pow_le_pow_left hab 12),hsmall⟩
    by_cases heq : a=b
    · have haR : a ∈ R := mem_filter.mpr ⟨haP,⟨c,by simpa only [← heq] using hprod.symm⟩⟩
      have h2 := card_pos.mpr (show R.Nonempty from ⟨a,haR⟩)
      omega
    · have hbD : b ∈ D := mem_filter.mpr ⟨hbP,hbd⟩
      have h2 := one_lt_card.mpr ⟨a,haD,b,hbD,heq⟩
      omega
  · have hc2 : 2≤c := hb.two_le.trans hbc
    have hbcmin : b≤c.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : c≠1)).two_le
      ((Nat.minFac_dvd c).trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd k)))
    have hc : c.Prime := by
      by_contra hn
      have hbb : b^2≤c := (Nat.pow_le_pow_left hbcmin 2).trans
        (Nat.minFac_sq_le_self (by omega) hn)
      have hba : b≤a*b := Nat.le_mul_of_pos_left b ha.pos
      exact hsmall (calc b^3 = b*b^2 := by ring
                         _ ≤ a*b*c := Nat.mul_le_mul hba hbb
                         _ ≤ _ := hprod ▸ hm)
    have hs : switchedTriple N m := ⟨a,b,c,ha,hb,hc,hab,hbc,hsize,ha3,Nat.lt_of_not_ge hsmall,hprod⟩
    simp only [ite_eq_left hs]
    omega

noncomputable def mediumCharge (N : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) : ℕ := by
  classical
  exact (∑ q ∈ mediumPool N, (S.filter (fun p => q ∣ f p)).card) +
    (∑ q ∈ mediumPool N, (S.filter (fun p => q*q ∣ f p)).card) +
    (S.filter (fun p => switchedTriple N (f p))).card

theorem cofactor_medium_charge {N : ℕ} (S : Finset ℕ) (f : ℕ → ℕ)
    (hs : ∀ p ∈ S, f p ≤ N ∧ rough N (f p)) :
    2*(cofactorExceptions S f).card ≤ mediumCharge N S f := by
  classical
  let B := cofactorExceptions S f
  let c (p : ℕ) := ((mediumPool N).filter (fun q => q ∣ f p)).card +
    ((mediumPool N).filter (fun q => q*q ∣ f p)).card +
    (if switchedTriple N (f p) then 1 else 0)
  have hb (p) (hp : p ∈ B) : 2≤c p := by
    obtain ⟨hpS,hbad⟩ := mem_filter.mp hp
    exact two_medium_charges (hs p hpS).1 (hs p hpS).2 hbad
  have hx : 2*B.card ≤ ∑ p ∈ S, c p := calc
    _ = ∑ _p ∈ B, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ p ∈ B, c p := sum_le_sum hb
    _ ≤ _ := sum_le_sum_of_subset (filter_subset ..)
  have swap (g : ℕ → ℕ → Prop) [DecidableRel g] :
      (∑ p ∈ S, ((mediumPool N).filter (fun q => g q p)).card) =
      ∑ q ∈ mediumPool N, (S.filter (fun p => g q p)).card := by
    simp only [card_filter]
    exact sum_comm
  change 2*B.card ≤ _
  apply hx.trans_eq
  dsimp [c,mediumCharge]
  rw [sum_add_distrib,sum_add_distrib,swap (fun q p => q ∣ f p),
    swap (fun q p => q*q ∣ f p),card_filter (p:=fun p => switchedTriple N (f p))]

private theorem shape_or_bad {N m : ℕ} (hr : rough N m) :
    roughTwoWithSquares N m ∨ compositeCofactor m := by
  by_cases hp : m.Prime
  · exact Or.inl (Or.inl hp)
  by_cases hc : (m/m.minFac).Prime
  · exact Or.inl (Or.inr ⟨m.minFac,m/m.minFac,Nat.minFac_prime (by have := hr.1; omega),hc,
      Nat.minFac_le_of_dvd hc.two_le (Nat.div_dvd_of_dvd (Nat.minFac_dvd m)),hr.2,
      (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm⟩)
  · exact Or.inr ⟨hp,hc⟩

/-- A simultaneous Chen inequality with both one-sided charges and an exact
    correction for candidates which have a composite cofactor on both sides. -/
theorem fixed_target_medium_charge {N : ℕ} (hN : 6≤N) :
    let S := candidates rough N
    let L := cofactorExceptions S (fun p => p+2)
    let R := cofactorExceptions S (fun p => N-p)
    2*S.card + 2*(L∩R).card ≤ 2*(candidates roughTwo N).card + 4*N.sqrt +
      mediumCharge N S (fun p => p+2) + mediumCharge N S (fun p => N-p) := by
  classical
  intro S L R
  have sub : S ⊆ candidates roughTwoWithSquares N ∪ (L∪R) := by
    intro p hp
    obtain ⟨hi,hpr,hl,hr⟩ := mem_filter.mp hp
    rcases shape_or_bad hl with hleft | hleft
    · rcases shape_or_bad hr with hright | hright
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,hpr,hleft,hright⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hp,hright⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp,hleft⟩))
  have hcover := (card_le_card sub).trans (card_union_le ..)
  have hmeet := card_union_add_card_inter L R
  have hl : 2*L.card ≤ _ := cofactor_medium_charge (N:=N) S (fun p => p+2) (by
    intro p hp
    obtain ⟨hi,_,hl,_⟩ := mem_filter.mp hp
    have hu := (mem_Icc.mp hi).2
    exact ⟨by omega,hl⟩)
  have hr : 2*R.card ≤ _ := cofactor_medium_charge (N:=N) S (fun p => N-p) (by
    intro p hp
    exact ⟨Nat.sub_le ..,(mem_filter.mp hp).2.2.2⟩)
  have hsq := square_loss hN
  omega

end DoubleChen
#print axioms DoubleChen.fixed_target_medium_charge

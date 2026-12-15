import DoubleChen
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

namespace DoubleChen
open Finset

def pairDivisor (m : ℕ) := m.minFac * (m/m.minFac).minFac
def lastCofactor (m : ℕ) := (m/m.minFac) / (m/m.minFac).minFac

theorem canonical_factors {N m : ℕ} (h : rough N m) (hb : compositeCofactor m) :
    let a := m.minFac
    let b := (m/a).minFac
    let c := lastCofactor m
    a.Prime ∧ b.Prime ∧ a≤b ∧ b≤c ∧ N<a^12 ∧
    pairDivisor m*c=m ∧ (¬ c.Prime → pairDivisor m ≤ c) := by
  let a := m.minFac
  let k := m/a
  let b := k.minFac
  let c := k/b
  have ha := Nat.minFac_prime (show m≠1 by have := h.1; omega)
  have hk : a ≤ k := Nat.minFac_le_div (by have := h.1; omega) hb.1
  have hk2 : 2 ≤ k := ha.two_le.trans hk
  have hb' := Nat.minFac_prime (show k≠1 by omega)
  have hkfac : a*k=m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hbfac : b*c=k := Nat.mul_div_cancel' (Nat.minFac_dvd k)
  have hbc : b ≤ c := Nat.minFac_le_div (by omega) hb.2
  have hab : a ≤ b := Nat.minFac_le_of_dvd hb'.two_le
    ((Nat.minFac_dvd k).trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd m)))
  refine ⟨ha,hb',hab,hbc,h.2,by change a*b*c=m; rwa [Nat.mul_assoc,hbfac],?_⟩
  intro hc
  have hc2 : 2 ≤ c := hb'.two_le.trans hbc
  have hmin : b ≤ c.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (show c≠1 by omega)).two_le
    ((Nat.minFac_dvd c).trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd k)))
  change a*b ≤ c
  exact (Nat.mul_le_mul (hab.trans hmin) hmin).trans
    (by simpa only [sq] using Nat.minFac_sq_le_self (by omega : 0<c) hc)

noncomputable def shortModuli (N : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N.sqrt).filter (fun d => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a≤b ∧ N<a^12 ∧ d=a*b)

def switchPrimes (N : ℕ) := (Icc 2 N.sqrt).filter (fun q => q.Prime ∧ N<q^12)

/-- Once the two least factors have product above sqrt N the remaining cofactor is prime.
    The long branch can be indexed by that single prime, also at most sqrt N. -/
theorem short_or_switch {N m : ℕ} (hm : m≤N) (h : rough N m) (hb : compositeCofactor m) :
    (pairDivisor m ∈ shortModuli N ∧ pairDivisor m ∣ m) ∨
    (lastCofactor m ∈ switchPrimes N ∧ N < (pairDivisor m)^2 ∧
      ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a≤b ∧ b≤lastCofactor m ∧
        N<a^12 ∧ a*b=pairDivisor m ∧ a*b*lastCofactor m=m) := by
  classical
  obtain ⟨ha,hb',hab,hbc,hs,he,hcomp⟩ := canonical_factors h hb
  let d := pairDivisor m
  let c := lastCofactor m
  have hdpos : 0<d := Nat.mul_pos ha.pos hb'.pos
  have hdc : d*c=m := he
  by_cases hd : d^2≤N
  · left
    exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hdpos,Nat.le_sqrt.mpr (by simpa [sq] using hd)⟩,
      _,_,ha,hb',hab,hs,rfl⟩,⟨c,hdc.symm⟩⟩
  · have hcd : c<d := by
      by_contra! hh
      exact hd ((by simpa [sq] using Nat.mul_le_mul_left d hh : d^2≤d*c).trans (hdc ▸ hm))
    have hc : c.Prime := by by_contra hn; exact hcd.not_ge (hcomp hn)
    have hcS : c ≤ N.sqrt := Nat.le_sqrt.mpr ((Nat.mul_le_mul_right c hcd.le).trans (hdc ▸ hm))
    right
    exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hc.two_le,hcS⟩,hc,hs.trans_le (Nat.pow_le_pow_left (hab.trans hbc) 12)⟩,
      Nat.lt_of_not_ge hd,_,_,ha,hb',hab,hbc,hs,rfl,he⟩

noncomputable def switchFiber (N r : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) := by
  classical
  exact S.filter (fun p => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a≤b ∧ b≤r ∧
    N<a^12 ∧ N<(a*b)^2 ∧ a*b*r=f p)

/-- All candidates still satisfy both original roughness conditions when this is
    applied with S = candidates rough N. Repeated factors are allowed in the charge. -/
theorem cofactor_charge (N : ℕ) (S : Finset ℕ) (f : ℕ → ℕ)
    (hm : ∀ p ∈ S, f p ≤ N ∧ rough N (f p)) :
    (cofactorExceptions S f).card ≤
      (∑ d ∈ shortModuli N, (S.filter (fun p => d ∣ f p)).card) +
      ∑ r ∈ switchPrimes N, (switchFiber N r S f).card := by
  classical
  let A := (shortModuli N).biUnion (fun d => S.filter (fun p => d ∣ f p))
  let B := (switchPrimes N).biUnion (fun r => switchFiber N r S f)
  have hs : cofactorExceptions S f ⊆ A ∪ B := by
    intro p hp
    obtain ⟨hp',hbad⟩ := mem_filter.mp hp
    obtain ⟨hle,hr⟩ := hm p hp'
    rcases short_or_switch hle hr hbad with ⟨hd,hdiv⟩ | ⟨hc,hl,a,b,ha,hb,hab,hbc,hpow,heq,hprod⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨_,hd,mem_filter.mpr ⟨hp',hdiv⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨_,hc,mem_filter.mpr
        ⟨hp',a,b,ha,hb,hab,hbc,hpow,heq ▸ hl,hprod⟩⟩)
  exact (card_le_card hs).trans ((card_union_le A B).trans (Nat.add_le_add card_biUnion_le card_biUnion_le))

noncomputable def totalCharge (N : ℕ) (f : ℕ → ℕ) := by
  classical
  let S := candidates rough N
  exact (∑ d ∈ shortModuli N, (S.filter (fun p => d ∣ f p)).card) +
    ∑ r ∈ switchPrimes N, (switchFiber N r S f).card

theorem fixed_target_charge {N : ℕ} (hN : 6≤N) :
    (candidates rough N).card ≤ (candidates roughTwo N).card + 2*N.sqrt +
      totalCharge N (fun p => p+2) + totalCharge N (fun p => N-p) := by
  classical
  have left := cofactor_charge N (candidates rough N) (fun p => p+2) (by
    intro p hp
    obtain ⟨hi,_,hl,_⟩ := mem_filter.mp hp
    have hu := (mem_Icc.mp hi).2
    exact ⟨by omega,hl⟩)
  have right := cofactor_charge N (candidates rough N) (fun p => N-p) (by
    intro p hp
    exact ⟨Nat.sub_le ..,(mem_filter.mp hp).2.2.2⟩)
  exact (joint_sieve_bound hN).trans (Nat.add_le_add (Nat.add_le_add_left left _) right)

end DoubleChen

#print axioms DoubleChen.fixed_target_charge

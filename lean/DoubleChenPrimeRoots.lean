import DoubleChenAP
import Mathlib.Data.ZMod.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.SetTheory.Cardinal.Finite

namespace DoubleChen.PrimeSieve
open Finset

/-- Roots of the two shift conditions among the reduced classes for the base prime. -/
def Root (N d : ℕ) := {x : ZMod d // IsUnit x ∧ (x+2)*((N:ZMod d)-x)=0}
noncomputable def rootCount (N d : ℕ) := Nat.card (Root N d)
noncomputable def nuVal (N q : ℕ) : ℝ := (rootCount N q:ℝ)/q.totient

theorem rootCount_mul (N a b : ℕ) (hab : a.Coprime b) :
    rootCount N (a*b) = rootCount N a * rootCount N b := by
  let e := ZMod.chineseRemainder hab
  have eqv : Root N (a*b) ≃ Root N a × Root N b := by
    apply (Equiv.subtypeEquiv e.toEquiv ?_).trans Equiv.subtypeProdEquivProd
    intro x
    have hu : IsUnit x ↔ IsUnit (e x).1 ∧ IsUnit (e x).2 := by
      rw [← Prod.isUnit_iff]
      exact ⟨fun hu => hu.map e.toRingHom,fun hu => by simpa using hu.map e.symm.toRingHom⟩
    have h := e.injective.eq_iff (a := (x+2)*((N:ZMod (a*b))-x)) (b:=0)
    change (IsUnit x ∧ _) ↔ (IsUnit (e x).1 ∧ _) ∧ (IsUnit (e x).2 ∧ _)
    rw [hu]
    have hh : (x+2)*((N:ZMod (a*b))-x)=0 ↔
        ((e x).1+2)*((N:ZMod a)-(e x).1)=0 ∧ ((e x).2+2)*((N:ZMod b)-(e x).2)=0 := by
      have h1 : (2:ZMod a × ZMod b).1=2 := by
        change (((2:ℕ):ZMod a × ZMod b)).1=_
        rw [Prod.fst_natCast]; rfl
      have h2 : (2:ZMod a × ZMod b).2=2 := by
        change (((2:ℕ):ZMod a × ZMod b)).2=_
        rw [Prod.snd_natCast]; rfl
      simpa only [map_mul,map_add,map_sub,map_natCast,map_ofNat,map_zero,Prod.ext_iff,
        Prod.mul_def,Prod.add_def,Prod.sub_def,Prod.fst_natCast,Prod.snd_natCast,
        Prod.fst_zero,Prod.snd_zero,h1,h2] using h.symm
    tauto
  exact (Nat.card_congr eqv).trans (Nat.card_prod ..)

@[simp] theorem rootCount_one (N : ℕ) : rootCount N 1=1 := by
  let e : Root N 1 ≃ ZMod 1 := Equiv.subtypeUnivEquiv (fun x => by
    refine ⟨?_,Subsingleton.elim ..⟩
    exact (Subsingleton.elim x 1) ▸ isUnit_one)
  exact (Nat.card_congr e).trans (Nat.card_zmod 1)

theorem rootCount_le_two {N q : ℕ} (hp : q.Prime) : rootCount N q ≤ 2 := by
  classical
  letI : Fact q.Prime := ⟨hp⟩
  let U : Finset (ZMod q) := {-2,(N:ZMod q)}
  have mem (x : Root N q) : x.val∈U := by
    rcases mul_eq_zero.mp x.property.2 with h|h
    · exact mem_insert_self .. |> fun hh => (eq_neg_of_add_eq_zero_left h) ▸ hh
    · exact mem_insert_of_mem (mem_singleton.mpr (sub_eq_zero.mp h).symm)
  let incl (x : Root N q) : ↥U := ⟨x.val,mem x⟩
  have hinj : Function.Injective incl := fun a b h => Subtype.ext (congrArg (fun z : ↥U => z.val) h)
  have H := Nat.card_le_card_of_injective incl hinj
  have hU : U.card≤2 := (card_insert_le ..).trans (by simp)
  exact H.trans ((Nat.card_eq_fintype_card.trans (Fintype.card_coe U)).le.trans hU)

theorem nuVal_nonneg {n r : ℕ} (_h5 : 5≤r) : 0≤nuVal n r := by unfold nuVal; positivity
theorem nuVal_le_two_div {n r : ℕ} (hr : r.Prime) (h5 : 5≤r) :
    nuVal n r ≤ 2/((r:ℝ)-2) := by
  have h : (5:ℝ)≤r := by exact_mod_cast h5
  unfold nuVal
  rw [Nat.totient_prime hr,Nat.cast_sub hr.one_le,Nat.cast_one]
  exact (div_le_div_of_nonneg_right (by exact_mod_cast rootCount_le_two (N:=n) hr) (by linarith)).trans
    (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith))

end DoubleChen.PrimeSieve

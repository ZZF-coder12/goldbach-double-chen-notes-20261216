import DoubleChenPrimeRows

/-!
Additional fixed congruence for the two-dimensional sieve. This argument
extends DoubleChenPrimeRows by wenan4 (Apache-2.0), at
https://gist.github.com/wenan4/f180ef8cece99b59eddb858e07cefe4d .
We keep the extra modulus separate from the divisibility condition so
its prime factors contribute no factor 2 to the density or error.
-/

namespace DoubleChen.PrimeSieve
open Finset
noncomputable section

def ProgressionGRH : Prop := ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
  0<s.re → s.re<1 → DirichletCharacter.LFunction χ s=0 → s.re=1/2

def classBase (N d a : ℕ) := (base N).filter fun p => Nat.ModEq d p a

def classRow (N d a k : ℕ) : ℝ :=
  ∑ p ∈ (classBase N d a).filter (fun p => k ∣ shiftProduct N p), Real.log p

theorem class_row_discrepancy (hGRH : ProgressionGRH) :
    ∃ C : ℝ, 0<C ∧ ∀ N d a k : ℕ, 12≤N → 1≤Real.log N →
      0<d → 0<k → 6*d*k≤N → Nat.Coprime 6 d → Nat.Coprime a d →
      Nat.Coprime (6*d) k → Squarefree k →
      |classRow N d a k - density N k*(mainMass N/d.totient)| ≤
        2^k.primeFactors.card*(C*Real.sqrt N*(Real.log N)^2) := by
  classical
  obtain ⟨C,hC,hAP⟩ := last_prime_error hGRH
  refine ⟨C,hC,?_⟩
  intro N d a k hN hlog hd hk hNk h6 ha hcop hsq
  letI : NeZero k := ⟨hk.ne'⟩
  let L := N/3
  let U := 2*N/3
  let J := (univ : Finset (ZMod k)).filter (fun x => IsUnit x ∧ (x+2)*((N:ZMod k)-x)=0)
  let S := (classBase N d a).filter (fun p => k ∣ shiftProduct N p)
  let u := (Nat.chineseRemainder h6 5 a).val
  let b (x : ZMod k) := (Nat.chineseRemainder hcop u x.val).val
  obtain ⟨hu6,hud⟩ := (Nat.chineseRemainder h6 5 a).property
  have hu : u.Coprime (6*d) :=
    Nat.coprime_mul_iff_right.mpr ⟨hu6.gcd_eq.trans (by decide),hud.gcd_eq.trans ha⟩
  have rc : J.card=rootCount N k := by
    unfold rootCount Root
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hunit {p : ℕ} (hi : p∈Ioc L U) (hpp : p.Prime) : IsUnit (p:ZMod k) := by
    have hl := (mem_Ioc.mp hi).1
    apply (ZMod.isUnit_iff_coprime ..).mpr
    apply hpp.coprime_iff_not_dvd.mpr
    intro h
    have := Nat.le_of_dvd hk h
    have hmin : 6*k ≤ N :=
      (Nat.mul_le_mul_right k (show 6 ≤ 6*d by omega)).trans hNk
    dsimp [L] at hl
    omega
  have getroot (p : ℕ) (hp : p∈S) : (p:ZMod k)∈J := by
    obtain ⟨h,hh⟩ := mem_filter.mp hp
    obtain ⟨hi,hp',_⟩ := mem_filter.mp (mem_filter.mp h).1
    have hu' := (mem_Ioc.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,hunit hi hp',(root_iff (by omega)).mp hh⟩
  have hc (x : ZMod k) (hx : x∈J) : (b x).Coprime (6*d*k) := by
    obtain ⟨h1,h2⟩ := (Nat.chineseRemainder hcop u x.val).property
    have hh := (mem_filter.mp hx).2.1
    have hxu : x.val.Coprime k := (ZMod.isUnit_iff_coprime ..).mp (by simpa using hh)
    exact Nat.coprime_mul_iff_right.mpr ⟨h1.gcd_eq.trans hu,h2.gcd_eq.trans hxu⟩
  have eqclass (x : ZMod k) (p : ℕ) :
      Nat.ModEq (6*d*k) p (b x) ↔ (p%6=5 ∧ Nat.ModEq d p a) ∧ (p:ZMod k)=x := by
    obtain ⟨h1,h2⟩ := (Nat.chineseRemainder hcop u x.val).property
    rw [←Nat.modEq_and_modEq_iff_modEq_mul hcop]
    have eqd : Nat.ModEq k p x.val ↔ (p:ZMod k)=x := by
      rw [←ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
    constructor
    · rintro ⟨h,h'⟩
      obtain ⟨h₆,hd'⟩ := (Nat.modEq_and_modEq_iff_modEq_mul h6).mpr (h.trans h1)
      exact ⟨⟨h₆.trans hu6,hd'.trans hud⟩,eqd.mp (h'.trans h2)⟩
    · rintro ⟨⟨h,h'⟩,he⟩
      have hpu : Nat.ModEq (6*d) p u :=
        (Nat.modEq_and_modEq_iff_modEq_mul h6).mp
          ⟨(show Nat.ModEq 6 p 5 from h).trans hu6.symm,h'.trans hud.symm⟩
      exact ⟨hpu.trans h1.symm,(eqd.mpr he).trans h2.symm⟩
  have massEq : classRow N d a k=∑ x∈J, lastPrimeMass (6*d*k) (b x) L U := by
    change (∑ p∈S,Real.log (p:ℝ))=_
    rw [←sum_fiberwise_of_maps_to getroot (fun p : ℕ => Real.log (p:ℝ))]
    apply sum_congr rfl
    intro x hx
    apply sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [S,classBase,base,mem_filter]
    constructor
    · rintro ⟨⟨⟨⟨hi,hp,hm⟩,hpa⟩,_⟩,hx'⟩
      exact ⟨⟨hi,(eqclass x p).mpr ⟨⟨hm,hpa⟩,hx'⟩⟩,hp⟩
    · rintro ⟨⟨hi,hm⟩,hp⟩
      obtain ⟨⟨h5,hpa⟩,heq⟩ := (eqclass x p).mp hm
      have hub := (mem_Ioc.mp hi).2
      dsimp [U] at hub
      exact ⟨⟨⟨⟨hi,hp,h5⟩,hpa⟩,(root_iff (by omega)).mpr (heq ▸ (mem_filter.mp hx).2.2)⟩,heq⟩
  let M := ((U:ℝ)-L)/(6*d*k).totient
  have mainEq : (∑ _x∈J,M)=density N k*(mainMass N/d.totient) := by
    simp only [sum_const,nsmul_eq_mul,rc]
    dsimp [M,U,L,density,mainMass]
    rw [Nat.totient_mul hcop,Nat.totient_mul h6,show Nat.totient 6=2 by decide]
    push_cast
    ring
  rw [massEq,←mainEq,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  have hbound (x) (hx:x∈J) : |lastPrimeMass (6*d*k) (b x) L U - M|≤C*Real.sqrt U*(Real.log N)^2 :=
    hAP N _ _ _ _ (by positivity) hNk (hc x hx) (by dsimp [L]; omega) (by dsimp [L,U]; omega)
      (by dsimp [U]; omega) hlog
  apply (sum_le_sum hbound).trans
  simp only [sum_const,nsmul_eq_mul,rc]
  have huN : (U:ℝ)≤N := by exact_mod_cast (show U≤N by dsimp [U]; omega)
  have hcount : (rootCount N k:ℝ) ≤ (2:ℝ)^k.primeFactors.card := by
    exact_mod_cast squarefree_root_bound N k hsq
  gcongr

end
end DoubleChen.PrimeSieve

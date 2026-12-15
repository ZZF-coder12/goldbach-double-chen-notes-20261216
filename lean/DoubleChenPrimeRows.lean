/- Derived from wenan4, https://gist.github.com/wenan4/f180ef8cece99b59eddb858e07cefe4d
   Apache-2.0. Local change: expose the quantitative auxiliary estimates. -/
import DoubleChenPrimeRoots
import DoubleChenLastPrime

namespace DoubleChen.PrimeSieve
open Finset

def base (N : ℕ) := (Ioc (N/3) (2*N/3)).filter (fun p => p.Prime ∧ p%6=5)
def shiftProduct (N p : ℕ) := (p+2)*(N-p)
noncomputable def row (N d : ℕ) : ℝ :=
  ∑ p ∈ (base N).filter (fun p => d∣shiftProduct N p), Real.log p
noncomputable def mainMass (N : ℕ) := (((2*N/3:ℕ):ℝ)-((N/3:ℕ):ℝ))/2
noncomputable def density (N d : ℕ) : ℝ := (rootCount N d:ℝ)/d.totient

theorem density_mul (N : ℕ) {d e : ℕ} (hc : d.Coprime e) :
    density N (d*e)=density N d*density N e := by
  unfold density; rw [rootCount_mul N d e hc,Nat.totient_mul hc]; push_cast; ring

theorem squarefree_density (N d : ℕ) (hd : Squarefree d) :
    density N d=∏ q∈d.primeFactors,nuVal N q := by
  have aux (s : Finset ℕ) (hs : ∀ p∈s,p.Prime) :
      density N (∏ p∈s,p)=∏ p∈s,nuVal N p := by
    induction s using Finset.induction_on with
    | empty => simp [density]
    | insert p s hps ih =>
      have hp := hs p (mem_insert_self ..)
      have hcop : p.Coprime (∏ q∈s,q) := Nat.Coprime.prod_right (fun q hq =>
        (Nat.coprime_primes hp (hs q (mem_insert_of_mem hq))).mpr (fun h => hps (h ▸ hq)))
      rw [prod_insert hps,prod_insert hps,density_mul N hcop,ih (fun q hq => hs q (mem_insert_of_mem hq))]
      rfl
  simpa only [Nat.prod_primeFactors_of_squarefree hd] using
    aux d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

theorem squarefree_root_bound (N d : ℕ) (hd : Squarefree d) :
    rootCount N d≤2^d.primeFactors.card := by
  have aux (s : Finset ℕ) (hs : ∀ p∈s,p.Prime) : rootCount N (∏ p∈s,p)≤2^s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert p s hps ih =>
      have hp := hs p (mem_insert_self ..)
      have hc := Nat.Coprime.prod_right (fun q hq =>
        (Nat.coprime_primes hp (hs q (mem_insert_of_mem hq))).mpr (fun h => hps (h ▸ hq)))
      rw [prod_insert hps,rootCount_mul N _ _ hc,card_insert_of_notMem hps,pow_succ']
      exact Nat.mul_le_mul (rootCount_le_two hp) (ih (fun q hq => hs q (mem_insert_of_mem hq)))
  simpa only [Nat.prod_primeFactors_of_squarefree hd] using
    aux d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

theorem root_iff {N p d : ℕ} (hpN : p≤N) :
    d∣shiftProduct N p ↔ ((p:ZMod d)+2)*((N:ZMod d)-p)=0 := by
  unfold shiftProduct
  rw [←Nat.cast_sub hpN,←Nat.cast_ofNat (R:=ZMod d) (n:=2),←Nat.cast_add,←Nat.cast_mul,ZMod.natCast_eq_zero_iff]

theorem prime_row_discrepancy
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0<s.re → s.re<1 → DirichletCharacter.LFunction χ s=0 → s.re=1/2) :
    ∃ C : ℝ, 0<C ∧ ∀ N d : ℕ, 12≤N → 1≤Real.log N → 0<d → 6*d≤N →
      Nat.Coprime 6 d → Squarefree d →
      |row N d - density N d*mainMass N| ≤ 2^d.primeFactors.card*(C*Real.sqrt N*(Real.log N)^2) := by
  classical
  obtain ⟨C,hC,hAP⟩ := last_prime_error hGRH
  refine ⟨C,hC,?_⟩
  intro N d hN hlog hd hdN h6 hsq
  letI : NeZero d := ⟨hd.ne'⟩
  let L := N/3
  let U := 2*N/3
  let J := (univ : Finset (ZMod d)).filter (fun x => IsUnit x ∧ (x+2)*((N:ZMod d)-x)=0)
  let S := (base N).filter (fun p => d∣shiftProduct N p)
  let a (x : ZMod d) := (Nat.chineseRemainder h6 5 x.val).val
  have rc : J.card=rootCount N d := by
    unfold rootCount Root; rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hunit {p : ℕ} (hi : p∈Ioc L U) (hpp : p.Prime) : IsUnit (p:ZMod d) := by
    have hl := (mem_Ioc.mp hi).1
    apply (ZMod.isUnit_iff_coprime ..).mpr
    apply hpp.coprime_iff_not_dvd.mpr
    intro h
    have := Nat.le_of_dvd hd h
    dsimp [L] at hl
    omega
  have getroot (p : ℕ) (hp : p∈S) : (p:ZMod d)∈J := by
    obtain ⟨h,hh⟩ := mem_filter.mp hp
    obtain ⟨hi,hp',_⟩ := mem_filter.mp h
    have hu := (mem_Ioc.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,hunit hi hp',(root_iff (by omega)).mp hh⟩
  have hc (x : ZMod d) (hx : x∈J) : (a x).Coprime (6*d) := by
    obtain ⟨h1,h2⟩ := (Nat.chineseRemainder h6 5 x.val).property
    have hu := (mem_filter.mp hx).2.1
    have hxu : x.val.Coprime d := (ZMod.isUnit_iff_coprime ..).mp (by simpa using hu)
    exact Nat.coprime_mul_iff_right.mpr ⟨h1.gcd_eq.trans (by decide),h2.gcd_eq.trans hxu⟩
  have eqclass (x : ZMod d) (p : ℕ) :
      Nat.ModEq (6*d) p (a x) ↔ p%6=5 ∧ (p:ZMod d)=x := by
    obtain ⟨h1,h2⟩ := (Nat.chineseRemainder h6 5 x.val).property
    rw [←Nat.modEq_and_modEq_iff_modEq_mul h6]
    have eqd : Nat.ModEq d p x.val ↔ (p:ZMod d)=x := by rw [←ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
    exact ⟨fun ⟨h,k⟩ => ⟨h.trans h1,eqd.mp (k.trans h2)⟩,fun ⟨h,k⟩ =>
      ⟨(show Nat.ModEq 6 p 5 from h).trans h1.symm,(eqd.mpr k).trans h2.symm⟩⟩
  have massEq : row N d=∑ x∈J, lastPrimeMass (6*d) (a x) L U := by
    change (∑ p∈S,Real.log (p:ℝ))=_
    rw [←sum_fiberwise_of_maps_to getroot (fun p : ℕ => Real.log (p:ℝ))]
    apply sum_congr rfl; intro x hx
    apply sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [S,base,mem_filter]
    constructor
    · rintro ⟨⟨⟨hi,hp,hm⟩,_⟩,hx'⟩
      exact ⟨⟨hi,(eqclass x p).mpr ⟨hm,hx'⟩⟩,hp⟩
    · rintro ⟨⟨hi,hm⟩,hp⟩
      obtain ⟨h5,heq⟩ := (eqclass x p).mp hm
      have hu := (mem_Ioc.mp hi).2
      dsimp [U] at hu
      exact ⟨⟨⟨hi,hp,h5⟩,(root_iff (by omega)).mpr (heq ▸ (mem_filter.mp hx).2.2)⟩,heq⟩
  let M := ((U:ℝ)-L)/(6*d).totient
  have mainEq : (∑ _x∈J,M)=density N d*mainMass N := by
    simp only [sum_const,nsmul_eq_mul,rc]
    dsimp [M,U,L,density,mainMass]
    rw [Nat.totient_mul h6,show Nat.totient 6=2 by decide,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [massEq,←mainEq,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  have hbound (x) (hx:x∈J) : |lastPrimeMass (6*d) (a x) L U - M|≤C*Real.sqrt U*(Real.log N)^2 :=
    hAP N _ _ _ _ (by positivity) hdN (hc x hx) (by dsimp [L]; omega) (by dsimp [L,U]; omega)
      (by dsimp [U]; omega) hlog
  apply (sum_le_sum hbound).trans
  simp only [sum_const,nsmul_eq_mul,rc]
  have huN : (U:ℝ)≤N := by exact_mod_cast (show U≤N by dsimp [U]; omega)
  have hcount : (rootCount N d:ℝ) ≤ (2:ℝ)^d.primeFactors.card := by exact_mod_cast squarefree_root_bound N d hsq
  gcongr

end DoubleChen.PrimeSieve

import DoubleChenPrimeRows
import HitMass

/-! Local densities for switching the base point among p, p+2 and N-p.
The CRT argument follows DoubleChenPrimeRoots by wenan4 (Apache-2.0),
https://gist.github.com/wenan4/f180ef8cece99b59eddb858e07cefe4d . -/
namespace JointChen.Switch
open DoubleChen.PrimeSieve Finset
noncomputable section
open scoped Classical

def anchor (N : ℕ) (b : Bool) := if b then 2 else N
def key (N : ℕ) (b : Bool) := if b then 1 else N+1
def RootAt (a c d : ℕ) := { x : ZMod d // IsUnit x ∧ (x-a)*(x-c)=0 }
def countAt (a c d : ℕ) := Nat.card (RootAt a c d)
def difference (x y : ℕ) := x-y+(y-x)
def testAt (N : ℕ) (b : Bool) (q : ℕ) := difference q (anchor N b) * difference q (N+2)

theorem test_side {N p : ℕ} (hp : p ≤ N) (b : Bool) :
    testAt N b (side N b p) = p * (if b then N-p else p+2) := by
  unfold testAt difference anchor side
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> congr 1 <;> omega

theorem key_coprime {N : ℕ} (ha : N%6=0 ∨ N%6=4) (b : Bool) :
    (key N b).Coprime 6 := by
  cases b
  · have he : (N+1)%6=1 ∨ (N+1)%6=5 := by omega
    have ht (a : ℕ) (ha : (N+1)%6=a) (hc : a.Coprime 6) : (N+1).Coprime 6 :=
      (show Nat.ModEq 6 (N+1) a by unfold Nat.ModEq; rw [←ha,Nat.mod_mod]).gcd_eq.trans hc
    exact he.elim (fun h => ht 1 h (by decide)) (fun h => ht 5 h (by decide))
  · exact Nat.coprime_one_left _

theorem key_side {N p : ℕ} (hp : p ≤ N) (h5 : p%6=5) (b : Bool) :
    Nat.ModEq 6 (side N b p) (key N b) := by
  cases b <;> simp only [side,key,Bool.false_eq_true,↓reduceIte,Nat.ModEq] <;> omega

theorem test_iff (N : ℕ) (b : Bool) (d x : ℕ) :
    d ∣ testAt N b x ↔ ((x:ZMod d)-anchor N b)*((x:ZMod d)-(N+2:ℕ)) = 0 := by
  have hd (a : ℕ) : (difference x a : ZMod d) = (x:ZMod d) - a ∨
      (difference x a : ZMod d) = -((x:ZMod d)-a) := by
    rcases le_total x a with ha | ha
    · right
      rw [difference,Nat.sub_eq_zero_of_le ha,zero_add,Nat.cast_sub ha,neg_sub]
    · left
      rw [difference,Nat.sub_eq_zero_of_le ha,add_zero,Nat.cast_sub ha]
  rw [←ZMod.natCast_eq_zero_iff,testAt,Nat.cast_mul]
  rcases hd (anchor N b) with h | h <;> rcases hd (N+2) with k | k <;>
    simp only [h,k,neg_mul,mul_neg,neg_eq_zero,neg_neg]

theorem count_mul (a c : ℕ) {u v : ℕ} (huv : u.Coprime v) :
    countAt a c (u*v) = countAt a c u * countAt a c v := by
  let e := ZMod.chineseRemainder huv
  have eqv : RootAt a c (u*v) ≃ RootAt a c u × RootAt a c v := by
    apply (Equiv.subtypeEquiv e.toEquiv ?_).trans Equiv.subtypeProdEquivProd
    intro x
    have hu : IsUnit x ↔ IsUnit (e x).1 ∧ IsUnit (e x).2 := by
      rw [← Prod.isUnit_iff]
      exact ⟨fun h => h.map e.toRingHom,fun h => by simpa using h.map e.symm.toRingHom⟩
    have h := e.injective.eq_iff (a := (x-a)*(x-c)) (b:=0)
    change (IsUnit x ∧ _) ↔ (IsUnit (e x).1 ∧ _) ∧ (IsUnit (e x).2 ∧ _)
    rw [hu]
    have hh : (x-a)*(x-c)=0 ↔
        ((e x).1-a)*((e x).1-c)=0 ∧ ((e x).2-a)*((e x).2-c)=0 := by
      simpa only [map_mul,map_sub,map_natCast,map_zero,Prod.ext_iff,Prod.mul_def,Prod.sub_def,
        Prod.fst_natCast,Prod.snd_natCast,Prod.fst_zero,Prod.snd_zero] using h.symm
    tauto
  exact (Nat.card_congr eqv).trans (Nat.card_prod ..)

theorem count_one (a c : ℕ) : countAt a c 1 = 1 := by
  let e : RootAt a c 1 ≃ ZMod 1 := Equiv.subtypeUnivEquiv (fun x => by
    refine ⟨?_,Subsingleton.elim ..⟩
    exact (Subsingleton.elim x 1) ▸ isUnit_one)
  exact (Nat.card_congr e).trans (Nat.card_zmod 1)

theorem count_prime (N : ℕ) (b : Bool) {q : ℕ} (hq : q.Prime) :
    countAt (anchor N b) (N+2) q = rootCount N q := by
  letI : Fact q.Prime := ⟨hq⟩
  let U : Finset (ZMod q) := {0,-2,(N:ZMod q)}
  let V : Finset (ZMod q) := {0,(anchor N b:ZMod q),((N+2:ℕ):ZMod q)}
  let S := (univ : Finset (ZMod q)).filter fun x => IsUnit x ∧ (x+2)*((N:ZMod q)-x)=0
  let T := (univ : Finset (ZMod q)).filter fun x =>
    IsUnit x ∧ (x-anchor N b)*(x-((N+2:ℕ):ZMod q))=0
  have hs : insert 0 S = U := by
    ext x
    by_cases hx : x=0
    · simp [U,hx]
    simp only [S,U,mem_insert,mem_filter,mem_univ,true_and,isUnit_iff_ne_zero,Ne,hx,not_false_eq_true,
      false_or,mul_eq_zero,add_eq_zero_iff_eq_neg,sub_eq_zero,mem_singleton,eq_comm (a:=(N:ZMod q))]
  have ht : insert 0 T = V := by
    ext x
    by_cases hx : x=0
    · simp [V,hx]
    simp only [T,V,mem_insert,mem_filter,mem_univ,true_and,isUnit_iff_ne_zero,Ne,hx,not_false_eq_true,
      false_or,mul_eq_zero,sub_eq_zero,mem_singleton]
  have he : V.card = U.card := by
    cases b
    · let f (x : ZMod q) := (N:ZMod q)-x
      have hi : Function.Injective f := by
        intro x y h
        have he := congrArg f h
        simpa [f,sub_sub_cancel] using he
      have hv : V = U.image f := by
        ext x
        simp [V,U,f,anchor] <;> tauto
      rw [hv,card_image_of_injective _ hi]
    · let f (x : ZMod q) := x+2
      have hi : Function.Injective f := fun _ _ h => add_right_cancel h
      have hv : V = U.image f := by
        ext x
        simp [V,U,f,anchor] <;> tauto
      rw [hv,card_image_of_injective _ hi]
  have hc : Nat.card (RootAt (anchor N b) (N+2) q) = T.card := by
    unfold RootAt T
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hd : Nat.card (Root N q) = S.card := by
    unfold Root S
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [←hs,←ht,card_insert_of_notMem (by simp [T]),card_insert_of_notMem (by simp [S])] at he
  exact hc.trans ((Nat.succ.inj he).trans hd.symm)

theorem switched_count (N : ℕ) (b : Bool) {d : ℕ} (hsq : Squarefree d) :
    countAt (anchor N b) (N+2) d = rootCount N d := by
  have aux (s : Finset ℕ) (hs : ∀ p∈s,p.Prime) :
      countAt (anchor N b) (N+2) (∏ p∈s,p) = rootCount N (∏ p∈s,p) := by
    induction s using Finset.induction_on with
    | empty => simp [count_one]
    | insert p s hps ih =>
      have hp := hs p (mem_insert_self ..)
      have hc := Nat.Coprime.prod_right (fun q hq =>
        (Nat.coprime_primes hp (hs q (mem_insert_of_mem hq))).mpr (fun h => hps (h ▸ hq)))
      rw [prod_insert hps,count_mul _ _ hc,rootCount_mul N _ _ hc,count_prime N b hp,
        ih (fun q hq => hs q (mem_insert_of_mem hq))]
  simpa only [Nat.prod_primeFactors_of_squarefree hsq] using
    aux d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

end
end JointChen.Switch

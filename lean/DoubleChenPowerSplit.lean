import DoubleChenCofactorSplit

namespace DoubleChen
open Finset

private theorem five_factor_bound (a b u v w : ℕ) (hab : a≤b) (hbu : b≤u)
    (huv : u≤v) (hvw : v≤w) : (a*b)^5 ≤ (a*b*(u*v*w))^2 := by
  have hpair : a*b ≤ u^2 := by rw [sq]; exact Nat.mul_le_mul (hab.trans hbu) hbu
  have hthree : u^3 ≤ u*v*w := by
    calc u^3 = u*u*u := by ring
         _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left u huv) (huv.trans hvw)
  calc (a*b)^5 = (a*b)^2*(a*b)^3 := by ring
       _ ≤ (a*b)^2*(u^2)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpair 3)
       _ = (a*b)^2*(u^3)^2 := by ring
       _ ≤ (a*b)^2*(u*v*w)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hthree 2)
       _ = _ := by ring

/-- The square-root cutoff can be lowered to N^(2/5) at the cost of handling
    sorted prime quadruples as well as triples in the complementary range. -/
theorem power_split {N m : ℕ} (hm : m≤N) (h : rough N m) (hb : compositeCofactor m) :
    let a := m.minFac
    let b := (m/a).minFac
    let c := lastCofactor m
    a.Prime ∧ b.Prime ∧ a≤b ∧ b≤c ∧ N<a^12 ∧ a*b*c=m ∧
      ((a*b)^5≤N^2 ∨ c.Prime ∨ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ b≤u ∧ u≤v ∧ u*v=c) := by
  let a := m.minFac
  let k := m/a
  let b := k.minFac
  let c := lastCofactor m
  obtain ⟨ha,hb',hab,hbc,hs,hmfac,_⟩ := canonical_factors h hb
  refine ⟨ha,hb',hab,hbc,hs,hmfac,?_⟩
  change (a*b)^5≤N^2 ∨ c.Prime ∨ _
  by_cases hc : c.Prime
  · exact Or.inr (Or.inl hc)
  have hc2 : 2≤c := hb'.two_le.trans hbc
  let u := c.minFac
  let t := c/u
  have hu : u.Prime := Nat.minFac_prime (by omega : c≠1)
  have hkfac : b*c=k := Nat.mul_div_cancel' (Nat.minFac_dvd k)
  have hbu : b≤u := Nat.minFac_le_of_dvd hu.two_le
    ((Nat.minFac_dvd c).trans (show c ∣ k from ⟨b,by rw [← hkfac,Nat.mul_comm]⟩))
  have hut : u≤t := Nat.minFac_le_div (by omega) hc
  have hut' : u*t=c := Nat.mul_div_cancel' (Nat.minFac_dvd c)
  by_cases ht : t.Prime
  · exact Or.inr (Or.inr ⟨u,t,hu,ht,hbu,hut,hut'⟩)
  have hrc : rough N c := ⟨by omega,hs.trans_le (Nat.pow_le_pow_left (hab.trans hbu) 12)⟩
  obtain ⟨_,_,huv,hvw,_,hcprod,_⟩ := canonical_factors hrc ⟨hc,ht⟩
  have h5 := five_factor_bound a b u t.minFac (lastCofactor c) hab hbu huv hvw
  change u*t.minFac*lastCofactor c=c at hcprod
  rw [hcprod,show a*b*c=m from hmfac] at h5
  exact Or.inl (h5.trans (Nat.pow_le_pow_left hm 2))

noncomputable def powerModuli (N : ℕ) := (shortModuli N).filter (fun d => d^5≤N^2)

noncomputable def longProducts (N : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) := by
  classical
  exact S.filter (fun p => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a≤b ∧ N<a^12 ∧ N^2<(a*b)^5 ∧
    ((∃ c : ℕ, c.Prime ∧ b≤c ∧ a*b*c=f p) ∨
      ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ b≤u ∧ u≤v ∧ a*b*(u*v)=f p))

noncomputable def powerCharge (N : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) :=
  (∑ d ∈ powerModuli N, (S.filter (fun p => d ∣ f p)).card) + (longProducts N S f).card

theorem power_charge_bound {N : ℕ} (S : Finset ℕ) (f : ℕ → ℕ)
    (hm : ∀ p ∈ S, f p ≤ N ∧ rough N (f p)) :
    (cofactorExceptions S f).card ≤ powerCharge N S f := by
  classical
  let A := (powerModuli N).biUnion (fun d => S.filter (fun p => d ∣ f p))
  have sub : cofactorExceptions S f ⊆ A ∪ longProducts N S f := by
    intro p hp
    obtain ⟨hpS,hbad⟩ := mem_filter.mp hp
    obtain ⟨hmN,hr⟩ := hm p hpS
    obtain ⟨ha,hb,hab,hbc,hs,he,choice⟩ := power_split hmN hr hbad
    let a := (f p).minFac
    let b := (f p/a).minFac
    let c := lastCofactor (f p)
    change a*b*c=f p at he
    by_cases hsmall : (a*b)^5 ≤ N^2
    · have hpos : 0<a*b := Nat.mul_pos ha.pos hb.pos
      have hroot : a*b ≤ N.sqrt := by
        apply Nat.le_sqrt.mpr
        by_contra! hlt
        have hh := Nat.pow_lt_pow_left hlt (by decide : 2≠0)
        have hpow : ((a*b)*(a*b))^2 ≤ (a*b)^5 := by
          calc _ = (a*b)^4 := by ring
               _ ≤ _ := Nat.pow_le_pow_right hpos (by decide : 4≤5)
        omega
      apply mem_union_left
      apply mem_biUnion.mpr
      refine ⟨a*b,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos,hroot⟩,
        a,b,ha,hb,hab,hs,rfl⟩,hsmall⟩,mem_filter.mpr ⟨hpS,c,he.symm⟩⟩
    · apply mem_union_right
      apply mem_filter.mpr
      refine ⟨hpS,a,b,ha,hb,hab,hs,Nat.lt_of_not_ge hsmall,?_⟩
      rcases choice.resolve_left hsmall with hc | ⟨u,v,hu,hv,hbu,huv,hprod⟩
      · exact Or.inl ⟨c,hc,hbc,he⟩
      · exact Or.inr ⟨u,v,hu,hv,hbu,huv,hprod ▸ he⟩
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right card_biUnion_le _))

theorem fixed_target_power_charge {N : ℕ} (hN : 6≤N) :
    let S := candidates rough N
    S.card ≤ (candidates roughTwo N).card + 2*N.sqrt +
      powerCharge N S (fun p => p+2) + powerCharge N S (fun p => N-p) := by
  classical
  have left := power_charge_bound (N:=N) (candidates rough N) (fun p => p+2) (by
    intro p hp
    obtain ⟨hi,_,hl,_⟩ := mem_filter.mp hp
    have hu := (mem_Icc.mp hi).2
    exact ⟨by omega,hl⟩)
  have right := power_charge_bound (N:=N) (candidates rough N) (fun p => N-p) (by
    intro p hp
    exact ⟨Nat.sub_le ..,(mem_filter.mp hp).2.2.2⟩)
  exact (joint_sieve_bound hN).trans (Nat.add_le_add (Nat.add_le_add_left left _) right)

/-- A quadruple in the long range has all four primes in the strictly smaller
    window (N^(1/10), N^(2/5)). This bound only uses ordering and positivity. -/
theorem long_quad_window {N a b u v : ℕ} (ha : 0<a) (hab : a≤b) (hbu : b≤u) (huv : u≤v)
    (hm : a*b*(u*v)≤N) (hbig : N^2<(a*b)^5) : N<a^10 ∧ v^5<N^2 := by
  let d := a*b
  have hd : 0<d := Nat.mul_pos ha (ha.trans_le hab)
  have hv : 0<v := ((ha.trans_le hab).trans_le hbu).trans_le huv
  have hn : 0<N := (Nat.mul_pos hd (Nat.mul_pos ((ha.trans_le hab).trans_le hbu) hv)).trans_le hm
  have hcube : d^3 ≤ a^2*N := by
    calc d^3 = a^2*(d*(b*b)) := by dsimp [d]; ring
         _ ≤ a^2*N := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left d (Nat.mul_le_mul hbu (hbu.trans huv))).trans hm)
  have h15 : N^6<d^15 := by
    calc N^6 = (N^2)^3 := by ring
         _ < (d^5)^3 := Nat.pow_lt_pow_left hbig (by decide)
         _ = _ := by ring
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a:=N^5)
    calc N*N^5 = N^6 := by ring
         _ < d^15 := h15
         _ = (d^3)^5 := by ring
         _ ≤ (a^2*N)^5 := Nat.pow_le_pow_left hcube 5
         _ = _ := by ring
  · have hprod : d^3*v^2≤N^2 := by
      calc d^3*v^2 = d*(d*v)^2 := by ring
           _ ≤ (u*u)*(d*v)^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (hab.trans hbu) hbu)
           _ = (d*(u*v))^2 := by ring
           _ ≤ _ := Nat.pow_le_pow_left hm 2
    by_contra! h
    have h' : N^4 ≤ v^10 := by
      calc N^4 = (N^2)^2 := by ring
           _ ≤ (v^5)^2 := Nat.pow_le_pow_left h 2
           _ = _ := by ring
    have contra : N^10 < N^10 := calc
      N^10 = N^6*N^4 := by ring
      _ < d^15*N^4 := Nat.mul_lt_mul_of_pos_right h15 (pow_pos hn 4)
      _ ≤ d^15*v^10 := Nat.mul_le_mul_left _ h'
      _ = (d^3*v^2)^5 := by ring
      _ ≤ (N^2)^5 := Nat.pow_le_pow_left hprod 5
      _ = _ := by ring
    exact (lt_irrefl _) contra

end DoubleChen
#print axioms DoubleChen.fixed_target_power_charge
#print axioms DoubleChen.long_quad_window

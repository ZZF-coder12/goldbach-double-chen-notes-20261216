import DoubleChenMediumCharge

namespace DoubleChen
open Finset

private theorem square_step (N t : ℕ) (ht : 0<t) :
    N/((t+1)*(t+1)) + N/(t+1) ≤ N/t := by
  let k := N/((t+1)*(t+1))
  let u := N/(t+1)
  have hk : k*(t+1) ≤ u := (Nat.le_div_iff_mul_le (by omega : 0<t+1)).mpr
    (by rw [Nat.mul_assoc]; exact Nat.div_mul_le_self ..)
  have hkt : k*t≤u := (Nat.mul_le_mul_left k (by omega : t≤t+1)).trans hk
  apply (Nat.le_div_iff_mul_le ht).mpr
  change (k+u)*t≤N
  calc _ = k*t + u*t := Nat.add_mul .. 
       _ ≤ u + u*t := Nat.add_le_add_right hkt _
       _ = u*(t+1) := by ring
       _ ≤ _ := Nat.div_mul_le_self .. 

theorem square_tail (N Z U : ℕ) (hZ : 0<Z) (hZU : Z≤U) :
    (∑ q ∈ Ioc Z U, N/(q*q)) + N/U ≤ N/Z := by
  induction U, hZU using Nat.le_induction with
  | base => simp
  | succ U hZU ih =>
    have hhset : Ioc Z (U+1) = insert (U+1) (Ioc Z U) := by
      ext i
      simp only [mem_Ioc,mem_insert]
      omega
    rw [hhset, sum_insert (by simp)]
    have hh := square_step N U (hZ.trans_le hZU)
    omega

theorem square_incidence_bound {N Z : ℕ} (hZ : 0<Z) (hzN : Z^12≤N)
    (S : Finset ℕ) (f : ℕ → ℕ) (hpos : ∀ p ∈ S, 0<f p ∧ f p≤N)
    (hinj : Set.InjOn f ↑S) :
    (∑ q ∈ mediumPool N, (S.filter (fun p => q*q ∣ f p)).card) ≤ N/Z := by
  have hZN := (Nat.le_self_pow (by decide : 12≠0) Z).trans hzN
  have hrow (q : ℕ) (hq : q ∈ mediumPool N) :
      (S.filter (fun p => q*q ∣ f p)).card ≤ N/(q*q) := by
    have hq0 := (mem_filter.mp hq).2.1.pos
    let d := q*q
    have hd : 0<d := Nat.mul_pos hq0 hq0
    have hmap (p) (hp : p ∈ S.filter (fun p => q*q ∣ f p)) :
        f p/d ∈ Icc 1 (N/d) := by
      obtain ⟨hs,hdiv⟩ := mem_filter.mp hp
      obtain ⟨hf,hN⟩ := hpos p hs
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hf hdiv) hd,Nat.div_le_div_right hN⟩
    have hcard := card_le_card_of_injOn (fun p => f p/d) hmap (by
      intro p hp r hr he
      apply hinj (mem_filter.mp hp).1 (mem_filter.mp hr).1
      have hp' := Nat.mul_div_cancel' (mem_filter.mp hp).2
      have hr' := Nat.mul_div_cancel' (mem_filter.mp hr).2
      exact hp'.symm.trans ((congrArg (fun t => d*t) he).trans hr'))
    simpa [Nat.card_Icc] using hcard
  have hsub : mediumPool N ⊆ Ioc Z N := by
    intro q hq
    obtain ⟨hi,_,hh,_⟩ := mem_filter.mp hq
    exact mem_Ioc.mpr ⟨by
      by_contra! h
      exact hh.not_ge ((Nat.pow_le_pow_left h 12).trans hzN), (mem_Icc.mp hi).2⟩
  exact (sum_le_sum hrow).trans ((sum_le_sum_of_subset hsub).trans
    ((Nat.le_add_right _ _).trans (square_tail N Z N hZ hZN)))

noncomputable def ordinaryAndSwitched (N : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) := by
  classical
  exact (∑ q ∈ mediumPool N, (S.filter (fun p => q ∣ f p)).card) +
    (S.filter (fun p => switchedTriple N (f p))).card

/-- Uniform finite joint lower-sieve criterion. Z may be the integer twelfth root of N. -/
theorem medium_sieve_criterion {N Z : ℕ} (hN : 6≤N) (hz : 0<Z) (hzN : Z^12≤N) :
    let S := candidates rough N
    let L := cofactorExceptions S (fun p => p+2)
    let R := cofactorExceptions S (fun p => N-p)
    2*S.card + 2*(L∩R).card ≤ 2*(candidates roughTwo N).card +
      4*N.sqrt + 2*(N/Z) + ordinaryAndSwitched N S (fun p => p+2) +
      ordinaryAndSwitched N S (fun p => N-p) := by
  classical
  intro S L R
  have hi {p : ℕ} (hp : p ∈ S) : p∈Icc (N/3) (2*N/3) := (mem_filter.mp hp).1
  have hleft := square_incidence_bound hz hzN S (fun p => p+2) (by
    intro p hp
    have hu := (mem_Icc.mp (hi hp)).2
    exact ⟨by omega,by omega⟩) (by intro p hp r hr he; dsimp at he; omega)
  have hright := square_incidence_bound hz hzN S (fun p => N-p) (by
    intro p hp
    have hu := (mem_Icc.mp (hi hp)).2
    exact ⟨by omega,Nat.sub_le ..⟩) (by
      intro p hp r hr he
      have h₁ := (mem_Icc.mp (hi hp)).2
      have h₂ := (mem_Icc.mp (hi hr)).2
      dsimp at he
      omega)
  have hh := fixed_target_medium_charge hN
  change 2*S.card+2*(L∩R).card ≤ 2*(candidates roughTwo N).card+4*N.sqrt+
    mediumCharge N S (fun p => p+2)+mediumCharge N S (fun p => N-p) at hh
  dsimp only [ordinaryAndSwitched] 
  dsimp only [mediumCharge] at hh
  omega

end DoubleChen
#print axioms DoubleChen.medium_sieve_criterion

import DoubleChenMediumSquares
import DoubleChenFixedSieve
import DoubleChenBetaScale
import Mathlib.Data.Nat.Squarefree

namespace DoubleChen
open Finset

noncomputable def cleanRough (N : ℕ) : Finset ℕ := by
  classical
  exact (candidates rough N).filter (fun p =>
    Squarefree (p+2) ∧ Squarefree (N-p) ∧ (p+2).Coprime (N-p) ∧
    (p+2).primeFactorsList.length≤11 ∧ (N-p).primeFactorsList.length≤11)

private theorem count_length {N m : ℕ} (hr : rough N m) (hm : m≤N) (hs : Squarefree m) :
    m.primeFactorsList.length≤11 := by
  have hh := pow_card_le_prod m.primeFactors id m.minFac (fun q hq =>
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hq).two_le (Nat.dvd_of_mem_primeFactors hq))
  change m.minFac^m.primeFactors.card ≤ ∏ q∈m.primeFactors,q at hh
  rw [Nat.prod_primeFactors_of_squarefree hs] at hh
  have hcard : m.primeFactors.card=m.primeFactorsList.length :=
    List.toFinset_card_of_nodup hs.nodup_primeFactorsList
  by_contra! hbad
  exact hr.2.not_ge (((Nat.pow_le_pow_right (Nat.minFac_pos _) (by omega : 12≤m.primeFactors.card)).trans hh).trans hm)

private theorem square_loss_all {N Z : ℕ} (hz : 0<Z) (hzN : Z^12≤N) (S : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ p∈S, rough N (f p) ∧ f p≤N) (hi : Set.InjOn f ↑S) :
    (by classical exact (S.filter (fun p => ¬Squarefree (f p))).card) ≤ N/Z := by
  classical
  let Q := Ioc Z N
  let F (q : ℕ) := S.filter (fun p => q*q∣f p)
  have hsub : S.filter (fun p => ¬Squarefree (f p)) ⊆ Q.biUnion F := by
    intro p hp
    obtain ⟨hpS,hn⟩ := mem_filter.mp hp
    obtain ⟨hr,hU⟩ := hf p hpS
    rw [Nat.squarefree_iff_prime_squarefree] at hn
    push Not at hn
    obtain ⟨q,hq,hdiv⟩ := hn
    have hfdiv := (dvd_mul_right q q).trans hdiv
    have hsize := hr.2.trans_le (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hq.two_le hfdiv) 12)
    have hlow : Z<q := by by_contra! he; exact hsize.not_ge ((Nat.pow_le_pow_left he 12).trans hzN)
    exact mem_biUnion.mpr ⟨q,mem_Ioc.mpr ⟨hlow,(Nat.le_of_dvd (by have := hr.1; omega) hfdiv).trans hU⟩,
      mem_filter.mpr ⟨hpS,hdiv⟩⟩
  have hrow (q : ℕ) (hq : q∈Q) : (F q).card ≤ N/(q*q) := by
    let d := q*q
    have hq0 := hz.trans (mem_Ioc.mp hq).1
    have hd : 0<d := Nat.mul_pos hq0 hq0
    have hmap (p) (hp : p∈F q) : f p/d∈Icc 1 (N/d) := by
      obtain ⟨hs,hdiv⟩ := mem_filter.mp hp
      obtain ⟨hr,hu⟩ := hf p hs
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by have := hr.1; omega) hdiv) hd,Nat.div_le_div_right hu⟩
    have hh := card_le_card_of_injOn (fun p => f p/d) hmap (by
      intro p hp r hr he
      apply hi (mem_filter.mp hp).1 (mem_filter.mp hr).1
      exact (Nat.mul_div_cancel' (mem_filter.mp hp).2).symm.trans
        ((congrArg (fun t => d*t) he).trans (Nat.mul_div_cancel' (mem_filter.mp hr).2)))
    simpa [Nat.card_Icc] using hh
  have hZN := (Nat.le_self_pow (by decide : 12≠0) Z).trans hzN
  exact (card_le_card hsub).trans (card_biUnion_le.trans ((sum_le_sum hrow).trans
    ((Nat.le_add_right _ _).trans (square_tail N Z N hz hZN))))

theorem clean_loss {N : ℕ} (hN : 12≤N) :
    ((candidates rough N).card:ℝ) ≤ (cleanRough N).card + 28*(N:ℝ)^(11/12:ℝ) := by
  classical
  let S := candidates rough N
  let L := S.filter (fun p => ¬Squarefree (p+2))
  let R := S.filter (fun p => ¬Squarefree (N-p))
  let E := S.filter (fun p => ¬(p+2).Coprime (N-p))
  have hup {p} (hp : p∈S) : p≤2*N/3 := (mem_Icc.mp (mem_filter.mp hp).1).2
  have hsub : S ⊆ ((cleanRough N ∪ L) ∪ R) ∪ E := by
    intro p hp
    obtain ⟨_,_,hl,hr⟩ := mem_filter.mp hp
    have hu := hup hp
    by_cases hs : Squarefree (p+2)
    · by_cases ht : Squarefree (N-p)
      · by_cases hc : (p+2).Coprime (N-p)
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr
            ⟨hp,hs,ht,hc,count_length hl (by omega) hs,count_length hr (Nat.sub_le ..) ht⟩)))
        · exact mem_union_right _ (mem_filter.mpr ⟨hp,hc⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,ht⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,hs⟩)))
  have hcard : S.card ≤ (cleanRough N).card+L.card+R.card+E.card := by
    have hh := card_le_card hsub
    have h₁ := card_union_le (cleanRough N) L
    have h₂ := card_union_le (cleanRough N ∪ L) R
    have h₃ := card_union_le ((cleanRough N ∪ L) ∪ R) E
    omega
  let x := (N:ℝ)^(1/12:ℝ)
  let Z := ⌊x⌋₊
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hx : 1≤x := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num)
  have hzp : 1≤Z := Nat.le_floor (by simpa using hx)
  have hzN : Z^12≤N := PrimeSieve.below_cut_iff.mp (show Z<PrimeSieve.cut N by exact Nat.lt_succ_self Z)
  have hloss := square_loss_all hzp hzN S (fun p => p+2) (by
    intro p hp; have hu := hup hp; exact ⟨(mem_filter.mp hp).2.2.1,by omega⟩)
    (fun p _ r _ h => by change p+2=r+2 at h; omega)
  have rloss := square_loss_all hzp hzN S (fun p => N-p) (by
    intro p hp; exact ⟨(mem_filter.mp hp).2.2.2,Nat.sub_le ..⟩)
    (fun p hp r hr h => by have := hup hp; have := hup hr; change N-p=N-r at h; omega)
  have hq : S.card ≤ (cleanRough N).card+2*(N/Z)+E.card := by
    change L.card≤N/Z at hloss
    change R.card≤N/Z at rloss
    omega
  have hzR : 1≤(Z:ℝ) := by exact_mod_cast hzp
  have hxZ : x≤2*(Z:ℝ) := by have hh:=Nat.lt_floor_add_one x; change x<(Z:ℝ)+1 at hh; linarith
  have hprod : (N:ℝ)^(11/12:ℝ)*x=N := by dsimp [x]; rw [←Real.rpow_add hn]; norm_num
  have hdiv : ((N/Z:ℕ):ℝ)*Z ≤ N := by exact_mod_cast Nat.div_mul_le_self N Z
  have hQ : ((N/Z:ℕ):ℝ) ≤ 2*(N:ℝ)^(11/12:ℝ) := by
    apply (mul_le_mul_iff_left₀ (by linarith : 0<x)).mp
    linarith only [mul_le_mul_of_nonneg_left hxZ (Nat.cast_nonneg (N/Z) : 0≤((N/Z:ℕ):ℝ)),hdiv,hprod]
  have hE := shared_factor_loss (by omega : 2≤N)
  change N*E.card^12≤(12*(N+2))^12 at hE
  have he0 : x^12=N := by dsimp [x]; rw [←Real.rpow_mul_natCast hn.le]; norm_num
  have hepow : ((E.card:ℝ)*x)^12≤(24*(N:ℝ))^12 := by
    rw [mul_pow,he0,mul_comm]
    exact_mod_cast hE.trans (Nat.pow_le_pow_left (by omega : 12*(N+2)≤24*N) 12)
  have he1 := le_of_pow_le_pow_left₀ (by decide : (12:ℕ)≠0) (by positivity : 0≤24*(N:ℝ)) hepow
  have he2 : (E.card:ℝ)≤24*(N:ℝ)^(11/12:ℝ) := by
    apply (mul_le_mul_iff_left₀ (by linarith : 0<x)).mp
    linarith only [he1,hprod]
  have hh := (Nat.cast_le (α:=ℝ)).mpr hq
  push_cast at hh
  change (S.card:ℝ)≤_
  linarith only [hh,hQ,he2]

end DoubleChen

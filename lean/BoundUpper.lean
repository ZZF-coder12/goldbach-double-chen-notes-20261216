import DoubleChenBetaWeights
import BoundAP

/-!
Derived under Apache-2.0 from DoubleChenBetaWeights by wenan4:
https://gist.github.com/wenan4/f180ef8cece99b59eddb858e07cefe4d .
Changes: use upper weights, keep an external progression through the
weighted sums, and separate its totient and its contribution to the level.
-/

namespace DoubleChen.PrimeSieve.Upper
open Finset

noncomputable def pairs (D : ℝ) (y : ℕ) := smallPrimes.powerset ×ˢ sieveSupp true D y

theorem Gbig_upper {n y : ℕ} {D : ℝ} (hy : w0Const ≤ y) (hD : 1 < D)
    (hs : (9/2:ℝ) ≤ Real.log D / Real.log y) :
    Gbig n true D y ≤ (137/50:ℝ) * Vbig n y := by
  have h := (sieve_main_bound y n D hy hD).1 hs
  let s := Real.log D / Real.log y
  have hsum (l : List (ℕ × ℕ)) :
      (l.map fun p => if s ≤ (p.1:ℝ)/8 then (p.2:ℝ)/1000 else 0).sum ≤
        ((l.map Prod.snd).sum : ℕ)/(1000:ℝ) := by
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div]
      exact add_le_add (by split <;> first | exact le_rfl | positivity) ih
  have he : Real.exp (-max s 9) ≤ 124 / 1000000 :=
    (Real.exp_le_exp.mpr (neg_le_neg (le_max_right s 9))).trans exp_neg_nine_bounds.2
  have hh := hsum stepsA
  have total : (stepsA.map Prod.snd).sum = 1720 := by decide
  rw [total] at hh
  have hm : majorFun stepsA s ≤ 87/50 := by
    unfold majorFun expTail
    norm_num at hh
    linarith only [hh,he]
  have h' := mul_le_mul_of_nonneg_right hm (Vbig_pos n y).le
  change Gbig n true D y - Vbig n y ≤ majorFun stepsA s * Vbig n y at h
  linarith only [h,h']


private theorem parts {D : ℝ} {y : ℕ} {i : Finset ℕ × ℕ} (hi : i∈pairs D y) :
    (∏ q∈i.1,q).Coprime i.2 ∧ Squarefree (divisor i) ∧ (divisor i).primeFactors=i.1 ∪ i.2.primeFactors ∧
      Nat.Coprime 6 (divisor i) := by
  obtain ⟨s,d⟩ := i
  obtain ⟨hs,hd⟩ := mem_product.mp hi
  have hsub : s ⊆ smallPrimes := mem_powerset.mp hs
  obtain ⟨h0,hsq,hfac,hmax⟩ := prod_subset_smallPrimes_props hsub
  obtain ⟨hd0,hds,hp⟩ := sieveSupp_props y true D d hd
  have hc : (∏ q∈s,q).Coprime d := by
    apply Nat.coprime_of_dvd
    intro r hr h₁ h₂
    have hh := hr.mem_primeFactors h₁ (by omega)
    rw [hfac] at hh
    have hl := (mem_Ico.mp (mem_filter.mp (hsub hh)).1).2
    have hb := (hp r (hr.mem_primeFactors h₂ (by omega))).1
    omega
  have hpf := Nat.Coprime.primeFactors_mul hc
  rw [hfac] at hpf
  refine ⟨hc,(Nat.squarefree_mul hc).mpr ⟨hsq,hds⟩,hpf,?_⟩
  apply Nat.coprime_of_dvd
  intro r hr h6 hrd
  have hm : r∈((∏ q∈s,q)*d).primeFactors := hr.mem_primeFactors hrd (Nat.mul_pos h0 hd0).ne'
  have hge : 5≤r := by
    rw [hpf] at hm
    rcases mem_union.mp hm with h | h
    · exact (mem_Ico.mp (mem_filter.mp (hsub h)).1).1
    · exact (by have := w0Const_ge; omega : 5≤w0Const).trans (hp r h).1
  have hh : r∣2*3 := h6
  rcases hr.dvd_mul.mp hh with h | h
  · have := Nat.le_of_dvd (by decide : 0<2) h; omega
  · have := Nat.le_of_dvd (by decide : 0<3) h; omega

private theorem point {D : ℝ} {y : ℕ} (hy : w0Const≤y) (m : ℕ) :
    (by classical exact if sifted y m then (1:ℝ) else 0) ≤
      (∑ i∈pairs D y, if divisor i ∣ m then coeff i else 0) := by
  classical
  have eq : (∑ i∈pairs D y, if divisor i ∣ m then coeff i else 0) =
      (∑ s∈smallPrimes.powerset,if (∏ q∈s,q)∣m then (-1:ℝ)^s.card else 0) *
      (∑ d∈sieveSupp true D y,if d∣m then (-1:ℝ)^d.primeFactors.card else 0) := by
    rw [pairs,sum_product,sum_mul_sum]
    apply sum_congr rfl
    intro s hs
    apply sum_congr rfl
    intro d hd
    have h := (parts (i:=(s,d)) (mem_product.mpr ⟨hs,hd⟩ : (s,d)∈pairs D y)).1
    simp only [divisor,coeff,coprime_mul_dvd_iff h,pow_add]
    split_ifs <;> simp_all
  rw [eq,small_inclusion_exclusion]
  by_cases hsm : ∀ q∈smallPrimes, ¬q∣m
  · rw [ite_eq_left hsm,one_mul]
    apply le_trans _ (sieve_comb_ineq y D m).2
    by_cases hn : noBigPrime y m
    · have hh : sifted y m := by
        intro q hq h5 hqy
        by_cases hq0 : q<w0Const
        · exact hsm q (mem_filter.mpr ⟨mem_Ico.mpr ⟨h5,hq0⟩,hq⟩)
        · exact hn q hq (Nat.le_of_not_gt hq0) hqy
      simp [hh,hn]
    · have hnot : ¬ sifted y m := fun h => hn fun q hq hge hqy =>
        h q hq (by have := w0Const_ge; omega) hqy
      simp [hn,hnot]
  · have hnot : ¬ sifted y m := fun h => hsm fun q hq =>
      h q (mem_filter.mp hq).2 (mem_Ico.mp (mem_filter.mp hq).1).1
        ((mem_Ico.mp (mem_filter.mp hq).1).2.trans_le hy)
    simp [hsm,hnot]

private theorem coefficient_mass (N y : ℕ) (D : ℝ) :
    (∑ i∈pairs D y, coeff i*density N (divisor i))=Vsmall N*Gbig N true D y := by
  rw [pairs,sum_product]
  rw [Vsmall_eq_sum,Gbig,sum_mul_sum]
  apply sum_congr rfl
  intro s hs
  apply sum_congr rfl
  intro d hd
  have ⟨hc,_,_⟩ := parts (i:=(s,d)) (mem_product.mpr ⟨hs,hd⟩ : (s,d)∈pairs D y)
  have h₁ := (prod_subset_smallPrimes_props (mem_powerset.mp hs)).2.1
  have h₂ := (sieveSupp_props y true D d hd).2.1
  simp only [coeff,divisor,density_mul N hc,squarefree_density N _ h₁,squarefree_density N _ h₂,gVal,pow_add]
  ring

noncomputable def siftedMass (N r a y : ℕ) : ℝ := by
  classical
  exact ∑ p∈(classBase N r a).filter (fun p => sifted y (shiftProduct N p)), Real.log p

private theorem weighted_upper {N r a y : ℕ} (D : ℝ) (hy : w0Const≤y) :
    siftedMass N r a y ≤ (∑ i∈pairs D y,coeff i*classRow N r a (divisor i)) := by
  classical
  have eq : (∑ i∈pairs D y,coeff i*classRow N r a (divisor i)) =
      ∑ p∈classBase N r a, (∑ i∈pairs D y,if divisor i ∣ shiftProduct N p then coeff i else 0)*Real.log p := by
    simp_rw [sum_mul]; rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [classRow,sum_filter,mul_sum]
    apply sum_congr rfl
    intro p _; split <;> simp_all
  rw [eq,siftedMass,sum_filter]
  apply sum_le_sum; intro p _
  have h := mul_le_mul_of_nonneg_right (point (D:=D) hy (shiftProduct N p)) (Real.log_natCast_nonneg p)
  simpa only [ite_mul,one_mul,zero_mul] using h

theorem combined_upper (hGRH : ProgressionGRH) :
    ∃ C : ℝ, 0<C ∧ ∀ (N r a y Z : ℕ) (D : ℝ),
      12≤N → 1≤Real.log N → w0Const≤y → 1<D →
      (9/2:ℝ) ≤ Real.log D / Real.log y → D≤Z → 6*r*(P0Const*Z)≤N →
      0<r → Nat.Coprime 6 r → Nat.Coprime a r →
      (∀ q ∈ r.primeFactors, y≤q) →
      siftedMass N r a y ≤
        mainMass N/r.totient * (Vsmall N*Vbig N y*(137/50)) +
          smallCost*Z*(1+Real.log Z)^2*(C*Real.sqrt N*(Real.log N)^2) := by
  classical
  obtain ⟨C,hC,hrow⟩ := class_row_discrepancy hGRH
  refine ⟨C,hC,?_⟩
  intro N r a y Z D hN hlog hy hD hratio hZ hsup hr h6r har hry
  let E := C*Real.sqrt N*(Real.log N)^2
  have enn : 0≤E := by dsimp [E]; positivity
  let S := sieveSupp true D y
  have ds {d} (hd : d∈S) : d≤Z := by exact_mod_cast ((sieveSupp_lt_D y D).2 hD d hd).le.trans hZ
  have sumD := OAI.Problem337.SelbergError.sum_squarefree_pow_le S 2 Z
    (fun d hd => (sieveSupp_props y true D d hd).2.1)
    (fun d hd => mem_Icc.mpr ⟨(sieveSupp_props y true D d hd).1,ds hd⟩)
  have delta (i) (hi : i∈pairs D y) : coeff i*classRow N r a (divisor i) ≤
      coeff i*(density N (divisor i)*(mainMass N/r.totient)) + (2:ℝ)^smallPrimes.card*((2:ℝ)^i.2.primeFactors.card*E) := by
    obtain ⟨s,d⟩ := i
    obtain ⟨hsp,hd⟩ := mem_product.mp hi
    have hs := mem_powerset.mp hsp
    obtain ⟨hc,hsq,hfac,h6⟩ := parts hi
    have hmax := (prod_subset_smallPrimes_props hs).2.2.2
    have hdz : divisor (s,d)≤P0Const*Z := Nat.mul_le_mul hmax (ds hd)
    have hsize := (Nat.mul_le_mul_left (6*r) hdz).trans hsup
    have hrk : Nat.Coprime r (divisor (s,d)) := by
      apply Nat.coprime_of_dvd
      intro q hq hqr hqk
      have hyq := hry q (hq.mem_primeFactors hqr hr.ne')
      have hm := hq.mem_primeFactors hqk hsq.ne_zero
      rw [hfac] at hm
      rcases mem_union.mp hm with h | h
      · exact hyq.not_gt ((mem_Ico.mp (mem_filter.mp (hs h)).1).2.trans_le hy)
      · exact hyq.not_gt ((sieveSupp_props y true D d hd).2.2 q h).2
    have hE := hrow N r a _ hN hlog hr (Nat.pos_of_ne_zero hsq.ne_zero) hsize h6r har
      (Nat.coprime_mul_iff_left.mpr ⟨h6,hrk⟩) hsq
    have hcard := (hfac ▸ card_union_le s d.primeFactors : (divisor (s,d)).primeFactors.card ≤ s.card+d.primeFactors.card)
    have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (hcard.trans (Nat.add_le_add_right (card_le_card hs) _))
    have hsign : |coeff (s,d)|=1 := by simp [coeff,abs_pow]
    have habs : |coeff (s,d)*(classRow N r a (divisor (s,d))-density N (divisor (s,d))*(mainMass N/r.totient))| ≤ _ := calc
      _ = |classRow N r a (divisor (s,d))-density N (divisor (s,d))*(mainMass N/r.totient)| := by rw [abs_mul,hsign,one_mul]
      _ ≤ _ := hE
    rw [pow_add] at hpow
    dsimp only [Prod.snd]
    linarith only [(le_abs_self _).trans habs,mul_le_mul_of_nonneg_right hpow enn]
  have herr : (∑ i∈pairs D y, (2:ℝ)^smallPrimes.card*((2:ℝ)^i.2.primeFactors.card*E)) ≤
      smallCost*Z*(1+Real.log Z)^2*E := by
    rw [pairs,sum_product]
    simp only [←mul_sum,←sum_mul,sum_const,nsmul_eq_mul]
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sumD enn) (by unfold smallCost; positivity : 0 ≤ smallCost)
    dsimp only [smallCost,S] at h ⊢
    simp only [Nat.cast_ofNat] at h
    convert h using 1 <;> ring
  have weights := sum_le_sum delta
  rw [sum_add_distrib] at weights
  simp_rw [←mul_assoc (coeff _) (density _ _)] at weights
  rw [←sum_mul,coefficient_mass] at weights

  have hsift := weighted_upper (N:=N) (r:=r) (a:=a) D hy
  have mainnn : 0 ≤ mainMass N := by
    unfold mainMass
    apply div_nonneg _ (by norm_num)
    exact sub_nonneg.mpr (by exact_mod_cast (show N/3≤2*N/3 by omega))
  have hV := (show (0:ℝ)≤(1/3:ℝ)^smallPrimes.card by positivity).trans (Vsmall_ge_const N)
  have upper := mul_le_mul_of_nonneg_left (Gbig_upper (n:=N) hy hD hratio) hV
  have hu := mul_le_mul_of_nonneg_right upper (div_nonneg mainnn (Nat.cast_nonneg r.totient))
  dsimp only [E] at herr weights
  linarith only [hu,weights,hsift,herr]

end DoubleChen.PrimeSieve.Upper

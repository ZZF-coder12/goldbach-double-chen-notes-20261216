/- Derived under Apache-2.0 from DoubleChenBetaWeights and DoubleChenBetaCore by wenan4,
   https://gist.github.com/wenan4/f180ef8cece99b59eddb858e07cefe4d
   Modified to retain the sharper coefficient from the existing finite certificate. -/
import DoubleChenBetaCore
import DoubleChenPrimeRows
import Conjectures.Goldbach.CentralSieveUpper

namespace DoubleChen.PrimeSieve
open Finset

noncomputable def pairs (D : ℝ) (y : ℕ) := smallPrimes.powerset ×ˢ sieveSupp false D y
def divisor (i : Finset ℕ × ℕ) := (∏ q∈i.1,q)*i.2
def coeff (i : Finset ℕ × ℕ) := (-1:ℝ)^(i.1.card+i.2.primeFactors.card)
def sifted (y m : ℕ) : Prop := ∀ q : ℕ,q.Prime → 5≤q → q<y → ¬q∣m

private theorem parts {D : ℝ} {y : ℕ} {i : Finset ℕ × ℕ} (hi : i∈pairs D y) :
    (∏ q∈i.1,q).Coprime i.2 ∧ Squarefree (divisor i) ∧ (divisor i).primeFactors=i.1 ∪ i.2.primeFactors ∧
      Nat.Coprime 6 (divisor i) := by
  obtain ⟨s,d⟩ := i
  obtain ⟨hs,hd⟩ := mem_product.mp hi
  have hsub : s ⊆ smallPrimes := mem_powerset.mp hs
  obtain ⟨h0,hsq,hfac,hmax⟩ := prod_subset_smallPrimes_props hsub
  obtain ⟨hd0,hds,hp⟩ := sieveSupp_props y false D d hd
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
    (∑ i∈pairs D y, if divisor i ∣ m then coeff i else 0) ≤
      (by classical exact if sifted y m then (1:ℝ) else 0) := by
  classical
  have eq : (∑ i∈pairs D y, if divisor i ∣ m then coeff i else 0) =
      (∑ s∈smallPrimes.powerset,if (∏ q∈s,q)∣m then (-1:ℝ)^s.card else 0) *
      (∑ d∈sieveSupp false D y,if d∣m then (-1:ℝ)^d.primeFactors.card else 0) := by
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
    apply (sieve_comb_ineq y D m).1.trans
    by_cases hn : noBigPrime y m
    · have hh : sifted y m := by
        intro q hq h5 hqy
        by_cases hq0 : q<w0Const
        · exact hsm q (mem_filter.mpr ⟨mem_Ico.mpr ⟨h5,hq0⟩,hq⟩)
        · exact hn q hq (Nat.le_of_not_gt hq0) hqy
      simp [hh,hn]
    · simp [hn]; split <;> norm_num
  · simp [hsm]; split <;> norm_num

private theorem coefficient_mass (N y : ℕ) (D : ℝ) :
    (∑ i∈pairs D y, coeff i*density N (divisor i))=Vsmall N*Gbig N false D y := by
  rw [pairs,sum_product]
  rw [Vsmall_eq_sum,Gbig,sum_mul_sum]
  apply sum_congr rfl
  intro s hs
  apply sum_congr rfl
  intro d hd
  have ⟨hc,_,_⟩ := parts (i:=(s,d)) (mem_product.mpr ⟨hs,hd⟩ : (s,d)∈pairs D y)
  have h₁ := (prod_subset_smallPrimes_props (mem_powerset.mp hs)).2.1
  have h₂ := (sieveSupp_props y false D d hd).2.1
  simp only [coeff,divisor,density_mul N hc,squarefree_density N _ h₁,squarefree_density N _ h₂,gVal,pow_add]
  ring

noncomputable def siftedMass (N y : ℕ) : ℝ := by
  classical
  exact ∑ p∈(base N).filter (fun p => sifted y (shiftProduct N p)), Real.log p

private theorem weighted_lower {N y : ℕ} (D : ℝ) (hy : w0Const≤y) :
    (∑ i∈pairs D y,coeff i*row N (divisor i)) ≤ siftedMass N y := by
  classical
  have eq : (∑ i∈pairs D y,coeff i*row N (divisor i)) =
      ∑ p∈base N, (∑ i∈pairs D y,if divisor i ∣ shiftProduct N p then coeff i else 0)*Real.log p := by
    simp_rw [sum_mul]; rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [row,sum_filter,mul_sum]
    apply sum_congr rfl
    intro p _; split <;> simp_all
  rw [eq,siftedMass,sum_filter]
  apply sum_le_sum; intro p _
  have h := mul_le_mul_of_nonneg_right (point (D:=D) hy (shiftProduct N p)) (Real.log_natCast_nonneg p)
  simpa only [ite_mul,one_mul,zero_mul] using h

noncomputable def smallCost : ℝ := smallPrimes.powerset.card*(2:ℝ)^smallPrimes.card
noncomputable def smallMain : ℝ := (1/3:ℝ)^smallPrimes.card / 3
theorem smallMain_pos : 0<smallMain := by unfold smallMain; positivity

lemma Gbig_lower_tight {n y : ℕ} {D : ℝ} (hy : w0Const ≤ y) (hD : 1 < D)
    (hs : (59 / 10 : ℝ) ≤ Real.log D / Real.log (y : ℝ)) :
    (236 / 625 : ℝ) * Vbig n y ≤ Gbig n false D y := by
  have h1 := (sieve_main_bound y n D hy hD).2
  set s := Real.log D / Real.log (y : ℝ)
  have hmaj_le : majorFun stepsB s ≤ 389 / 625 := by
    unfold majorFun expTail
    have h9hi := exp_neg_nine_bounds.2
    have hexp_le : Real.exp (-max s 9) ≤ 124 / 1000000 :=
      (Real.exp_le_exp.mpr (neg_le_neg (le_max_right s 9))).trans h9hi
    have hsum_le : (stepsB.map fun p => if s ≤ (p.1 : ℝ) / 8 then (p.2 : ℝ) / 1000 else 0).sum ≤
        610 / 1000 := by
      have hle_filt : (stepsB.map fun p => if s ≤ (p.1 : ℝ) / 8 then (p.2 : ℝ) / 1000 else 0).sum ≤
          ((stepsB.filter fun p => 48 ≤ p.1).map Prod.snd).sum / (1000 : ℝ) := by
        have hgen : ∀ (l : List (ℕ × ℕ)),
            (l.map fun p => if s ≤ (p.1 : ℝ) / 8 then (p.2 : ℝ) / 1000 else 0).sum ≤
              (((l.filter fun p => 48 ≤ p.1).map Prod.snd).sum : ℕ) / (1000 : ℝ) := by
          intro l
          induction l with
          | nil => simp
          | cons p rest ih =>
            simp only [List.map_cons, List.sum_cons, List.filter_cons]
            split_ifs with hsle h48
            · simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
              linarith
            · exfalso
              have hlt : p.1 < 48 := by
                have := of_decide_eq_false (Bool.eq_false_iff.mpr h48); omega
              have hle47 : (p.1 : ℝ) ≤ 47 := by exact_mod_cast (show p.1 ≤ 47 by omega)
              linarith
            · simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
              have : (0 : ℝ) ≤ (p.2 : ℝ) / 1000 := by positivity
              linarith
            · linarith
        exact hgen stepsB
      have h48_val : ((stepsB.filter fun p => 48 ≤ p.1).map Prod.snd).sum = 610 := by decide
      rw [h48_val] at hle_filt
      exact hle_filt
    linarith
  have hVpos : 0 < Vbig n y := Vbig_pos n y
  nlinarith

theorem combined_lower_tight
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0<s.re → s.re<1 → DirichletCharacter.LFunction χ s=0 → s.re=1/2) :
    ∃ C : ℝ, 0<C ∧ ∀ (N y Z : ℕ) (D : ℝ), 12≤N → 1≤Real.log N → w0Const≤y →
      1<D → (59/10:ℝ)≤Real.log D/Real.log y → D≤Z → 6*(P0Const*Z)≤N →
      mainMass N*(Vsmall N*Vbig N y*(236/625)) ≤ siftedMass N y +
        smallCost*Z*(1+Real.log Z)^2*(C*Real.sqrt N*(Real.log N)^2) := by
  classical
  obtain ⟨C,hC,hrow⟩ := prime_row_discrepancy hGRH
  refine ⟨C,hC,?_⟩
  intro N y Z D hN hlog hy hD hratio hZ hsup
  let E := C*Real.sqrt N*(Real.log N)^2
  have enn : 0≤E := by dsimp [E]; positivity
  let S := sieveSupp false D y
  have ds {d} (hd : d∈S) : d≤Z := by exact_mod_cast ((sieveSupp_lt_D y D).1 (by linarith) d hd).le.trans hZ
  have sumD := OAI.Problem337.SelbergError.sum_squarefree_pow_le S 2 Z
    (fun d hd => (sieveSupp_props y false D d hd).2.1)
    (fun d hd => mem_Icc.mpr ⟨(sieveSupp_props y false D d hd).1,ds hd⟩)
  have delta (i) (hi : i∈pairs D y) : coeff i*(density N (divisor i)*mainMass N) ≤
      coeff i*row N (divisor i) + (2:ℝ)^smallPrimes.card*((2:ℝ)^i.2.primeFactors.card*E) := by
    obtain ⟨s,d⟩ := i
    obtain ⟨hsp,hd⟩ := mem_product.mp hi
    have hs := mem_powerset.mp hsp
    obtain ⟨hc,hsq,hfac,h6⟩ := parts hi
    have hmax := (prod_subset_smallPrimes_props hs).2.2.2
    have hdz : divisor (s,d)≤P0Const*Z := Nat.mul_le_mul hmax (ds hd)
    have hsize := (Nat.mul_le_mul_left 6 hdz).trans hsup
    have hE := hrow N _ hN hlog (Nat.pos_of_ne_zero hsq.ne_zero) hsize h6 hsq
    have hcard := (hfac ▸ card_union_le s d.primeFactors : (divisor (s,d)).primeFactors.card ≤ s.card+d.primeFactors.card)
    have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (hcard.trans (Nat.add_le_add_right (card_le_card hs) _))
    have hsign : |coeff (s,d)|=1 := by simp [coeff,abs_pow]
    have habs : |coeff (s,d)*(density N (divisor (s,d))*mainMass N-row N (divisor (s,d)))| ≤ _ := calc
      _ = |row N (divisor (s,d))-density N (divisor (s,d))*mainMass N| := by rw [abs_mul,hsign,one_mul,abs_sub_comm]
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
  simp_rw [←mul_assoc,←sum_mul] at weights
  rw [coefficient_mass,sum_add_distrib] at weights
  have hsift := weighted_lower (N:=N) D hy
  have mainnn : 0 ≤ mainMass N := by
    unfold mainMass; apply div_nonneg _ (by norm_num); exact sub_nonneg.mpr (by exact_mod_cast (show N/3≤2*N/3 by omega))
  have hV := (show (0:ℝ)≤(1/3:ℝ)^smallPrimes.card by positivity).trans (Vsmall_ge_const N)
  have lower := mul_le_mul_of_nonneg_left (Gbig_lower_tight (n:=N) hy hD hratio) hV
  simp only [←mul_assoc] at herr
  dsimp only [E] at herr weights
  linarith only [mul_le_mul_of_nonneg_right lower mainnn,weights,hsift,herr]

theorem combined_lower_precise
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0<s.re → s.re<1 → DirichletCharacter.LFunction χ s=0 → s.re=1/2) :
    ∃ C : ℝ, 0<C ∧ ∀ (N y Z : ℕ) (D : ℝ), 12≤N → 1≤Real.log N → w0Const≤y →
      1<D → (59/10:ℝ)≤Real.log D/Real.log y → D≤Z → 6*(P0Const*Z)≤N →
      mainMass N*(Vsmall N*Vbig N y/3) ≤ siftedMass N y +
        smallCost*Z*(1+Real.log Z)^2*(C*Real.sqrt N*(Real.log N)^2) := by
  obtain ⟨C,hC,hl⟩ := combined_lower_tight hGRH
  refine ⟨C,hC,?_⟩
  intro N y Z D hn hlog hy hD hr hZ hP
  have hm : 0 ≤ mainMass N := by
    unfold mainMass
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast (show N/3≤2*N/3 by omega))) (by norm_num)
  have hv := (show (0:ℝ) ≤ (1/3:ℝ)^smallPrimes.card by positivity).trans (Vsmall_ge_const N)
  have hprod := mul_nonneg hm (mul_nonneg hv (Vbig_pos N y).le)
  linarith only [hprod,hl N y Z D hn hlog hy hD hr hZ hP]

theorem euler_lower (N y : ℕ) (hy : w0Const≤y) :
    smallMain/(Real.log y)^2 ≤ Vsmall N*Vbig N y/3 := by
  have m := mul_le_mul (Vsmall_ge_const N) (Vbig_ge_inv_log_sq (n:=N) hy) (by positivity)
    ((show (0:ℝ)≤(1/3:ℝ)^smallPrimes.card by positivity).trans (Vsmall_ge_const N))
  calc _ = ((1/3:ℝ)^smallPrimes.card*(1/(Real.log y)^2))/3 := by unfold smallMain; ring
       _ ≤ _ := div_le_div_of_nonneg_right m (by norm_num)

theorem combined_lower
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0<s.re → s.re<1 → DirichletCharacter.LFunction χ s=0 → s.re=1/2) :
    ∃ C : ℝ, 0<C ∧ ∀ (N y Z : ℕ) (D : ℝ), 12≤N → 1≤Real.log N → w0Const≤y →
      1<D → (59/10:ℝ)≤Real.log D/Real.log y → D≤Z → 6*(P0Const*Z)≤N →
      mainMass N*(smallMain/(Real.log y)^2) ≤ siftedMass N y +
        smallCost*Z*(1+Real.log Z)^2*(C*Real.sqrt N*(Real.log N)^2) := by
  obtain ⟨C,hC,H⟩ := combined_lower_precise hGRH
  refine ⟨C,hC,?_⟩
  intro N y Z D hN hlog hy hD hr hz hcap
  apply le_trans _ (H N y Z D hN hlog hy hD hr hz hcap)
  apply mul_le_mul_of_nonneg_left (euler_lower N y hy)
  unfold mainMass; apply div_nonneg _ (by norm_num)
  exact sub_nonneg.mpr (by exact_mod_cast (show N/3≤2*N/3 by omega))

end DoubleChen.PrimeSieve

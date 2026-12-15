import LogModuli

namespace JointChen.Pair
open Finset
noncomputable section
open scoped Classical

def moduli (N : ℕ) := (Icc 1 N).filter fun d =>
  Squarefree d ∧ d.primeFactors.card = 2 ∧ sift N d ∧ Real.log d ≤ 4 * scale N

def slack (N d : ℕ) := 4 - Real.log d / scale N
def prodId (s : Finset ℕ) := ∏ q ∈ s, q

variable {N d m : ℕ}

theorem properties (hd : d ∈ moduli N) :
    1 ≤ d ∧ d ≤ N ∧ Squarefree d ∧ d.primeFactors.card = 2 ∧
    sift N d ∧ Real.log d ≤ 4 * scale N := by
  obtain ⟨hi,hs,hc,hf,hp⟩ := mem_filter.mp hd
  exact ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2,hs,hc,hf,hp⟩

theorem slack_nn (hL : 0 < scale N) (hd : d ∈ moduli N) : 0 ≤ slack N d :=
  sub_nonneg.mpr ((div_le_iff₀ hL).mpr (properties hd).2.2.2.2.2)

theorem slack_le (hN : 0<N) (hL : 0 < scale N) (hd : d ∈ moduli N) :
    slack N d ≤ 2 := by
  obtain ⟨_,_,hs,hc,hf,_⟩ := properties hd
  have h : (∑ _ ∈ d.primeFactors, scale N) ≤ ∑ q ∈ d.primeFactors,Real.log q :=
    sum_le_sum fun q hq => scale_le_log hN
      (hf q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq))
  rw [sum_const,nsmul_eq_mul,hc,sum_log_factors hs] at h
  norm_num at h
  have hq := (le_div_iff₀ hL).mpr h
  unfold slack
  linarith only [hq]

theorem sum_over_pairs {S : Finset ℕ} (hS : S.card = 7) (f : ℕ → ℝ) :
    (∑ s ∈ S.powersetCard 2, ∑ q ∈ s, f q) = 6 * ∑ q ∈ S, f q := by
  have he (s) (hs : s ∈ S.powersetCard 2) : S.filter (fun q => q ∈ s) = s := by
    have hsub := (mem_powersetCard.mp hs).1
    ext q
    rw [mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨hsub h,h⟩⟩
  have hcnt (q) (hq : q ∈ S) : ((S.powersetCard 2).filter (fun s => q ∈ s)).card = 6 := by
    have hu := card_filter_powersetCard_subset {q} S 2 (singleton_subset_iff.mpr hq) (by simp)
    simpa only [singleton_subset_iff,hS,card_singleton,
      show (7-1).choose (2-1) = 6 by decide] using hu
  calc
    _ = ∑ s ∈ S.powersetCard 2, ∑ q ∈ S, if q ∈ s then f q else 0 := by
      apply sum_congr rfl
      intro s hs
      rw [←sum_filter,he s hs]
    _ = _ := by
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun q hq => ?_
      rw [←sum_filter,sum_const,nsmul_eq_mul,hcnt q hq]
      norm_num

theorem divisor_count (hL : 0 < scale N) (hm : 0 < m) (hmN : m ≤ N)
    (hs : sift N m) (hk : 7 ≤ m.primeFactors.card) :
    12 ≤ ∑ d ∈ (moduli N).filter (fun d => d ∣ m), slack N d := by
  obtain ⟨S,hS,hc⟩ := exists_subset_card_eq hk
  have hsub {s : Finset ℕ} (h : s ∈ S.powersetCard 2) : s ⊆ m.primeFactors :=
    (mem_powersetCard.mp h).1.trans hS
  have hdv {s : Finset ℕ} (h : s ⊆ m.primeFactors) :
      prodId s ∣ ∏ q ∈ m.primeFactors, q := prod_dvd_prod_of_subset _ _ _ h
  have hdiv {s : Finset ℕ} (h : s ⊆ m.primeFactors) : prodId s ∣ m :=
    (hdv h).trans m.prod_primeFactors_dvd
  have hfac {s : Finset ℕ} (h : s ⊆ m.primeFactors) : (prodId s).primeFactors = s :=
    Nat.primeFactors_prod fun _ hq => Nat.prime_of_mem_primeFactors (h hq)
  have hsq {s : Finset ℕ} (h : s ⊆ m.primeFactors) : Squarefree (prodId s) :=
    (Nat.squarefree_prod_primeFactors m).squarefree_of_dvd (hdv h)
  have hlog {s : Finset ℕ} (h : s ⊆ m.primeFactors) :
      Real.log (prodId s) = ∑ q ∈ s,Real.log q := by
    rw [←sum_log_factors (hsq h),hfac h]
  have htotal : (∑ q ∈ S,Real.log q) ≤ 12 * scale N := by
    rw [←hlog hS]
    have hpos := Nat.pos_of_dvd_of_pos (hdiv hS) hm
    have hl := Real.log_le_log (by exact_mod_cast hpos : 0 < (prodId S:ℝ))
      (by exact_mod_cast (Nat.le_of_dvd hm (hdiv hS)).trans hmN : (prodId S:ℝ) ≤ N)
    unfold scale
    linarith only [hl]
  have hraw : (12:ℝ) ≤ ∑ s ∈ S.powersetCard 2, slack N (prodId s) := by
    have he : (∑ s ∈ S.powersetCard 2, Real.log (prodId s)) = 6 * ∑ q ∈ S, Real.log q := by
      rw [←sum_over_pairs hc (fun q => Real.log q)]
      exact sum_congr rfl fun _ h => hlog (hsub h)
    have hc' : (S.powersetCard 2).card = 21 := by rw [card_powersetCard,hc]; decide
    unfold slack
    simp only [div_eq_mul_inv]
    rw [sum_sub_distrib,sum_const,hc',nsmul_eq_mul,←sum_mul,he,←div_eq_mul_inv]
    have hh := (div_le_iff₀ hL).mpr (show 6 * (∑ q ∈ S, Real.log q) ≤ 72 * scale N by
      linarith only [htotal])
    norm_num
    linarith only [hh]
  let F := (S.powersetCard 2).filter fun s => Real.log (prodId s) ≤ 4 * scale N
  have hf : (∑ s ∈ S.powersetCard 2, slack N (prodId s)) ≤ ∑ s ∈ F, slack N (prodId s) := by
    unfold F
    rw [sum_filter]
    refine sum_le_sum fun s _ => ?_
    split
    · exact le_rfl
    · next ht => exact sub_nonpos.mpr ((le_div_iff₀ hL).mpr (le_of_not_ge ht))
  have hi : Set.InjOn prodId F := by
    intro s hs t ht he
    rw [←hfac (hsub (mem_filter.mp hs).1),←hfac (hsub (mem_filter.mp ht).1),he]
  have him : F.image prodId ⊆ (moduli N).filter (fun d => d ∣ m) := by
    intro d hd
    obtain ⟨s,hs',rfl⟩ := mem_image.mp hd
    obtain ⟨hs',ht⟩ := mem_filter.mp hs'
    have h := hsub hs'
    have hdv' := hdiv h
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdv' hm,
      (Nat.le_of_dvd hm hdv').trans hmN⟩,hsq h,?_,fun q hq hqd => hs q hq (hqd.trans hdv'),ht⟩,hdv'⟩
    rw [hfac h]
    exact (mem_powersetCard.mp hs').2
  have hmono := sum_le_sum_of_subset_of_nonneg (f:=slack N) him
    fun _ hd _ => slack_nn hL (mem_filter.mp hd).1
  rw [sum_image hi] at hmono
  exact hraw.trans (hf.trans hmono)

end
end JointChen.Pair

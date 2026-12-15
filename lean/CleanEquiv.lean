import Seven

namespace JointChen
open Finset Filter
noncomputable section
open scoped Classical
variable {N m p : ℕ}

theorem two_length (h : roughTwo N m) : m.primeFactorsList.length ≤ 2 := by
  rcases h with hp | ⟨q,r,hq,hr,_,_,rfl⟩
  · rw [Nat.primeFactorsList_prime hp]
    simp
  · rw [(Nat.perm_primeFactorsList_mul hq.ne_zero hr.ne_zero).length_eq,
      Nat.primeFactorsList_prime hq,Nat.primeFactorsList_prime hr]
    simp

theorem two_of_rough (h : DoubleChen.rough N m) (hs : Squarefree m)
    (hc : m.primeFactorsList.length ≤ 2) : roughTwo N m := by
  have hcard : m.primeFactors.card = m.primeFactorsList.length :=
    List.toFinset_card_of_nodup hs.nodup_primeFactorsList
  have hprod := Nat.prod_primeFactors_of_squarefree hs
  have hq {q : ℕ} (hq : q ∈ m.primeFactors) : N < q^12 :=
    h.2.trans_le (Nat.pow_le_pow_left
      (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hq).two_le
        (Nat.dvd_of_mem_primeFactors hq)) 12)
  have hm := h.1
  have ht : m.primeFactors.card = 0 ∨ m.primeFactors.card = 1 ∨ m.primeFactors.card = 2 := by omega
  rcases ht with ht|ht|ht
  · rw [card_eq_zero.mp ht,prod_empty] at hprod
    omega
  · obtain ⟨q,h₁⟩ := card_eq_one.mp ht
    have hp := Nat.prime_of_mem_primeFactors (show q ∈ m.primeFactors by rw [h₁]; simp)
    rw [h₁,prod_singleton] at hprod
    exact Or.inl (hprod ▸ hp)
  · obtain ⟨q,r,hne,h₂⟩ := card_eq_two.mp ht
    have h₃ : q ∈ m.primeFactors := by rw [h₂]; simp
    have h₄ : r ∈ m.primeFactors := by rw [h₂]; simp
    have hp := Nat.prime_of_mem_primeFactors h₃
    have hr := Nat.prime_of_mem_primeFactors h₄
    rw [h₂,prod_insert (by simp [hne]),prod_singleton] at hprod
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact Or.inr ⟨q,r,hp,hr,hlt,hq h₃,hprod.symm⟩
    · exact Or.inr ⟨r,q,hr,hp,hlt,hq h₄,hprod.symm.trans (mul_comm _ _)⟩

theorem clean_two_good (N : ℕ) : cleanAt 2 N ⊆ good N := by
  intro p hp
  obtain ⟨hi,hpr,h₁,h₂,hs,ht,_,ha,hb⟩ := (cleanAt_iff (by decide : 2≤11)).mp hp
  exact mem_filter.mpr ⟨hi,hpr,two_of_rough h₁ hs ha,two_of_rough h₂ ht hb⟩

theorem good_rough (hN : 12 ≤ N) : good N ⊆ DoubleChen.candidates DoubleChen.rough N := by
  intro p hp
  rw [good_eq hN] at hp
  have hbase := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
  obtain ⟨hi,hpr,hl,hr⟩ := mem_filter.mp hbase
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hi
  have H {m : ℕ} (hm : 1<m) (h : sift N m) : DoubleChen.rough N m :=
    ⟨hm,h _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _)⟩
  exact mem_filter.mpr ⟨hi,hpr,H (by omega) hl,H (by omega) hr⟩

theorem clean_two_loss (hN : 12 ≤ N) :
    ((good N).card:ℝ) ≤ ((cleanAt 2 N).card:ℝ) + 28*(N:ℝ)^(11/12:ℝ) := by
  have hs : good N ∪ DoubleChen.cleanRough N ⊆ DoubleChen.candidates DoubleChen.rough N := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · exact good_rough hN h
    · exact (mem_filter.mp h).1
  have hi : good N ∩ DoubleChen.cleanRough N ⊆ cleanAt 2 N := by
    intro p hp
    obtain ⟨hg,hc⟩ := mem_inter.mp hp
    obtain ⟨_,_,h₁,h₂⟩ := mem_filter.mp hg
    exact mem_filter.mpr ⟨hc,two_length h₁,two_length h₂⟩
  have hcard : (good N).card + (DoubleChen.cleanRough N).card ≤
      (DoubleChen.candidates DoubleChen.rough N).card + (cleanAt 2 N).card := by
    rw [←card_union_add_card_inter]
    exact Nat.add_le_add (card_le_card hs) (card_le_card hi)
  have hb := (Nat.cast_le (α:=ℝ)).mpr hcard
  push_cast at hb
  linarith only [hb,DoubleChen.clean_loss hN]

theorem frozen_iff_two : Frozen ↔ lower (fun N => (cleanAt 2 N).card) := by
  rw [frozen_iff_net,←lower_iff]
  constructor
  · rintro ⟨c,hc,K,hK,H⟩
    have he := half_pos hc
    obtain ⟨M,hM⟩ := eventually_atTop.1 (eventually_log_saving
      (by norm_num : (0:ℝ)<28) he (by norm_num : (11/12:ℝ)<1) 3)
    refine ⟨c/2,he,max K M,hK.trans (le_max_left _ _),?_⟩
    intro N hN ha
    have hk : K ≤ N := (le_max_left _ _).trans hN
    have hn := hK.trans hk
    have hlog := Real.log_pos (by exact_mod_cast (show 1<N by omega) : (1:ℝ)<N)
    have hp := pow_pos hlog 3
    have h := (div_le_iff₀ hp).mp ((H N hk ha).trans (clean_two_loss hn))
    rw [div_le_iff₀ hp]
    linarith only [h,hM N ((le_max_right _ _).trans hN)]
  · rintro ⟨c,hc,K,hK,H⟩
    exact ⟨c,hc,K,hK,fun N hn ha => (H N hn ha).trans
      (Nat.cast_le.mpr (card_le_card (clean_two_good N)))⟩

/-- The exact part not covered by the bound with four factors per side. -/
def excess (N : ℕ) := (cleanAt 4 N).filter fun p =>
  (p+2).primeFactorsList.length ∈ Icc 3 4 ∨ (N-p).primeFactorsList.length ∈ Icc 3 4

theorem two_gap (N : ℕ) :
    ((cleanAt 2 N).card:ℝ) = ((cleanAt 4 N).card:ℝ) - (excess N).card := by
  have hsub : excess N ⊆ cleanAt 4 N := filter_subset _ _
  have he : cleanAt 2 N = cleanAt 4 N \ excess N := by
    ext p
    simp only [excess,cleanAt,Finset.mem_sdiff,mem_filter,mem_Icc]
    constructor
    · rintro ⟨hc,h₁,h₂⟩
      exact ⟨⟨hc,by omega,by omega⟩,by rintro ⟨_,h⟩; omega⟩
    · rintro ⟨⟨hc,h₁,h₂⟩,h⟩
      refine ⟨hc,le_of_not_gt (fun h₃ => h ⟨⟨hc,h₁,h₂⟩,Or.inl ⟨h₃,h₁⟩⟩),?_⟩
      exact le_of_not_gt fun h₃ => h ⟨⟨hc,h₁,h₂⟩,Or.inr ⟨h₃,h₂⟩⟩
  rw [he,card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub)]

theorem frozen_iff_four_gap :
    Frozen ↔ lower (fun N => ((cleanAt 4 N).card:ℝ) - (excess N).card) := by
  rw [frozen_iff_two]
  simp_rw [two_gap]

end
end JointChen

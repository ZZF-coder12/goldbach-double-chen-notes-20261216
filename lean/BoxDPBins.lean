import BoxDP

namespace JointChen.BoxDP
open Finset
noncomputable section

/-- At most (r/30)+1 integers share a second-stage bin. -/
private def bin (r c : ℕ) : Finset ℕ :=
  (Icc 1 ((c+1)*r)).filter fun b => 30*b/r = c

private theorem in_bin {r c b : ℕ} (hr : 0 < r) (h : 30*b/r = c) :
    c*r ≤ 30*b ∧ 30*b < (c+1)*r := by
  exact ⟨(Nat.le_div_iff_mul_le hr).mp h.ge,
    (Nat.div_lt_iff_lt_mul hr).mp (by omega)⟩

private theorem bin_count {r c : ℕ} (hr : 0 < r) :
    30 * (bin r c).card ≤ r + 30 := by
  by_cases h : (bin r c).Nonempty
  · let l := (bin r c).min' h
    let u := (bin r c).max' h
    have hl : l ∈ bin r c := min'_mem _ _
    have hu : u ∈ bin r c := max'_mem _ _
    have hlo := (in_bin hr (mem_filter.mp hl).2).1
    have hhi := (in_bin hr (mem_filter.mp hu).2).2
    rw [Nat.add_mul,one_mul] at hhi
    have hsub : bin r c ⊆ Icc l u := fun x hx => mem_Icc.mpr
      ⟨min'_le _ x hx, le_max' _ x hx⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Icc] at hcard
    omega
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    omega

private theorem bin_sum {r c : ℕ} (hr : 0 < r) (hc : 30 ≤ c) :
    (∑ b ∈ bin r c, (b : ℝ)⁻¹) ≤ (1 + 30/(r:ℝ)) * (c:ℝ)⁻¹ := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hc' : 0 < (c:ℝ) := by exact_mod_cast (by omega : 0 < c)
  calc
    _ ≤ ∑ _b ∈ bin r c, 30/((c:ℝ)*r) := by
      refine sum_le_sum fun b hb => ?_
      have hb' : 0 < (b:ℝ) := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hb).1).1
      rw [← one_div,div_le_div_iff₀ hb' (mul_pos hc' hr'),one_mul]
      exact_mod_cast (in_bin hr (mem_filter.mp hb).2).1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have h : 30 * ((bin r c).card : ℝ) ≤ (r:ℝ) + 30 := by
        exact_mod_cast bin_count (c := c) hr
      field_simp
      linarith only [h]

def coarse {k : ℕ} (r : ℕ) (b : Fin k → ℕ) : Fin k → ℕ := fun i => 30*b i/r

theorem coarse_mem {k r : ℕ} {b : Fin k → ℕ} (hr : 0 < r) (hb : ∀ i, r ≤ b i)
    (hs : 30*(∑ i, b i) < 331*r) : coarse r b ∈ tuples k 330 := by
  rw [mem_tuples]
  refine ⟨fun i => (Nat.le_div_iff_mul_le hr).mpr (Nat.mul_le_mul_left 30 (hb i)),?_⟩
  have h : (∑ i, coarse r b i) * r < 331*r := by
    refine lt_of_le_of_lt ?_ hs
    rw [sum_mul,mul_sum]
    exact sum_le_sum fun _ _ => Nat.div_mul_le_self _ _
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right h)

private theorem fiber_bound {k r : ℕ} (hr : 0 < r) (T : Finset (Fin k → ℕ))
    (hl : ∀ b ∈ T, ∀ i, r ≤ b i) {a : Fin k → ℕ} (ha : a ∈ tuples k 330) :
    (∑ b ∈ T.filter (fun b => coarse r b = a), weight b) ≤
      (1 + 30/(r:ℝ))^k * weight a := by
  let bins := fun i => bin r (a i)
  have hsub : T.filter (fun b => coarse r b = a) ⊆ Fintype.piFinset bins := by
    intro b h
    obtain ⟨hb,he⟩ := mem_filter.mp h
    refine Fintype.mem_piFinset.mpr fun i => ?_
    have eq : 30*b i/r = a i := congrFun he i
    have := (in_bin hr eq).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.trans_le (hl b hb i),by omega⟩,eq⟩
  calc
    _ ≤ ∑ b ∈ Fintype.piFinset bins, weight b :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => prod_nonneg fun _ _ =>
        inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = ∏ i, ∑ b ∈ bins i, (b:ℝ)⁻¹ :=
      (prod_univ_sum bins (fun _ b => (b:ℝ)⁻¹)).symm
    _ ≤ ∏ i, (1+30/(r:ℝ)) * (a i : ℝ)⁻¹ := by
      apply prod_le_prod₀
      · exact fun _ _ => sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
      · exact fun i _ => bin_sum hr ((mem_tuples.mp ha).1 i)
    _ = _ := by rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,weight]

/-- Apply this after the geometric sum over the deleted coordinate.
The set T may be any subset of the remaining boxes satisfying the size bounds. -/
theorem bins_bound {k r : ℕ} (hr : 0 < r) (T : Finset (Fin k → ℕ))
    (hl : ∀ b ∈ T, ∀ i, r ≤ b i)
    (hs : ∀ b ∈ T, 30*(∑ i, b i) < 331*r) :
    (∑ b ∈ T, ∏ i, (b i : ℝ)⁻¹) / (k.factorial : ℝ) ≤
      (1 + 30/(r:ℝ))^k * mass k 330 := by
  have hm : ∀ b ∈ T, coarse r b ∈ tuples k 330 :=
    fun b hb => coarse_mem hr (hl b hb) (hs b hb)
  change (∑ b ∈ T, weight b) / (k.factorial : ℝ) ≤ (1 + 30/(r:ℝ))^k * mass k 330
  rw [mass,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← sum_fiberwise_of_maps_to hm (weight (k := k)),mul_sum]
  exact sum_le_sum fun _ ha => fiber_bound hr T hl ha

/-- Sum the first-stage weights by the coordinate omitted from each
reciprocal product. Only a bound on each one-dimensional fiber is used. -/
theorem deleted_bound {k r : ℕ} (hr : 0 < r)
    (S : Finset (Fin (k+1) → ℕ)) (w : (Fin (k+1) → ℕ) → ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hl : ∀ a ∈ S, ∀ i, r ≤ a i)
    (hs : ∀ a ∈ S, 30*(∑ i, a i) < 361*r)
    (hf : ∀ i : Fin (k+1), ∀ b : Fin k → ℕ,
      (∑ a ∈ S.filter (fun a => i.removeNth a = b), w a) ≤ C) :
    (∑ a ∈ S, w a * (∑ i : Fin (k+1), ∏ j : Fin k, (a (i.succAbove j) : ℝ)⁻¹)) /
      ((k+1).factorial : ℝ) ≤ C * (1 + 30/(r:ℝ))^k * mass k 330 := by
  let T (i : Fin (k+1)) := S.image (fun a => i.removeNth a)
  have H (i : Fin (k+1)) :
      (∑ a ∈ S, w a * weight (i.removeNth a)) ≤
        C * (1 + 30/(r:ℝ))^k * mass k 330 * k.factorial := by
    have hl' : ∀ b ∈ T i, ∀ j, r ≤ b j := by
      intro b hb
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      exact fun j => hl a ha (i.succAbove j)
    have hs' : ∀ b ∈ T i, 30 * (∑ j, b j) < 331*r := by
      intro b hb
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      have h := hs a ha
      rw [Fin.sum_univ_succAbove a i] at h
      simp only [Fin.removeNth_apply]
      have := hl a ha i
      omega
    have hm : ∀ a ∈ S, i.removeNth a ∈ T i :=
      fun a ha => mem_image_of_mem (fun x => i.removeNth x) ha
    have hfct : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos _
    calc
      _ ≤ ∑ b ∈ T i, C * weight b := by
        rw [← sum_fiberwise_of_maps_to hm (fun a => w a * weight (i.removeNth a))]
        apply sum_le_sum
        intro b _
        calc
          _ = (∑ a ∈ S.filter (fun a => i.removeNth a = b), w a) * weight b := by
            rw [sum_mul]
            exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]
          _ ≤ _ := mul_le_mul_of_nonneg_right (hf i b)
            (prod_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ _ := by
        rw [← mul_sum,mul_assoc C,mul_assoc C]
        exact mul_le_mul_of_nonneg_left
          ((div_le_iff₀ hfct).mp (bins_bound hr (T i) hl' hs')) hC
  have ht := sum_le_sum (s := univ) (fun i _ => H i)
  rw [sum_comm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  rw [div_le_iff₀ (show (0:ℝ) < (k+1).factorial by exact_mod_cast Nat.factorial_pos _),
    Nat.factorial_succ,Nat.cast_mul]
  simp_rw [mul_sum]
  exact ht.trans_eq (by ring)

end
end JointChen.BoxDP

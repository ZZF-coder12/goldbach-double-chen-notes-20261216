import PairCharge
import PairGrid
import ModPrice

namespace JointChen.Pair
open Finset
noncomputable section
open scoped Classical
variable {N d : ℕ}

def mass (N d : ℕ) := modWeight d / scale N ^ 2

theorem mass_nn (N d : ℕ) : 0 ≤ mass N d := div_nonneg (modWeight_nn d) (sq_nonneg _)

theorem pool (hd : d ∈ moduli N) : d.primeFactors ⊆ primePool N := by
  intro q hq
  obtain ⟨hl,hu,_,_,hs,_⟩ := properties hd
  obtain ⟨hp,hdv,_⟩ := Nat.mem_primeFactors.mp hq
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,(Nat.le_of_dvd hl hdv).trans hu⟩,hp,hs q hp hdv⟩

theorem cumulative (hc : logControl) (hN : 0 < N) (hL : 100000 ≤ scale N)
    (i : ℕ) (hi : i < 128) :
    ∑ d ∈ (moduli N).filter (fun d => Grid.mark i ≤ slack N d), mass N d ≤ Grid.area i := by
  let A := (moduli N).filter (fun d => Grid.mark i ≤ slack N d)
  let B := (2-Grid.mark i+1/5000)*scale N
  have hl : 0 < scale N := by linarith only [hL]
  have hm : Grid.mark i ≤ 2 := (Grid.mark_le hi.le).trans (by norm_num [Grid.mark])
  have hB : 0 ≤ B := mul_nonneg (by linarith only [hm]) hl.le
  have hs : A.image Nat.primeFactors ⊆
      Simplex.admissible (primePool N) (volumeCost N) 2 B := by
    intro s hs
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
    obtain ⟨hd,hm⟩ := mem_filter.mp hd
    obtain ⟨_,_,hs,hc',_,_⟩ := properties hd
    have hq := (div_le_iff₀ hl).mp
      (show Real.log d / scale N ≤ 4 - Grid.mark i by unfold slack at hm; linarith only [hm])
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨pool hd,hc'⟩,?_⟩
    simp only [volumeCost,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,hc',sum_log_factors hs,B]
    norm_num
    linarith only [hq,hL]
  have inj : Set.InjOn Nat.primeFactors A := by
    intro d hd e he hh
    have hds := (properties (mem_filter.mp hd).1).2.2.1
    have hes := (properties (mem_filter.mp he).1).2.2.1
    exact (Nat.prod_primeFactors_of_squarefree hds).symm.trans
      ((congrArg prodId hh).trans (Nat.prod_primeFactors_of_squarefree hes))
  have hu := sum_le_sum_of_subset_of_nonneg (f:=fun s => ∏ q ∈ s,primeLog q)
    hs (fun _ _ _ => prod_nonneg (fun q _ => primeLog_nn q))
  rw [sum_image inj] at hu
  change (∑ d ∈ A, modWeight d) ≤ Simplex.mass (primePool N) primeLog (volumeCost N) 2 B at hu
  have hb := Simplex.mass_bound (primePool N) primeLog (volumeCost N)
    (fun q _ => primeLog_nn q) (log_prefix hc hN) 2 hB
  norm_num [Nat.factorial] at hb
  change (∑ d ∈ A, mass N d) ≤ _
  unfold mass Grid.area
  simp only [div_eq_mul_inv]
  rw [←sum_mul,←div_eq_mul_inv,div_le_iff₀ (sq_pos_of_pos hl)]
  simp only [←div_eq_mul_inv]
  unfold B at hu hb
  linarith only [hu,hb]

theorem total_price (hc : logControl) (hN : 0 < N) (hL : 100000 ≤ scale N) :
    ∑ d ∈ moduli N, mass N d * Grid.rate (slack N d) ≤ 113/50 := by
  have hl : 0 < scale N := by linarith only [hL]
  exact Grid.grid_bound _ _ _ (fun d _ => mass_nn _ d)
    (fun _ hd => ⟨slack_nn hl hd,slack_le hN hl hd⟩) (cumulative hc hN hL)

theorem total_mass (hc : logControl) (hN : 0 < N) (hL : 100000 ≤ scale N) :
    ∑ d ∈ moduli N, mass N d ≤ 2 := by
  have hl : 0 < scale N := by linarith only [hL]
  have h := cumulative hc hN hL 0 (by decide)
  rw [filter_eq_self.mpr (fun d hd => by simpa [Grid.mark] using slack_nn hl hd)] at h
  exact h.trans (by norm_num [Grid.area,Grid.mark])

theorem log_product (hd : d ∈ moduli N) (hN : 0 < N) :
    (3-slack N d)*scale N^2 ≤ modWeight d * d := by
  obtain ⟨hl,_,hs,hc,_,_⟩ := properties hd
  have he : modWeight d * d = ∏ q ∈ d.primeFactors,Real.log q := by
    unfold modWeight primeLog
    rw [prod_div_distrib,←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]
    exact div_mul_cancel₀ _ (by positivity)
  have hle : ∀ q ∈ d.primeFactors, scale N ≤ Real.log q :=
    fun q hq => scale_le_log hN (mem_filter.mp (pool hd hq)).2.2
  have heq : (3-slack N d)*scale N^2 = (Real.log d-scale N)*scale N := by
    unfold slack
    by_cases hz : scale N = 0
    · simp [hz]
    field_simp
    ring
  rw [he,heq,←sum_log_factors hs]
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp hc
  rw [he] at hle ⊢
  have ha := sub_nonneg.mpr (hle a (by simp))
  have hb := sub_nonneg.mpr (hle b (by simp))
  simp only [sum_insert,prod_insert,mem_singleton,hab,not_false_eq_true,prod_singleton,sum_singleton]
  linarith only [mul_nonneg ha hb]

theorem mass_times (hN : 0 < N) (hl : 0 < scale N) (hd : d ∈ moduli N) :
    3 - slack N d ≤ mass N d * d := by
  rw [mass,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hl)]
  exact log_product hd hN

theorem totient_upper (hN : 1000^12 ≤ N) (hd : d ∈ moduli N) :
    (d:ℝ) ≤ 1004/1000 * d.totient := by
  obtain ⟨hl,_,hs,hc,_,_⟩ := properties hd
  have he : d.totient = ∏ q ∈ d.primeFactors,(q-1) := by
    have h := Nat.totient_mul_prod_primeFactors d
    rw [Nat.prod_primeFactors_of_squarefree hs, mul_comm d.totient] at h
    exact Nat.eq_of_mul_eq_mul_left hl h
  have hb : ∀ q ∈ d.primeFactors, (q:ℝ) ≤ 1001/1000 * ((q-1:ℕ):ℝ) := by
    intro q hq
    have hq' : 1000 < q := by
      by_contra! h
      exact (mem_filter.mp (pool hd hq)).2.2.not_ge ((Nat.pow_le_pow_left h 12).trans hN)
    rw [Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
    have hq'' : (1001:ℝ) ≤ q := by exact_mod_cast hq'
    linarith
  have h := prod_le_prod₀ (fun i _ => Nat.cast_nonneg i) hb
  rw [←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs,prod_mul_distrib,
    prod_const,hc,←Nat.cast_prod,←he] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

end
end JointChen.Pair

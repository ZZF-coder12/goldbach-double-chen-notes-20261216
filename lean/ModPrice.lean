import LogModuli
import Mathlib.Data.Nat.Totient

namespace JointChen
open Finset
noncomputable section

def width (N d : ℕ) : ℝ :=
  if Real.log d ≤ 22/5 * scale N then 7/20 else 219/1000

theorem width_bounds (N d : ℕ) : 219/1000 ≤ width N d ∧ width N d ≤ 7/20 := by
  unfold width
  split <;> norm_num

theorem factor_large {N d q : ℕ} (hN : 1000^12 ≤ N) (hd : d ∈ tripleModuli N)
    (hq : q ∈ d.primeFactors) : 1000 < q := by
  have hq' := (mem_filter.mp (factors_subset hd hq)).2.2
  by_contra! h
  exact hq'.not_ge ((Nat.pow_le_pow_left h 12).trans hN)

theorem totient_compare {N d : ℕ} (hN : 1000^12 ≤ N) (hd : d ∈ tripleModuli N) :
    (d:ℝ) ≤ 1004/1000 * d.totient := by
  obtain ⟨hl,_,hs,hc,_,_⟩ := triple_mod_props hd
  have he : d.totient = ∏ q ∈ d.primeFactors,(q-1) := by
    have h := Nat.totient_mul_prod_primeFactors d
    rw [Nat.prod_primeFactors_of_squarefree hs, mul_comm d.totient] at h
    exact Nat.eq_of_mul_eq_mul_left hl h
  have hb : ∀ q ∈ d.primeFactors, (q:ℝ) ≤ 1001/1000 * ((q-1:ℕ):ℝ) := by
    intro q hq
    have hq' := factor_large hN hd hq
    rw [Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
    have hq'' : (1001:ℝ) ≤ q := by exact_mod_cast hq'
    linarith
  have h := prod_le_prod₀ (fun i _ => Nat.cast_nonneg i) hb
  rw [←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs,prod_mul_distrib,
    prod_const,hc,←Nat.cast_prod,←he] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

theorem price_identity {N d : ℕ} (hd : d ∈ tripleModuli N) :
    modWeight d * d = ∏ q ∈ d.primeFactors,Real.log q := by
  obtain ⟨hl,_,hs,_,_,_⟩ := triple_mod_props hd
  unfold modWeight primeLog
  rw [prod_div_distrib,←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]
  exact div_mul_cancel₀ _ (by positivity)

theorem log_prod_lower {N d : ℕ} (hN : 0<N) (hd : d ∈ tripleModuli N) :
    scale N ^ 3 ≤ modWeight d * d ∧
    scale N ^ 2 * (Real.log d - 2*scale N) ≤ modWeight d * d := by
  obtain ⟨_,_,hs,hc,_,_⟩ := triple_mod_props hd
  have hl : 0 ≤ scale N := div_nonneg (Real.log_natCast_nonneg _) (by norm_num)
  have hle : ∀ q ∈ d.primeFactors, scale N ≤ Real.log q :=
    fun q hq => scale_le_log hN (mem_filter.mp (factors_subset hd hq)).2.2
  rw [price_identity hd,←sum_log_factors hs]
  constructor
  · simpa only [prod_const,hc] using prod_le_prod₀ (fun _ _ => hl) hle
  · obtain ⟨a,b,c,hab,hac,hbc,he⟩ := card_eq_three.mp hc
    rw [he] at hle ⊢
    have ha := sub_nonneg.mpr (hle a (by simp))
    have hb := sub_nonneg.mpr (hle b (by simp))
    have hc' := sub_nonneg.mpr (hle c (by simp))
    simp only [sum_insert,prod_insert,mem_insert,mem_singleton,hab,hac,hbc,
      or_self,not_false_eq_true,prod_singleton,sum_singleton]
    linarith only [mul_nonneg (mul_nonneg ha hb) (Real.log_natCast_nonneg c),
      mul_nonneg hl (mul_nonneg ha hc'),mul_nonneg hl (mul_nonneg hb hc')]

theorem modWeight_nn (d : ℕ) : 0 ≤ modWeight d :=
  prod_nonneg fun q _ => primeLog_nn q

theorem price_bound {N d : ℕ} (hN : 1000^12 ≤ N) (hd : d ∈ tripleModuli N)
    (hL : 0 < scale N) :
    137/50 * (101/100) * (1001/1000 / width N d)^2 / d.totient ≤
      25 * modWeight d / scale N^3 := by
  have hN' : 0 < N := (by norm_num : 0 < 1000^12).trans_le hN
  have hp : 0 < (d.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (triple_mod_props hd).1
  have h := mul_le_mul_of_nonneg_left (totient_compare hN hd) (modWeight_nn d)
  obtain ⟨hl,hu⟩ := log_prod_lower hN' hd
  apply (div_le_div_iff₀ hp (pow_pos hL 3)).mpr
  unfold width
  split
  · linarith only [h,hl,pow_pos hL 3]
  · next hw =>
    have hc := mul_le_mul_of_nonneg_left (le_of_not_ge hw) (sq_nonneg (scale N))
    linarith only [h,hu,hc,pow_pos hL 3]

end
end JointChen

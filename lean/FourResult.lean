import BoxSieve
import BoxCombine
import BoxMain
import FourSplit
import CleanTransfer

namespace JointChen
open Finset DoubleChen.PrimeSieve Filter
noncomputable section
open scoped Classical

namespace Switch

theorem slice_upper (hGRH : ProgressionGRH) {k : ℕ} (hk : k ≤ 10)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, (N%6=0 ∨ N%6=4) → ∀ b : Bool,
      logMass (slice N b (k+1)) ≤
        sizeFactor N * (1284384/1000000) * (103/100) * BoxDP.mass k 330 + ε * normalizer N := by
  obtain ⟨C,hC,hbox⟩ := sieve_boxes hGRH k
  filter_upwards [hbox,aggregate_small k hC he,payment_bound hk,
    eventually_ge_atTop 12,first_ge 1,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1001*Real.log 4)]
    with N hb herr hmain hn hr hlog
  intro ha b
  have H := sum_boxes (cells N (k+1)) rowMain (boxMass N b)
    (mul_nonneg (localDensity_nn N) (by norm_num : (0:ℝ) ≤ 1284384/1000000))
    (mul_nonneg he.le (normalizer_nn N))
    (fun _ h i => hr.trans ((mem_cells.mp h).1 i).1)
    (box_charge hn hlog hr ha b k) (hb ha b) (error_nonneg _ _ hC fine_cost_pos) herr hmain
  unfold sizeFactor
  exact H.trans_eq (by ring)

theorem many_upper (hGRH : ProgressionGRH) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, (N%6=0 ∨ N%6=4) → ∀ b : Bool,
      logMass (many N b) ≤ sizeFactor N * (356/1000) + 7 * ε * normalizer N := by
  have H : ∀ᶠ N : ℕ in atTop, ∀ k ∈ Icc 4 10,
      (N%6=0 ∨ N%6=4) → ∀ b : Bool, logMass (slice N b (k+1)) ≤
        sizeFactor N * (1284384/1000000) * (103/100) * BoxDP.mass k 330 + ε * normalizer N :=
    (eventually_all_finset _).mpr fun k hk => slice_upper hGRH (mem_Icc.mp hk).2 he
  filter_upwards [H] with N h
  intro ha b
  rw [many_mass]
  have hh := sum_le_sum (fun k hk => h k hk ha b)
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,
    show (Icc (4:ℕ) 10).card = 7 by decide,Nat.cast_ofNat] at hh
  have h0 := sizeFactor_nn N
  have hc := mul_le_mul_of_nonneg_left BoxDP.certificate h0
  linarith only [hh,hc,h0]

theorem keep_lower (hGRH : ProgressionGRH) :
    ∀ᶠ N : ℕ in atTop, (N%6=0 ∨ N%6=4) →
      Fine.smallMain / 400 * normalizer N ≤ logMass (keep N) := by
  have he : 0 < Fine.smallMain/6000 := div_pos Fine.smallMain_pos (by norm_num)
  filter_upwards [fine_baseline hGRH he,many_upper hGRH he] with N hb hu
  intro ha
  linarith only [hb.1,hb.2,keep_split N,hu ha true,hu ha false,
    mul_nonneg Fine.smallMain_pos.le (normalizer_nn N)]

end Switch

/-- A uniform quantitative bound for the two shifted values, with the roughness
and squarefree requirements retained. The bound here is four factors per side. -/
theorem four_uniform (hGRH : ProgressionGRH) :
    lower (fun N => (cleanAt 4 N).card) :=
  Transfer.from_weight 4 Switch.keep Switch.keep_sub Switch.keep_clean
    (div_pos Fine.smallMain_pos (by norm_num)) (Switch.keep_lower hGRH)

end
end JointChen

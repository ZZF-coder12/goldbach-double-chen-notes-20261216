import BoxCharge
import BoxExtent
import FineBaseline

namespace JointChen.Switch
open Finset Filter DoubleChen.PrimeSieve
noncomputable section
open scoped Classical

def rowMain {j : ℕ} (a : Fin j → ℕ) :=
  ((100001/100000 : ℝ)*(1/1000))^j * ratio^(∑ i,a i) / 2

theorem sieve_boxes (hGRH : ProgressionGRH) (k : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, (N%6=0 ∨ N%6=4) → ∀ b,
      ∀ a ∈ cells N (k+1), boxMass N b a ≤ rowMain a *
        (localDensity N * (1284384/1000000)) + boxError k N C Fine.smallCost := by
  obtain ⟨C,hC,B,hbox⟩ := box_bounds hGRH (k+1)
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop 12,first_ge B,cut_ge_eventually Fine.w0Const,
    Fine.usable_scale Fine.P0Const hC zero_lt_one] with N hn hb hy hscale
  intro ha b a ha'
  have h5 : 5 ≤ cut N := (show 5 ≤ 11 by decide).trans (Fine.w0Const_ge.trans hy)
  obtain ⟨_,_,hD,hr,hZ,hP,_⟩ := hscale
  obtain ⟨hp,hq⟩ := cells_product_bound hn ha'
  obtain ⟨hm,he⟩ := hbox N a h5 (fun i => hb.trans ((mem_cells.mp ha').1 i).1) hq hp
  let F := tuples N a
  let M := (∑ x ∈ F, productWeight x)/2
  let E := C*Real.sqrt N*(Real.log N)^(2*(k+1))
  have hM : 0 ≤ M := div_nonneg (sum_nonneg (fun _ _ => weight_nonneg _)) (by norm_num)
  have hE : 0 ≤ E := by
    have := Real.log_natCast_nonneg N
    unfold E
    positivity
  have H := Fine.combined_upper (baseAt F productValue N b) productWeight
    (fun x => testAt N b (productValue x)) (N:=N) (fun _ _ => weight_nonneg _) hM hE hy hD hr hZ
    (fun d hd hdZ h6 hsq hf => by
      have hsize := (Nat.mul_le_mul_left 6 hdZ).trans hP
      obtain ⟨hv,herr⟩ := he d hd hsize hf
      exact switched_row F productValue productWeight b ha h6 hsq hv hE herr)
  have h1 : M ≤ rowMain a := hm
  have h2 : 0 ≤ localDensity N * (1284384/1000000) :=
    mul_nonneg (localDensity_nn _) (by norm_num)
  exact H.trans (add_le_add (mul_le_mul_of_nonneg_right h1 h2) le_rfl)

theorem aggregate_small (k : ℕ) {C ε : ℝ} (hC : 0<C) (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop,
      ((cells N (k+1)).card:ℝ) * (payMax k * boxError k N C Fine.smallCost) ≤ ε*normalizer N := by
  filter_upwards [Fine.usable_scale_pow Fine.P0Const (3*(k+1)+2)
      (aggregate_pos k hC fine_cost_pos) he,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with N hscale hlog
  obtain ⟨hy,hyN,_,_,_,_,herr⟩ := hscale
  exact error_total hC fine_cost_pos hy hyN hlog herr

end
end JointChen.Switch

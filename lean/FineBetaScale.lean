/- Adapted under Apache-2.0 from wenan4,
   https://gist.github.com/wenan4/f180ef8cece99b59eddb858e07cefe4d
   and Goldbach-Proofs Conjectures/Cuts/Task53315ea94d81272b7a2b7e5e.lean.
   This variant uses beta 5, a finer Euler bound and new step certificates. -/
import DoubleChenBetaScale

open scoped BigOperators
namespace DoubleChen.PrimeSieve.Fine

open Filter
open scoped Topology

noncomputable def bigLevel (N : ℕ) := (cut N:ℝ)^(599/100:ℝ)
noncomputable def level (N : ℕ) := ⌈bigLevel N⌉₊

private noncomputable def levelConstant : ℝ := 2^(599/100:ℝ)+1

private theorem level_upper {N : ℕ} (hN : 1≤N) :
    (level N:ℝ)≤levelConstant*(N:ℝ)^(599/1200:ℝ) := by
  let u := (N:ℝ)^(1/12:ℝ)
  have hn : 1≤(N:ℝ) := by exact_mod_cast hN
  have hn0 : 0≤(N:ℝ) := Nat.cast_nonneg _
  have hu : 1≤u := Real.one_le_rpow hn (by norm_num)
  have hy : (cut N:ℝ) ≤ 2*u := by
    unfold cut; push_cast; linarith only [Nat.floor_le (zero_le_one.trans hu),hu]
  have hD : bigLevel N ≤ 2^(599/100:ℝ)*(N:ℝ)^(599/1200:ℝ) := calc
    _ ≤ (2*u)^(599/100:ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hy (by norm_num)
    _ = _ := by dsimp [u]; rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_mul hn0]; norm_num
  have hc := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg (cut N)) (599/100:ℝ))
  change (level N:ℝ)<bigLevel N+1 at hc
  dsimp only [levelConstant]
  linarith only [hc,hD,Real.one_le_rpow hn (by norm_num : (0:ℝ)≤599/1200)]

/-- The numerical ratio 5.99 leaves a strict margin below square-root distribution:
    the exponent of the aggregate absolute error before logarithms is 1199/1200. -/
theorem usable_scale_pow (P k : ℕ) {C ε : ℝ} (hC : 0<C) (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, 2≤cut N ∧ cut N≤N ∧ 1<bigLevel N ∧
      (191/32:ℝ) < Real.log (bigLevel N)/Real.log (cut N) ∧ bigLevel N≤level N ∧
      6*(P*level N)≤N ∧
      C*(level N:ℝ)*(1+Real.log (level N))^2*Real.sqrt N*(Real.log N)^k ≤ ε*N := by
  have hB : 0<levelConstant := by unfold levelConstant; positivity
  let K := 4*C*levelConstant
  have hK : 0<K := by dsimp [K]; positivity
  have ht : Tendsto (fun x : ℝ => Real.log x^((k+2:ℕ):ℝ)/x^(1/1200:ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop ((k+2:ℕ):ℝ) (by norm_num : (0:ℝ)<1/1200)).tendsto_div_nhds_zero
  have hpow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<601/1200)).comp tendsto_natCast_atTop_atTop
  filter_upwards [cut_ge_eventually 2,eventually_ge_atTop 12,
    hpow.eventually_ge_atTop ((6*(P:ℝ)+1)*levelConstant),
    (ht.comp tendsto_natCast_atTop_atTop).eventually_lt_const (div_pos he hK),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with N hy hN hP hdec hlog
  change (6*(P:ℝ)+1)*levelConstant ≤ (N:ℝ)^(601/1200:ℝ) at hP
  change 1≤Real.log N at hlog
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hZ := level_upper (by omega : 1≤N)
  have hyN : cut N≤N := by
    by_contra! hh
    have hp := below_cut_iff.mp hh
    have hsq := (Nat.pow_le_pow_right (by omega : 0<N) (by decide : 2≤12)).trans hp
    nlinarith [show 2*N≤N*N from Nat.mul_le_mul_right _ (by omega)]
  have hyr : (1:ℝ)<cut N := by exact_mod_cast hy
  have hD : 1<bigLevel N := Real.one_lt_rpow hyr (by norm_num)
  have hZ0 : 1≤(level N:ℝ) := hD.le.trans (Nat.le_ceil _)
  have heq : (N:ℝ)^(599/1200:ℝ)*(N:ℝ)^(601/1200:ℝ)=N := by rw [←Real.rpow_add hn]; norm_num
  have hbound : (6*(P:ℝ)+1)*(level N:ℝ)≤N := calc
    _ ≤ (6*P+1)*(levelConstant*(N:ℝ)^(599/1200:ℝ)) := mul_le_mul_of_nonneg_left hZ (by positivity)
    _ = (6*P+1)*levelConstant*(N:ℝ)^(599/1200:ℝ) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hP (by positivity)).trans_eq (by rw [mul_comm,heq])
  have hZN : (level N:ℝ)≤N := by linarith only [hbound,mul_nonneg (Nat.cast_nonneg P : 0≤(P:ℝ)) (zero_le_one.trans hZ0)]
  refine ⟨hy,hyN,hD,?_,Nat.le_ceil _,?_,?_⟩
  · unfold bigLevel; rw [Real.log_rpow (by positivity),mul_div_cancel_right₀ _ (Real.log_pos hyr).ne']; norm_num
  · exact_mod_cast (show 6*((P:ℝ)*level N)≤N by linarith only [hbound,hZ0])
  · change Real.log N^((k+2:ℕ):ℝ)/(N:ℝ)^(1/1200:ℝ)<ε/K at hdec
    rw [Real.rpow_natCast,div_lt_iff₀ (Real.rpow_pos_of_pos hn _)] at hdec
    have hlogZ := Real.log_le_log (by linarith : 0<(level N:ℝ)) hZN
    have hsq := pow_le_pow_left₀ (by linarith [Real.log_nonneg hZ0] : 0≤1+Real.log (level N:ℝ))
      (by linarith : 1+Real.log (level N:ℝ)≤2*Real.log N) 2
    have hpowEq : (N:ℝ)^(599/1200:ℝ)*Real.sqrt N=(N:ℝ)^(1199/1200:ℝ) := by
      rw [Real.sqrt_eq_rpow,←Real.rpow_add hn]; norm_num
    have hmul := mul_le_mul_of_nonneg_right hdec.le (Real.rpow_pos_of_pos hn (1199/1200:ℝ)).le
    rw [mul_assoc,←Real.rpow_add hn,show (1/1200:ℝ)+1199/1200=1 by norm_num,Real.rpow_one] at hmul
    have hfinal := mul_le_mul_of_nonneg_left hmul hK.le
    rw [←mul_assoc K (ε/K) _,show K*(ε/K)=ε by field_simp] at hfinal
    calc _ ≤ C*(levelConstant*(N:ℝ)^(599/1200:ℝ))*(2*Real.log N)^2*Real.sqrt N*(Real.log N)^k := by gcongr
         _ = K*(Real.log N^(k+2)*(N:ℝ)^(1199/1200:ℝ)) := by rw [←hpowEq,pow_add]; dsimp [K]; ring
         _ ≤ _ := hfinal

theorem usable_scale (P : ℕ) {C ε : ℝ} (hC : 0<C) (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, 2≤cut N ∧ cut N≤N ∧ 1<bigLevel N ∧
      (191/32:ℝ) < Real.log (bigLevel N)/Real.log (cut N) ∧ bigLevel N≤level N ∧
      6*(P*level N)≤N ∧
      C*(level N:ℝ)*(1+Real.log (level N))^2*Real.sqrt N*(Real.log N)^4 ≤ ε*N :=
  usable_scale_pow P 4 hC he

end DoubleChen.PrimeSieve.Fine

import DoubleChenAP
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace DoubleChen
open Finset

noncomputable def lastPrimeMass (q r L U : ℕ) : ℝ :=
  ∑ p ∈ ((Ioc L U).filter (fun n => n%q=r%q)).filter Nat.Prime, Real.log p

private noncomputable def rowPsi (q r X : ℕ) : ℝ :=
  ∑ k ∈ (range (X+1)).filter (fun k => k%q=r%q), ArithmeticFunction.vonMangoldt k

private theorem row_tail {q r L U : ℕ} (hL : 2≤L) (hLU : L≤U) :
    0≤rowPsi q r U - rowPsi q r L - lastPrimeMass q r L U ∧
    rowPsi q r U - rowPsi q r L - lastPrimeMass q r L U ≤ 2*Real.sqrt U*Real.log U := by
  let F (n : ℕ) := (range (n+1)).filter (fun k => k%q=r%q)
  let S := (Ioc L U).filter (fun k => k%q=r%q)
  have sub : F L ⊆ F U := by
    intro k hk
    obtain ⟨hh,hr⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hh; omega),hr⟩
  have heq : F U \ F L = S := by ext k; dsimp [F,S]; grind
  have hh : rowPsi q r U - rowPsi q r L = ∑ k ∈ S, ArithmeticFunction.vonMangoldt k := by
    rw [← heq,sub_eq_iff_eq_add]; exact (sum_sdiff sub).symm
  have hp : (∑ k ∈ S.filter Nat.Prime, ArithmeticFunction.vonMangoldt k) = lastPrimeMass q r L U :=
    sum_congr rfl (fun k hk => ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hk).2)
  rw [hh,← sum_filter_add_sum_filter_not S Nat.Prime,hp,add_sub_cancel_left]
  refine ⟨sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg),?_⟩
  apply le_trans _ (Chebyshev.psi_sub_theta_le (by exact_mod_cast (show 1≤U by omega)))
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  intro k hk
  obtain ⟨hs,hn⟩ := mem_filter.mp hk
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hs).1
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hu⟩,hn⟩

/-- The square root is taken at the actual upper endpoint U of the last prime.
    The modulus can be larger than U. -/
theorem last_prime_error
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0<s.re → s.re<1 → DirichletCharacter.LFunction χ s=0 → s.re=1/2) :
    ∃ C : ℝ, 0<C ∧ ∀ N q r L U : ℕ, 0<q → q≤N → r.Coprime q →
      2≤L → L≤U → U≤N → 1≤Real.log N →
      |lastPrimeMass q r L U - ((U:ℝ)-L)/q.totient| ≤ C*Real.sqrt U*(Real.log N)^2 := by
  obtain ⟨C,hC,hAP⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  refine ⟨18*C+2,by positivity,?_⟩
  intro N q r L U hq hqN hr hL hLU hUN hlog
  have e (Y : ℕ) (hY : 2≤Y) (hYU : Y≤U) :
      |rowPsi q r Y - (Y:ℝ)/q.totient| ≤ 9*C*Real.sqrt U*(Real.log N)^2 := by
    apply (hAP q r Y hq hr hY).trans
    have hqq : (q:ℝ)≤N := by exact_mod_cast hqN
    have hy : (Y:ℝ)≤N := by exact_mod_cast hYU.trans hUN
    have hn : (2:ℝ)≤N := by exact_mod_cast hY.trans (hYU.trans hUN)
    have hYY : (Y:ℝ)≤U := by exact_mod_cast hYU
    have hpos : 0<Y := by omega
    have hl : Real.log (2*(q:ℝ)*Y) ≤ 3*Real.log N := by
      have hlog3 : Real.log ((N:ℝ)^3)=3*Real.log N := by rw [Real.log_pow]; norm_num
      rw [← hlog3]; apply Real.log_le_log (by positivity)
      calc 2*(q:ℝ)*Y ≤ (N:ℝ)*N*N := by gcongr
           _ = _ := by ring
    calc _ ≤ C*Real.sqrt U*(3*Real.log N)^2 := by
              gcongr
              exact Real.log_nonneg (by exact_mod_cast (show 0<2*q*Y by positivity : 1≤2*q*Y))
         _ = _ := by ring
  have hu := abs_le.mp (e U (hL.trans hLU) le_rfl)
  have hl := abs_le.mp (e L hL hLU)
  have ht := row_tail (q:=q) (r:=r) hL hLU
  have hlogU : Real.log (U:ℝ)≤Real.log (N:ℝ) := Real.log_le_log
    (by exact_mod_cast (show 0<U by omega)) (by exact_mod_cast hUN)
  have hpow : Real.log (U:ℝ)≤(Real.log N)^2 := hlogU.trans (by
    nlinarith [mul_nonneg (by linarith : 0≤Real.log N) (sub_nonneg.mpr hlog)])
  have htail := ht.2.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  rw [sub_div]
  exact abs_le.mpr ⟨by linarith only [hu.1,hl.2,htail], by
    linarith only [hu.2,hl.1,ht.1,mul_nonneg (by positivity : 0≤2*Real.sqrt U) (sq_nonneg (Real.log N))]⟩

end DoubleChen

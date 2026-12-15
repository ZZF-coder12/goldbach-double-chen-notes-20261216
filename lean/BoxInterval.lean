import TwistBound

/-!
Prime mass and character twists in the short geometric intervals used for
switching. The untwisted estimate specializes wenan4's last_prime_error
(DoubleChenLastPrime, Apache-2.0) to the modulus one.
-/

namespace JointChen.Switch
open DoubleChen.PrimeSieve Filter Finset
open scoped Topology
noncomputable section

def ratio : ℝ := 1001 / 1000

theorem one_lt_ratio : 1 < ratio := by norm_num [ratio]

theorem ratio_pos : 0 < ratio := zero_lt_one.trans one_lt_ratio

def primesAt (z b : ℕ) : Finset ℕ :=
  (Ioc (max (z-1) ⌊ratio^b⌋₊) ⌊ratio^(b+1)⌋₊).filter Nat.Prime

theorem mem_primesAt {p z b : ℕ} :
    p ∈ primesAt z b ↔ p.Prime ∧ z ≤ p ∧ ratio^b < (p : ℝ) ∧ (p : ℝ) ≤ ratio^(b+1) := by
  rw [primesAt, mem_filter, mem_Ioc, max_lt_iff, Nat.floor_lt (pow_nonneg ratio_pos.le b),
    Nat.le_floor_iff (pow_nonneg ratio_pos.le (b+1))]
  constructor
  · rintro ⟨⟨⟨hz, hl⟩, hu⟩, hp⟩
    exact ⟨hp, by omega, hl, hu⟩
  · rintro ⟨hp, hz, hl, hu⟩
    exact ⟨⟨⟨by have := hp.pos; omega, hl⟩, hu⟩, hp⟩

private theorem box_error_eventually {C : ℝ} (hC : 0 < C) :
    ∀ᶠ m : ℕ in atTop, C * Real.sqrt m * (Real.log m)^2 ≤ (1/400000000 : ℝ) * m := by
  let ε : ℝ := 1/400000000
  have hε : 0 < ε := by norm_num [ε]
  have ht : Tendsto (fun x : ℝ => (Real.log x)^(2:ℝ) / x^(1/2:ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop 1,
    (ht.comp tendsto_natCast_atTop_atTop).eventually_lt_const (div_pos hε hC)] with m hm hs
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  change (Real.log m)^(2:ℝ) / (m:ℝ)^(1/2:ℝ) < ε/C at hs
  rw [Real.rpow_ofNat, ← Real.sqrt_eq_rpow, div_lt_iff₀ (Real.sqrt_pos.2 hm')] at hs
  calc
    _ ≤ C * Real.sqrt m * (ε/C * Real.sqrt m) :=
      mul_le_mul_of_nonneg_left hs.le (by positivity)
    _ = C * (ε/C) * (Real.sqrt m)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt hm'.le, mul_div_cancel₀ _ hC.ne']

/-- Uniform in the extra cutoff z. The constant allows a relative loss of
one part in 100000 on the geometric interval length. -/
theorem primesAt_log_upper (hGRH : ProgressionGRH) :
    ∀ᶠ b : ℕ in atTop, ∀ z : ℕ,
      (∑ p ∈ primesAt z b, Real.log p) ≤ (100001/100000) * (1/1000) * ratio^b := by
  obtain ⟨C, hC, herr⟩ := DoubleChen.last_prime_error hGRH
  have hpow : Tendsto (fun b : ℕ => ratio^b) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_ratio
  have hU : Tendsto (fun b : ℕ => ⌊ratio^(b+1)⌋₊) atTop atTop := by
    have hs : Tendsto (fun b : ℕ => ratio^(b+1)) atTop atTop := by
      simp only [pow_succ]
      exact hpow.atTop_mul_const ratio_pos
    exact tendsto_nat_floor_atTop.comp hs
  filter_upwards [hpow.eventually_ge_atTop (200000000 : ℝ),
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp hU).eventually_ge_atTop 1,
    hU.eventually (box_error_eventually hC)] with b hbig hlog hsmall
  intro z
  let L := ⌊ratio^b⌋₊
  let U := ⌊ratio^(b+1)⌋₊
  have hL : 2 ≤ L := by
    apply (Nat.le_floor_iff (pow_nonneg ratio_pos.le b)).mpr
    push_cast
    linarith
  have hLU : L ≤ U := Nat.floor_mono (pow_le_pow_right₀ one_lt_ratio.le (by omega))
  have hfull :
      (∑ p ∈ primesAt z b, Real.log p) ≤ ∑ p ∈ (Ioc L U).filter Nat.Prime, Real.log p := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => Real.log_natCast_nonneg p)
    intro p hp
    obtain ⟨hi, hpr⟩ := mem_filter.mp hp
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(le_max_right _ _).trans_lt hl, hu⟩, hpr⟩
  have hu := (abs_le.mp (herr U 1 0 L U (by decide) (by omega)
    (by decide) hL hLU le_rfl hlog)).2
  have he : (∑ p ∈ (Ioc L U).filter Nat.Prime, Real.log p) - ((U : ℝ) - L) ≤
      (1/400000000 : ℝ) * U := by
    simpa [DoubleChen.lastPrimeMass, Nat.mod_one] using hu.trans hsmall
  have hupper : (U : ℝ) ≤ ratio^b * (1001/1000) := by
    rw [← show ratio = 1001/1000 from rfl, ← pow_succ]
    exact Nat.floor_le (pow_nonneg ratio_pos.le _)
  have hlower : ratio^b < (L : ℝ) + 1 := Nat.lt_floor_add_one _
  linarith only [hfull, he, hupper, hlower, hbig]

/-- Twisting does not require the cutoff to lie inside the interval. The
square-root factor is measured at its lower geometric endpoint. -/
theorem primesAt_twist (hGRH : ProgressionGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N z b q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → q ≤ N → ratio^(b+1) ≤ (N : ℝ) →
      ‖∑ p ∈ primesAt z b, χ (p : ZMod q) * (Real.log p : ℂ)‖ ≤
        C * Real.sqrt (ratio^b) * (Real.log N)^2 := by
  obtain ⟨C, hC, herr⟩ := twisted_prime_interval hGRH
  have hr := ratio_pos
  refine ⟨C * Real.sqrt ratio, by positivity, ?_⟩
  intro N z b q _ χ hχ hq hb
  let L := max (z-1) ⌊ratio^b⌋₊
  let U := ⌊ratio^(b+1)⌋₊
  have hu : (U : ℝ) ≤ ratio^(b+1) := Nat.floor_le (pow_nonneg hr.le _)
  have hU : U ≤ N := by exact_mod_cast hu.trans hb
  by_cases hl : L ≤ U
  · apply (herr N U q χ hχ hq hU L U hl le_rfl).trans
    calc
      _ ≤ C * Real.sqrt (ratio^(b+1)) * (Real.log N)^2 := by gcongr
      _ = _ := by rw [pow_succ, Real.sqrt_mul (pow_nonneg hr.le b)]; ring
  · have he : primesAt z b = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨hL, hU'⟩ := mem_Ioc.mp (mem_filter.mp hp).1
      exact hl (hL.le.trans hU')
    rw [he, sum_empty, norm_zero]
    positivity

end
end JointChen.Switch

import PrimeSimplex
import Conjectures.Goldbach.FixedTargetSinglePrimeDoubleChen

namespace JointChen
open Finset
noncomputable section
open scoped Classical

def primeLog (q : ℕ) : ℝ := Real.log q / q
def primeM (n : ℕ) := ∑ q ∈ (Icc 1 n).filter Nat.Prime, primeLog q

/-- The concrete cumulative Mertens bounds used below. -/
def logControl : Prop :=
  ∀ n : ℕ, 1 ≤ n → Real.log n - 5 ≤ primeM n ∧ primeM n ≤ Real.log n + 2

def primePool (N : ℕ) := (Icc 1 N).filter fun q => q.Prime ∧ N < q^12
def scale (N : ℕ) : ℝ := Real.log N / 12
def volumeCost (N q : ℕ) : ℝ := Real.log q - scale N + 8

theorem primeLog_nn (q : ℕ) : 0 ≤ primeLog q :=
  div_nonneg (Real.log_natCast_nonneg q) (Nat.cast_nonneg _)

theorem primeLog_le_one {q : ℕ} (hq : 0 < q) : primeLog q ≤ 1 := by
  have h : 0 < (q:ℝ) := by exact_mod_cast hq
  exact (div_le_one h).mpr ((Real.log_le_sub_one_of_pos h).trans (sub_le_self _ zero_le_one))

theorem scale_le_log {q N : ℕ} (hN : 0 < N) (hq : N < q^12) :
    scale N ≤ Real.log q := by
  have h := Real.log_le_log (by exact_mod_cast hN : 0 < (N:ℝ))
    (by exact_mod_cast hq.le : (N:ℝ) ≤ (q:ℝ)^12)
  rw [Real.log_pow] at h
  norm_num at h
  unfold scale
  linarith

theorem log_prefix (hcontrol : logControl) {N : ℕ} (hN : 0 < N)
    (q : ℕ) (hq : q ∈ primePool N) :
    Simplex.prefixMass (primePool N) primeLog q ≤ volumeCost N q := by
  let F := primePool N
  have hn : F.Nonempty := ⟨q,hq⟩
  let r := F.min' hn
  have hr : r ∈ F := min'_mem F hn
  have hmin (p) (hp : p ∈ F) : r ≤ p := min'_le F p hp
  have hrq := hmin q hq
  have hrp := (mem_filter.mp hr).2.1
  have hrl := scale_le_log hN (mem_filter.mp hr).2.2
  let X := F.filter fun p => p ≤ q
  let Y := (Icc 1 r).filter Nat.Prime
  let Z := (Icc 1 q).filter Nat.Prime
  have hsub : X ∪ Y ⊆ Z := by
    intro p hp
    rcases mem_union.mp hp with hx | hy
    · obtain ⟨hp,hpq⟩ := mem_filter.mp hx
      have hpr := (mem_filter.mp hp).2.1
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos,hpq⟩,hpr⟩
    · obtain ⟨hp,hpr⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos,(mem_Icc.mp hp).2.trans hrq⟩,hpr⟩
  have hint : X ∩ Y ⊆ {r} := by
    intro p hp
    obtain ⟨hx,hy⟩ := mem_inter.mp hp
    exact mem_singleton.mpr (Nat.le_antisymm (mem_Icc.mp (mem_filter.mp hy).1).2
      (hmin p (mem_filter.mp hx).1))
  have hi : (∑ p ∈ X ∩ Y, primeLog p) ≤ 1 := by
    have h := sum_le_sum_of_subset_of_nonneg (f := primeLog) hint (fun i _ _ => primeLog_nn i)
    rw [sum_singleton] at h
    exact h.trans (primeLog_le_one hrp.pos)
  have hu : (∑ p ∈ X ∪ Y, primeLog p) ≤ primeM q :=
    sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => primeLog_nn i)
  have he : (∑ p ∈ X ∪ Y,primeLog p) + (∑ p ∈ X ∩ Y,primeLog p) =
      (∑ p ∈ X,primeLog p) + primeM r := sum_union_inter
  change (∑ p ∈ X,primeLog p) ≤ Real.log q - scale N + 8
  linarith only [he,hi,hu,hrl,(hcontrol r hrp.pos).1,(hcontrol q (hrp.pos.trans_le hrq)).2]

def tripleModuli (N : ℕ) := shortModuli N 8 3
def modWeight (d : ℕ) := ∏ q ∈ d.primeFactors, primeLog q

theorem triple_mod_props {N d : ℕ} (hd : d ∈ tripleModuli N) :
    1 ≤ d ∧ d ≤ N ∧ Squarefree d ∧ d.primeFactors.card = 3 ∧
    sift N d ∧ d^12 ≤ N^5 := by
  obtain ⟨hi,hs,hc,hf,hp⟩ := mem_filter.mp hd
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  refine ⟨hl,hu,hs,hc,hf,(Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp ?_⟩
  rw [←pow_mul,←pow_mul]
  exact hp

theorem factors_subset {N d : ℕ} (hd : d ∈ tripleModuli N) : d.primeFactors ⊆ primePool N := by
  intro q hq
  obtain ⟨hl,hu,_,_,hs,_⟩ := triple_mod_props hd
  obtain ⟨hp,hdv,_⟩ := Nat.mem_primeFactors.mp hq
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,(Nat.le_of_dvd hl hdv).trans hu⟩,hp,hs q hp hdv⟩

theorem sum_log_factors {d : ℕ} (hd : Squarefree d) :
    ∑ q ∈ d.primeFactors, Real.log q = Real.log d := by
  have he : (∏ q ∈ d.primeFactors,(q:ℝ)) = (d:ℝ) := by
    rw [←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hd]
  exact (Real.log_prod (s:=d.primeFactors) (f:=fun q => (q:ℝ))
    (fun _ hq => by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero)).symm.trans (congrArg Real.log he)

theorem log_le_five {N d : ℕ} (hd : d ∈ tripleModuli N) : Real.log d ≤ 5 * scale N := by
  obtain ⟨hl,_,_,_,_,hp⟩ := triple_mod_props hd
  have h := Real.log_le_log (by positivity : (0:ℝ)<(d:ℝ)^12)
    (by exact_mod_cast hp : (d:ℝ)^12 ≤ (N:ℝ)^5)
  rw [Real.log_pow,Real.log_pow] at h
  norm_num at h
  unfold scale
  linarith

/-- The log-weight of all squarefree triple moduli below the EKR threshold. -/
theorem moduli_total (hcontrol : logControl) {N : ℕ} (hN : 0 < N) :
    36 * (∑ d ∈ tripleModuli N, modWeight d) ≤ (2*scale N+24)^3 := by
  let B := 2*scale N+24
  have hL : 0 ≤ scale N := div_nonneg (Real.log_natCast_nonneg _) (by norm_num)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let A := Simplex.admissible (primePool N) (volumeCost N) 3 B
  have hmap : (tripleModuli N).image Nat.primeFactors ⊆ A := by
    intro s hs
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
    obtain ⟨_,_,hs,hc,_,_⟩ := triple_mod_props hd
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨factors_subset hd,hc⟩,?_⟩
    simp only [volumeCost, sum_add_distrib, sum_sub_distrib,sum_const,nsmul_eq_mul,
      hc,sum_log_factors hs,B]
    norm_num
    linarith only [log_le_five hd]
  have hinj : Set.InjOn Nat.primeFactors (tripleModuli N) := by
    intro d hd e he heq
    have hd' := (triple_mod_props hd).2.2.1
    have he' := (triple_mod_props he).2.2.1
    exact (Nat.prod_primeFactors_of_squarefree hd').symm.trans
      ((congrArg (fun s : Finset ℕ => ∏ q ∈ s, q) heq).trans (Nat.prod_primeFactors_of_squarefree he'))
  have hs : (∑ d ∈ tripleModuli N,modWeight d) ≤
      Simplex.mass (primePool N) primeLog (volumeCost N) 3 B := by
    have h := sum_le_sum_of_subset_of_nonneg (f:=fun s => ∏ q ∈ s,primeLog q)
      hmap (fun s _ _ => prod_nonneg (fun q _ => primeLog_nn q))
    rw [sum_image hinj] at h
    exact h
  have hu := Simplex.mass_bound (primePool N) primeLog (volumeCost N)
    (fun q _ => primeLog_nn q) (log_prefix hcontrol hN) 3 hB
  norm_num [Nat.factorial] at hu
  exact (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 36)).trans hu

end
end JointChen

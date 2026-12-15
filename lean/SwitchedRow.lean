import BoxProjection
import SwitchedRoots

/- The fibre-sum/CRT argument is adapted from DoubleChenPrimeRows by wenan4
   (Apache-2.0), https://gist.github.com/wenan4/f180ef8cece99b59eddb858e07cefe4d . -/
namespace JointChen.Switch
open DoubleChen.PrimeSieve Finset
noncomputable section
open scoped Classical

variable {α : Type*} {N d : ℕ}

def baseAt (F : Finset α) (v : α → ℕ) (N : ℕ) (b : Bool) :=
  F.filter (fun x => Nat.ModEq 6 (v x) (key N b))

def rowAt (F : Finset α) (v : α → ℕ) (w : α → ℝ) (N : ℕ) (b : Bool) (d : ℕ) :=
  ∑ x ∈ (baseAt F v N b).filter (fun x => d ∣ testAt N b (v x)), w x

theorem switched_row (F : Finset α) (v : α → ℕ) (w : α → ℝ) (b : Bool)
    (ha : N%6=0 ∨ N%6=4) (h6 : Nat.Coprime 6 d) (hsq : Squarefree d)
    (hv : ∀ x ∈ F, (v x).Coprime d) {E : ℝ} (he : 0≤E)
    (herr : ∀ a : ℕ, a.Coprime (6*d) →
      |restricted F v w (6*d) a - (∑ x ∈ F,w x)/(6*d).totient| ≤ E) :
    |rowAt F v w N b d - density N d * ((∑ x ∈ F,w x)/2)| ≤ 2^d.primeFactors.card * E := by
  have : NeZero d := ⟨hsq.ne_zero⟩
  let S := (baseAt F v N b).filter fun x => d ∣ testAt N b (v x)
  let J := (univ : Finset (ZMod d)).filter fun y =>
    IsUnit y ∧ (y-anchor N b)*(y-((N+2:ℕ):ZMod d))=0
  let a (y : ZMod d) := (Nat.chineseRemainder h6 (key N b) y.val).val
  have rc : J.card = rootCount N d := by
    rw [←switched_count N b hsq]
    unfold countAt RootAt J
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have target (x) (hx : x ∈ S) : (v x : ZMod d) ∈ J :=
    mem_filter.mpr ⟨mem_univ _,(ZMod.isUnit_iff_coprime ..).mpr (hv x (mem_filter.mp (mem_filter.mp hx).1).1),
      (test_iff N b d (v x)).mp (mem_filter.mp hx).2⟩
  have hc (y : ZMod d) (hy : y ∈ J) : (a y).Coprime (6*d) := by
    obtain ⟨h1,h2⟩ := (Nat.chineseRemainder h6 (key N b) y.val).property
    have hu : y.val.Coprime d := (ZMod.isUnit_iff_coprime ..).mp (by simpa using (mem_filter.mp hy).2.1)
    exact Nat.coprime_mul_iff_right.mpr ⟨h1.gcd_eq.trans (key_coprime ha b),h2.gcd_eq.trans hu⟩
  have clas (y : ZMod d) (x : α) : Nat.ModEq (6*d) (v x) (a y) ↔
      Nat.ModEq 6 (v x) (key N b) ∧ (v x:ZMod d)=y := by
    obtain ⟨h1,h2⟩ := (Nat.chineseRemainder h6 (key N b) y.val).property
    have eqd : Nat.ModEq d (v x) y.val ↔ (v x:ZMod d)=y := by
      rw [←ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
    rw [←Nat.modEq_and_modEq_iff_modEq_mul h6]
    exact ⟨fun ⟨h,k⟩ => ⟨h.trans h1,eqd.mp (k.trans h2)⟩,
      fun ⟨h,k⟩ => ⟨h.trans h1.symm,(eqd.mpr k).trans h2.symm⟩⟩
  have sumEq : rowAt F v w N b d = ∑ y ∈ J, restricted F v w (6*d) (a y) := by
    change (∑ x∈S,w x) = _
    rw [←sum_fiberwise_of_maps_to target w]
    apply sum_congr rfl
    intro y hy
    apply sum_congr _ (fun _ _ => rfl)
    ext x
    simp only [S,baseAt,mem_filter]
    constructor
    · rintro ⟨⟨⟨hx,hm⟩,_⟩,heq⟩
      exact ⟨hx,(clas y x).mpr ⟨hm,heq⟩⟩
    · rintro ⟨hx,hi⟩
      obtain ⟨hm,heq⟩ := (clas y x).mp hi
      exact ⟨⟨⟨hx,hm⟩,(test_iff N b d (v x)).mpr (heq ▸ (mem_filter.mp hy).2.2)⟩,heq⟩
  let M := (∑ x ∈ F,w x)/(6*d).totient
  have mainEq : (∑ _y ∈ J,M)=density N d*((∑ x ∈ F,w x)/2) := by
    simp only [sum_const,nsmul_eq_mul,rc]
    dsimp [M,density]
    rw [Nat.totient_mul h6,show Nat.totient 6=2 by decide,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [sumEq,←mainEq,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (fun y hy => herr (a y) (hc y hy))).trans
  simp only [sum_const,nsmul_eq_mul,rc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast squarefree_root_bound N d hsq) he

end
end JointChen.Switch

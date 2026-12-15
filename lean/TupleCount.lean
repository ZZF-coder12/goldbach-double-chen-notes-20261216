import BoxProjection
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Squarefree

namespace JointChen.Switch
open Finset
noncomputable section
open scoped Classical

def ordering {m j : ℕ} (e : Fin j ≃ ↥m.primeFactors) (i : Fin j) := (e i).val

def orders (j m : ℕ) : Finset (Fin j → ℕ) :=
  (univ : Finset (Fin j ≃ ↥m.primeFactors)).image ordering

variable {m j : ℕ} {x : Fin j → ℕ}

theorem card_orders (hc : m.primeFactors.card = j) : (orders j m).card = j.factorial := by
  have hi : Function.Injective (ordering (m:=m) (j:=j)) := by
    intro e f h
    exact Equiv.ext (fun i => Subtype.ext (congrFun h i))
  have eqv : Fin j ≃ ↥m.primeFactors := Fintype.equivOfCardEq (by simp [hc])
  rw [orders,card_image_of_injective _ hi,card_univ,Fintype.card_equiv eqv,Fintype.card_fin]

theorem coord_orders (h : x ∈ orders j m) (i : Fin j) : x i ∈ m.primeFactors := by
  obtain ⟨e,_,rfl⟩ := mem_image.mp h
  exact (e i).property

theorem value_orders (hs : Squarefree m) (h : x ∈ orders j m) : productValue x = m := by
  obtain ⟨e,_,rfl⟩ := mem_image.mp h
  calc
    _ = ∏ i : ↥m.primeFactors, (i : ℕ) := e.prod_comp (fun i => (i : ℕ))
    _ = ∏ i ∈ m.primeFactors, i := prod_attach m.primeFactors (fun x => x)
    _ = m := Nat.prod_primeFactors_of_squarefree hs

/-- Charge all the orderings at once to a disjoint family of finite boxes. -/
theorem tuple_charge {ι : Type*} (S : Finset ℕ) (m : ℕ → ℕ) (j : ℕ)
    (T : Finset ι) (A : ι → Finset (Fin j → ℕ))
    (w : ι → (Fin j → ℕ) → ℝ) (loc : (Fin j → ℕ) → ι)
    (hi : Set.InjOn m S)
    (hc : ∀ p ∈ S, (m p).primeFactors.card = j)
    (hs : ∀ p ∈ S, Squarefree (m p))
    (hw : ∀ a ∈ T, ∀ x ∈ A a, 0 ≤ w a x)
    (hb : ∀ p ∈ S, ∀ x ∈ orders j (m p),
      loc x ∈ T ∧ x ∈ A (loc x) ∧ Real.log p ≤ w (loc x) x) :
    (j.factorial : ℝ) * (∑ p ∈ S, Real.log p) ≤ ∑ a ∈ T, ∑ x ∈ A a, w a x := by
  let U := S.sigma fun p => orders j (m p)
  let V := T.sigma A
  let e (z : Σ _ : ℕ, Fin j → ℕ) : Σ _ : ι, Fin j → ℕ := ⟨loc z.2,z.2⟩
  have ei : Set.InjOn e U := by
    rintro ⟨p,x⟩ h ⟨q,y⟩ h' he
    have hxy : x = y := congrArg (fun z : Σ _ : ι, Fin j → ℕ => z.2) he
    subst y
    obtain ⟨hp,hx⟩ := mem_sigma.mp h
    obtain ⟨hq,hy⟩ := mem_sigma.mp h'
    have hpq : p = q := hi hp hq ((value_orders (hs p hp) hx).symm.trans (value_orders (hs q hq) hy))
    rw [hpq]
  have eu : U.image e ⊆ V := by
    intro z hz
    obtain ⟨⟨p,x⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨hp,hx⟩ := mem_sigma.mp h
    have hm := hb p hp x hx
    exact mem_sigma.mpr ⟨hm.1,hm.2.1⟩
  calc
    _ = ∑ z ∈ U, Real.log z.1 := by
      rw [mul_sum]
      unfold U
      rw [sum_sigma]
      apply sum_congr rfl
      intro p hp
      change (j.factorial:ℝ) * Real.log p = ∑ _ ∈ orders j (m p), Real.log p
      rw [sum_const,nsmul_eq_mul,card_orders (hc p hp)]
    _ ≤ ∑ z ∈ V, w z.1 z.2 := by
      apply sum_le_sum_of_injOn e ei eu
      · rintro ⟨p,x⟩ hz
        obtain ⟨hp,hx⟩ := mem_sigma.mp hz
        exact (hb p hp x hx).2.2
      · rintro ⟨a,x⟩ hz _
        obtain ⟨ha,hx⟩ := mem_sigma.mp hz
        exact hw a ha x hx
    _ = _ := sum_sigma T A (fun z => w z.1 z.2)

end
end JointChen.Switch

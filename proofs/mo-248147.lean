import OMAStatements.S_mo_248147

-- Problem: MathOverflow 248147, as formalized (level-set counts as coefficients in the additive
-- monoid algebra of overlap matrices).
-- Proof: expanding the product of binomials, factor a is the sum over masks b of the monomial with
-- exponent atom a b; products over coordinates and pushing forward along the score give the counts.

namespace OMA.P_mo_248147
open OMA.S_mo_248147 Finset

lemma prod_single' {ι : Type*} {k : ℕ} (s : Finset ι) (g : ι → Overlaps k) :
    ∏ j ∈ s, (AddMonoidAlgebra.single (g j) (1 : ℕ) : Count k) =
      AddMonoidAlgebra.single (∑ j ∈ s, g j) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, AddMonoidAlgebra.single_mul_single,
      mul_one]

lemma atom_sum {k : ℕ} (a b : Mask k) :
    (∑ j, if b j = true then column a j else 0) = atom a b := by
  funext i l
  have h : ∀ j, (if b j = true then column a j else (0 : Overlaps k)) i l =
      if l = j then (if b j = true then (a i).toNat else 0) else 0 := by
    intro j
    by_cases hb : b j = true <;> by_cases hl : l = j <;> simp [column, hb, hl]
  rw [Finset.sum_apply, Finset.sum_apply]
  simp only [h]
  rw [Finset.sum_ite_eq]
  cases hA : a i <;> cases hB : b l <;> simp [atom, hA, hB]

lemma factor_eq {k : ℕ} (a : Mask k) :
    factor a = ∑ b : Mask k, AddMonoidAlgebra.single (atom a b) 1 := by
  classical
  unfold factor
  have h1 : ∀ j : Fin k, (1 + AddMonoidAlgebra.single (column a j) 1 : Count k) =
      ∑ c : Bool, (AddMonoidAlgebra.single (if c = true then column a j else 0) 1 : Count k) := by
    intro j
    rw [Fintype.sum_bool, add_comm]
    rfl
  simp only [h1]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [prod_single', atom_sum]

lemma prod_factor {d k : ℕ} (a : Fin d → Mask k) :
    ∏ t, factor (a t) = ∑ b : Fin d → Mask k, AddMonoidAlgebra.single (overlaps a b) 1 := by
  classical
  simp only [factor_eq]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [prod_single']
  rfl

lemma push_sum {k : ℕ} {T : Type*} [Fintype T] (f : ℕ → ℝ) (g : T → Overlaps k) (s : ℝ) :
    push f (∑ b : T, AddMonoidAlgebra.single (g b) 1) s = countAt (fun b => score f (g b)) s := by
  classical
  let φ : Count k →+ ℕ :=
    { toFun := fun c => push f c s
      map_zero' := by simp [push]
      map_add' := fun x y => by
        simp [push, AddMonoidAlgebra.mapDomain_add, AddMonoidAlgebra.coeff_add] }
  have h : push f (∑ b : T, AddMonoidAlgebra.single (g b) 1) s =
      ∑ b : T, push f (AddMonoidAlgebra.single (g b) 1) s := map_sum φ _ _
  rw [h]
  unfold countAt
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  simp only [push, AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]

end OMA.P_mo_248147

open OMA.S_mo_248147 OMA.P_mo_248147 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_248147.main := by
  intro d k f s
  refine ⟨fun a => ?_, ?_⟩
  · rw [prod_factor, push_sum]
  · classical
    have e : (∑ a : Mask k, ∑ b : Mask k, (AddMonoidAlgebra.single (atom a b) 1 : Count k)) =
        ∑ ab : Mask k × Mask k, AddMonoidAlgebra.single (atom ab.1 ab.2) 1 := by
      rw [← Finset.univ_product_univ, Finset.sum_product]
    have h : (∑ a : Mask k, factor a) ^ d =
        ∑ z : Fin d → Mask k × Mask k,
          AddMonoidAlgebra.single (overlaps (fun t => (z t).1) (fun t => (z t).2)) 1 := by
      simp only [factor_eq]
      rw [e, ← Fin.prod_const d, Finset.prod_univ_sum, Fintype.piFinset_univ]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [prod_single']
      rfl
    rw [h, push_sum]

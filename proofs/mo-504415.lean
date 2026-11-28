import OMAStatements.S_mo_504415
import Mathlib

-- Problem: MathOverflow 504415 (are the two canonical comparison maps isomorphisms), as formalized.
-- Refutation: the package has degenerate models. Take both categories to be the one-object
-- category of the multiplicative monoid of naturals, all functors identities or projections, and
-- both canonical transformations given by 0, which is not invertible.

namespace OMA.P_mo_504415
open OMA.S_mo_504415
open CategoryTheory

universe u

universe v w

theorem disproof_aux : ¬ (∀ (DX DY : Type u) [Category.{max v w} DX] [Category.{max v w} DY]
    (d : DerivedGeomMorphism.{u, v, w} DX DY) (F : DY) (G : DX),
    IsIso (d.can1App F G) ∧ IsIso (d.can2App F G)) := by
  intro h
  let cX : Category.{max v w} (ULift.{u} Unit) :=
    { Hom := fun _ _ => ULift.{max v w} ℕ
      id := fun _ => ⟨1⟩
      comp := fun f g => ⟨f.down * g.down⟩
      id_comp := fun f => ULift.ext _ _ (one_mul _)
      comp_id := fun f => ULift.ext _ _ (mul_one _)
      assoc := fun f g k => ULift.ext _ _ (mul_assoc _ _ _) }
  let cY : Category.{max v w} PUnit.{u+1} :=
    { Hom := fun _ _ => ULift.{max v w} ℕ
      id := fun _ => ⟨1⟩
      comp := fun f g => ⟨f.down * g.down⟩
      id_comp := fun f => ULift.ext _ _ (one_mul _)
      comp_id := fun f => ULift.ext _ _ (mul_one _)
      assoc := fun f g k => ULift.ext _ _ (mul_assoc _ _ _) }
  let iS : PUnit.{u+1} ⥤ ULift.{u} Unit :=
    { obj := fun _ => ⟨()⟩
      map := fun f => (⟨ULift.down f⟩ : ULift.{max v w} ℕ)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let iL : ULift.{u} Unit ⥤ PUnit.{u+1} :=
    { obj := fun _ => PUnit.unit
      map := fun f => (⟨ULift.down f⟩ : ULift.{max v w} ℕ)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let d : DerivedGeomMorphism.{u, v, w} (ULift.{u} Unit) PUnit.{u+1} :=
    { iStar := iS
      iLower := iL
      adj := Adjunction.mkOfHomEquiv
        { homEquiv := fun _ _ =>
            { toFun := fun f => (⟨ULift.down f⟩ : ULift.{max v w} ℕ)
              invFun := fun g => (⟨ULift.down g⟩ : ULift.{max v w} ℕ)
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          homEquiv_naturality_left_symm := fun _ _ => rfl
          homEquiv_naturality_right := fun _ _ => rfl }
      tensorX := CategoryTheory.Prod.snd _ _
      tensorY := CategoryTheory.Prod.snd _ _
      RHomX := CategoryTheory.Prod.snd _ _
      RHomY := CategoryTheory.Prod.snd _ _
      tensorHomAdjX := fun _ => Adjunction.mkOfHomEquiv
        { homEquiv := fun _ _ => Equiv.refl _
          homEquiv_naturality_left_symm := fun _ _ => rfl
          homEquiv_naturality_right := fun _ _ => rfl }
      tensorHomAdjY := fun _ => Adjunction.mkOfHomEquiv
        { homEquiv := fun _ _ => Equiv.refl _
          homEquiv_naturality_left_symm := fun _ _ => rfl
          homEquiv_naturality_right := fun _ _ => rfl }
      iStarTensor := NatIso.ofComponents (fun _ => Iso.refl _)
        (fun f => ULift.ext _ _ (by change (_ * 1 : ℕ) = 1 * _; simp))
      projFormula := NatIso.ofComponents (fun _ => Iso.refl _)
        (fun f => ULift.ext _ _ (by change (_ * 1 : ℕ) = 1 * _; simp))
      can1 :=
        { app := fun _ => (⟨0⟩ : ULift.{max v w} ℕ)
          naturality := fun _ _ f => ULift.ext _ _ (by change (_ * 0 : ℕ) = 0 * _; simp) }
      can2 :=
        { app := fun _ => (⟨0⟩ : ULift.{max v w} ℕ)
          naturality := fun _ _ f => ULift.ext _ _ (by change (_ * 0 : ℕ) = 0 * _; simp) } }
  obtain ⟨inv, h1, -⟩ := (h (ULift.{u} Unit) PUnit.{u+1} d PUnit.unit ⟨()⟩).1.out
  have h2 : (0 * ULift.down inv : ℕ) = 1 := congrArg ULift.down h1
  simp at h2

end OMA.P_mo_504415

open CategoryTheory in
open OMA.S_mo_504415 OMA.P_mo_504415 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504415.main) := by
  exact disproof_aux

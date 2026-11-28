import OMAStatements.S_mo_432164
import Mathlib

-- Problem: MathOverflow 432164 (sizes of images of an integer polynomial modulo m and m p).
-- Proof: reduction mod m maps the image mod m p onto the image mod m with fibres of size at most
-- p, which gives both bounds. For P = 2 x^3 + 1 and p = 2 the image mod 4 has 2 units and the
-- image mod 8 has 3, and 2 does not divide 3.

open Polynomial

namespace OMA.P_mo_432164

open OMA.S_mo_432164 Finset

theorem part1 (P : ℤ[X]) (m p : ℕ) [NeZero m] [NeZero p] [NeZero (m * p)] :
    (imageSet P m).card ≤ (imageSet P (m * p)).card ∧
      (imageSet P (m * p)).card ≤ p * (imageSet P m).card := by
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ : ZMod (m * p) →+* ZMod m, φ = ZMod.castHom (Dvd.intro p rfl) (ZMod m) :=
    ⟨_, rfl⟩
  have hsurj : Function.Surjective φ := by
    rw [hφ]; exact ZMod.castHom_surjective _
  have hcomm : ∀ x, φ (P.eval₂ (Int.castRingHom (ZMod (m * p))) x) =
      P.eval₂ (Int.castRingHom (ZMod m)) (φ x) := by
    intro x
    rw [Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext_int _ _
  have himg : imageSet P m = (imageSet P (m * p)).image φ := by
    unfold imageSet
    ext y
    simp only [mem_image, mem_univ, true_and, exists_exists_eq_and]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨x', rfl⟩ := hsurj x
      exact ⟨x', hcomm x'⟩
    · rintro ⟨x, rfl⟩
      exact ⟨φ x, (hcomm x).symm⟩
  have hval : ∀ x, (φ x).val = x.val % m := by
    intro x
    rw [hφ, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  rw [himg]
  refine ⟨card_image_le, ?_⟩
  apply card_le_mul_card_image
  intro a _
  have hsub : (imageSet P (m * p)).filter (fun x => φ x = a) ⊆
      (range p).image (fun i => ((a.val + m * i : ℕ) : ZMod (m * p))) := by
    intro x hx
    rw [mem_filter] at hx
    refine mem_image.mpr ⟨x.val / m, mem_range.mpr ?_, ?_⟩
    · exact Nat.div_lt_of_lt_mul (ZMod.val_lt x)
    · rw [← hx.2, hval, Nat.mod_add_div, ZMod.natCast_zmod_val]
  exact (card_le_card hsub).trans (card_image_le.trans (by simp))

theorem evalP (m : ℕ) [NeZero m] (x : ZMod m) :
    (2 * X ^ 3 + 1 : ℤ[X]).eval₂ (Int.castRingHom (ZMod m)) x = 2 * x ^ 3 + 1 := by
  simp

theorem u2 (inst : NeZero (2 ^ 2)) : @unitsInImage (2 * X ^ 3 + 1) 2 2 inst = 2 := by
  have h : inst = (⟨by decide⟩ : NeZero (2 ^ 2)) := rfl
  subst h
  unfold unitsInImage imageSet
  simp only [evalP]
  decide

theorem u3 (inst : NeZero (2 ^ 3)) : @unitsInImage (2 * X ^ 3 + 1) 2 3 inst = 3 := by
  have h : inst = (⟨by decide⟩ : NeZero (2 ^ 3)) := rfl
  subst h
  unfold unitsInImage imageSet
  simp only [evalP]
  decide

end OMA.P_mo_432164

theorem OMA.solution : type_of% @OMA.S_mo_432164.main := by
  refine ⟨fun P m p _ _ => OMA.P_mo_432164.part1 P m p, 2 * X ^ 3 + 1, 2, 2, Nat.prime_two, by norm_num, ?_⟩
  intro h
  rw [OMA.P_mo_432164.u2, OMA.P_mo_432164.u3] at h
  exact absurd h (by decide)

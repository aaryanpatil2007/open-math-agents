import OMAStatements.S_mo_326141
import Mathlib

-- Problem: MathOverflow 326141 (number of upper sets visited by an upper-set subdivision).
-- Proof: fix a linear extension f. The family of all sets (up x) meet {y : f a <= f y}, with the
-- whole set and the empty set allowed for the factors, has at most (n + 1)^2 members; a member
-- with f-minimal element k and no least element is the union of its part above k in f and its
-- part above k in the order, and their intersection is again a member.

namespace OMA.P_mo_326141

open OMA.S_mo_326141 Finset

theorem key {α : Type*} [Fintype α] [DecidableEq α] [PartialOrder α]
    {β : Type*} [LinearOrder β] (f : α → β) (hinj : Function.Injective f)
    (hmono : ∀ a b, a ≤ b → f a ≤ f b) :
    ∃ F : Finset (Finset α),
      F.card ≤ (Fintype.card α + 1) ^ 2 ∧ SubdivisionFamily F := by
  classical
  obtain ⟨up, hup0, hup1⟩ : ∃ up : Option α → Finset α,
      (∀ y, y ∈ up none) ∧ ∀ x y, y ∈ up (some x) ↔ x ≤ y :=
    ⟨fun i => i.elim univ (fun x => univ.filter (fun y => x ≤ y)), by simp, by simp⟩
  obtain ⟨T, hT0, hT1⟩ : ∃ T : Option α → Finset α,
      (∀ y, y ∉ T none) ∧ ∀ a y, y ∈ T (some a) ↔ f a ≤ f y :=
    ⟨fun i => i.elim ∅ (fun a => univ.filter (fun y => f a ≤ f y)), by simp, by simp⟩
  have hupU : ∀ i a b, a ≤ b → a ∈ up i → b ∈ up i := by
    intro i a b hab ha
    cases i with
    | none => exact hup0 b
    | some x => rw [hup1] at ha ⊢; exact ha.trans hab
  have hTU : ∀ j a, a ∈ T j → ∀ b, f a ≤ f b → b ∈ T j := by
    intro j a ha b hab
    cases j with
    | none => exact absurd ha (hT0 a)
    | some x => rw [hT1] at ha ⊢; exact ha.trans hab
  refine ⟨(univ : Finset (Option α × Option α)).image (fun q => up q.1 ∩ T q.2), ?_, ?_⟩
  · refine card_image_le.trans ?_
    simp [Fintype.card_prod, Fintype.card_option, sq]
  have hA : ∀ i (S : Finset α), (∀ a ∈ S, ∀ b, f a ≤ f b → b ∈ S) →
      up i ∩ S ∈ (univ : Finset (Option α × Option α)).image (fun q => up q.1 ∩ T q.2) := by
    intro i S hS
    by_cases h : (up i ∩ S).Nonempty
    · obtain ⟨k, hk, hmin⟩ := exists_min_image _ f h
      refine mem_image.mpr ⟨(i, some k), mem_univ _, ?_⟩
      ext y
      simp only [mem_inter, hT1]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, hS k (mem_inter.mp hk).2 y h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, hmin y (mem_inter.mpr ⟨h1, h2⟩)⟩
    · refine mem_image.mpr ⟨(none, none), mem_univ _, ?_⟩
      rw [not_nonempty_iff_eq_empty.mp h]
      ext y
      simp [hT0]
  refine ⟨?_, ?_, ?_⟩
  · have := hA none univ (fun _ _ _ _ => mem_univ _)
    have h2 : up none ∩ univ = univ := by
      ext y; simp [hup0]
    rwa [h2] at this
  · intro U hU
    obtain ⟨⟨i, j⟩, -, rfl⟩ := mem_image.mp hU
    intro a b hab ha
    simp only [coe_inter, Set.mem_inter_iff, mem_coe] at ha ⊢
    exact ⟨hupU i a b hab ha.1, hTU j a ha.2 b (hmono a b hab)⟩
  · intro U hU
    obtain ⟨⟨i, j⟩, -, rfl⟩ := mem_image.mp hU
    by_cases hne : (up i ∩ T j).Nonempty
    swap
    · left; exact not_nonempty_iff_eq_empty.mp hne
    obtain ⟨k, hk, hmin⟩ := exists_min_image _ f hne
    by_cases hleast : ∀ y ∈ up i ∩ T j, k ≤ y
    · right; left; exact ⟨k, hk, hleast⟩
    right; right
    obtain ⟨z, hz, hkz⟩ : ∃ z ∈ up i ∩ T j, ¬ k ≤ z := by
      by_contra h
      exact hleast (fun y hy => by_contra fun h2 => h ⟨y, hy, h2⟩)
    have hk1 := (mem_inter.mp hk).1
    have hk2 := (mem_inter.mp hk).2
    have hVW : (up i ∩ (T j).filter (fun y => f k < f y)) ∩
        (up (some k) ∩ univ.filter (fun y => f k ≤ f y)) =
        up (some k) ∩ univ.filter (fun y => f k < f y) := by
      ext y
      simp only [mem_inter, mem_filter, mem_univ, true_and, hup1]
      constructor
      · rintro ⟨⟨-, -, h3⟩, h4, -⟩
        exact ⟨h4, h3⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨hupU i k y h1 hk1, hTU j k hk2 y h2.le, h2⟩, h1, h2.le⟩
    refine ⟨up i ∩ (T j).filter (fun y => f k < f y), hA _ _ ?_,
      up (some k) ∩ univ.filter (fun y => f k ≤ f y), hA _ _ ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha b hab
      rw [mem_filter] at ha ⊢
      exact ⟨hTU j a ha.1 b hab, ha.2.trans_le hab⟩
    · intro a ha b hab
      rw [mem_filter] at ha ⊢
      exact ⟨mem_univ _, ha.2.trans hab⟩
    · refine ⟨fun y hy => ?_, fun h => ?_⟩
      · simp only [mem_inter, mem_filter] at hy ⊢
        exact ⟨hy.1, hy.2.1⟩
      · have := h hk
        simp only [mem_inter, mem_filter] at this
        exact lt_irrefl _ this.2.2
    · refine ⟨fun y hy => ?_, fun h => ?_⟩
      · simp only [mem_inter, mem_filter, hup1] at hy ⊢
        exact ⟨hupU i k y hy.1 hk1, hTU j k hk2 y hy.2.2⟩
      · have := h hz
        simp only [mem_inter, hup1] at this
        exact hkz this.1
    · ext y
      simp only [mem_union, mem_inter, mem_filter, mem_univ, true_and, hup1]
      constructor
      · rintro (⟨h1, h2, -⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2⟩
        · exact ⟨hupU i k y h1 hk1, hTU j k hk2 y h2⟩
      · rintro ⟨h1, h2⟩
        have h3 := hmin y (mem_inter.mpr ⟨h1, h2⟩)
        rcases h3.lt_or_eq with h4 | h4
        · left; exact ⟨h1, h2, h4⟩
        · have h5 : k = y := hinj h4
          subst h5
          right; exact ⟨le_refl _, le_refl _⟩
    · rw [hVW]
      refine hA _ _ ?_
      intro a ha b hab
      rw [mem_filter] at ha ⊢
      exact ⟨mem_univ _, ha.2.trans_le hab⟩

end OMA.P_mo_326141

theorem OMA.solution : type_of% @OMA.S_mo_326141.main := by
  intro α _ _ _
  exact OMA.P_mo_326141.key (toLinearExtension (α := α)) (fun _ _ h => h) (fun a b h => toLinearExtension.monotone h)

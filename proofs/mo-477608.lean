import OMAStatements.S_mo_477608
import Mathlib

-- Problem: MathOverflow 477608 (linear extensions after removing two minimal elements).
-- Proof: the two-element antichain. Both points are minimal with no common cover; the poset has
-- 2 linear extensions and each of the three smaller posets has 1, and 3/2 < 2.

namespace OMA.P_mo_477608
open OMA.S_mo_477608

theorem aux_nolt {α : Type} [PartialOrder α] (hd : ∀ a b : α, a ≤ b → a = b) (a b : α) :
    ¬ a < b := fun h => h.ne (hd a b h.le)

theorem aux_empty (α : Type) [PartialOrder α] [IsEmpty α] : numLinExt α = 1 := by
  unfold numLinExt
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun f g => Subtype.ext (funext fun a => isEmptyElim a)⟩,
    ⟨⟨fun a => isEmptyElim a, fun a => isEmptyElim a, fun a => isEmptyElim a,
      fun a => isEmptyElim a⟩⟩⟩

theorem aux_one (α : Type) [PartialOrder α] (hd : ∀ a b : α, a ≤ b → a = b)
    (hc : Nat.card α = 1) : numLinExt α = 1 := by
  unfold numLinExt
  have hs : Subsingleton α := (Nat.card_eq_one_iff_unique.mp hc).1
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun f g => Subtype.ext (funext fun a => ?_)⟩, ⟨⟨fun _ => 0, ?_, ?_, ?_⟩⟩⟩
  · have h1 := lt_of_lt_of_eq (f.2.2.2 a) hc
    have h2 := lt_of_lt_of_eq (g.2.2.2 a) hc
    omega
  · intro a b h; exact absurd h (aux_nolt hd a b)
  · intro a b _; exact Subsingleton.elim a b
  · intro a; rw [hc]; exact Nat.zero_lt_one

inductive T : Type
  | f : T
  | t : T
  deriving DecidableEq

def antichain : PartialOrder T where
  le := fun a b => a = b
  lt := fun _ _ => False
  le_refl := fun _ => rfl
  le_trans := fun _ _ _ h1 h2 => h1.trans h2
  le_antisymm := fun _ _ h _ => h
  lt_iff_le_not_ge := fun a b => ⟨fun h => h.elim, fun h => h.2 h.1.symm⟩

theorem T_card : Nat.card T = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨T.f, T.t, by simp, ?_⟩
  ext x; cases x <;> simp

theorem aux_two : @numLinExt T antichain = 2 := by
  letI := antichain
  have hd : ∀ a b : T, a ≤ b → a = b := fun a b h => h
  unfold numLinExt
  have hc : Nat.card T = 2 := T_card
  rw [Nat.card_eq_two_iff]
  refine ⟨⟨fun b => T.rec 0 1 b, ?_, ?_, ?_⟩, ⟨fun b => T.rec 1 0 b, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a b h; exact absurd h (aux_nolt hd a b)
  · intro a b; cases a <;> cases b <;> simp
  · intro a; rw [hc]; cases a <;> simp
  · intro a b h; exact absurd h (aux_nolt hd a b)
  · intro a b; cases a <;> cases b <;> simp
  · intro a; rw [hc]; cases a <;> simp
  · intro h
    have := congrFun (congrArg Subtype.val h) T.t
    simp at this
  · ext f
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    have h1 := lt_of_lt_of_eq (f.2.2.2 T.t) hc
    have h2 := lt_of_lt_of_eq (f.2.2.2 T.f) hc
    have h3 : f.1 T.t ≠ f.1 T.f := fun h => by
      have := f.2.2.1 h; simp at this
    by_cases h : f.1 T.t = 1
    · left
      apply Subtype.ext; funext b
      cases b
      · simp; omega
      · simp; omega
    · right
      apply Subtype.ext; funext b
      cases b
      · simp; omega
      · simp; omega

end OMA.P_mo_477608

open OMA.S_mo_477608 OMA.P_mo_477608 in
theorem OMA.solution : type_of% @OMA.S_mo_477608.main := by
  letI := antichain
  have hd : ∀ a b : T, a ≤ b → a = b := fun a b h => h
  refine ⟨T, antichain, Nat.finite_of_card_ne_zero (by rw [T_card]; norm_num), T.f, T.t, by simp, ?_, ?_, ?_, ?_⟩
  · intro b h; exact le_of_eq (hd _ _ h).symm
  · intro b h; exact le_of_eq (hd _ _ h).symm
  · rintro ⟨z, hz, -⟩
    exact aux_nolt hd _ _ hz.lt
  · have e1 : numLinExt {a : T // a ≠ T.f} = 1 := by
      apply aux_one
      · intro a b h; exact Subtype.ext (hd _ _ h)
      · rw [Nat.card_eq_one_iff_unique]
        exact ⟨⟨fun a b => Subtype.ext (by
          have ha := a.2; have hb := b.2
          cases ha' : a.1 <;> cases hb' : b.1 <;> simp_all)⟩, ⟨⟨T.t, by simp⟩⟩⟩
    have e2 : numLinExt {a : T // a ≠ T.t} = 1 := by
      apply aux_one
      · intro a b h; exact Subtype.ext (hd _ _ h)
      · rw [Nat.card_eq_one_iff_unique]
        exact ⟨⟨fun a b => Subtype.ext (by
          have ha := a.2; have hb := b.2
          cases ha' : a.1 <;> cases hb' : b.1 <;> simp_all)⟩, ⟨⟨T.f, by simp⟩⟩⟩
    have e3 : numLinExt {a : T // a ≠ T.f ∧ a ≠ T.t} = 1 := by
      haveI : IsEmpty {a : T // a ≠ T.f ∧ a ≠ T.t} :=
        ⟨fun a => by have := a.2; cases h : a.1 <;> simp_all⟩
      exact aux_empty _
    have e4 : numLinExt T = 2 := aux_two
    rw [e1, e2, e3, e4]
    norm_num

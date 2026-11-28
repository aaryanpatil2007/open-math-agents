import OMAStatements.S_opg_universal_highly_arc_transitive_digraphs

-- Problem: universal highly arc transitive digraphs, as formalized (digons are allowed).
-- Proof: the complete digraph on 3 vertices. An s-arc is determined by its first two vertices,
-- every permutation is an automorphism, and any two edges lie on an alternating walk of length 4.

namespace OMA.P_opg_hat
open OMA.S_opg_universal_highly_arc_transitive_digraphs


def K3 : Digraph (Fin 3) := ⟨fun a b => a ≠ b⟩

theorem third : ∀ p q r r' : Fin 3, p ≠ q → r ≠ p → r ≠ q → r' ≠ p → r' ≠ q → r = r' := by
  decide

theorem exPerm : ∀ a b c d : Fin 3, a ≠ b → c ≠ d →
    ∃ σ : Equiv.Perm (Fin 3), σ a = c ∧ σ b = d := by decide

def w (a b c d : Fin 3) : Fin 5 → Fin 3 :=
  ![a, b, if d = b then c else if c = b then -(b + d) else c,
    if d = b then b else d,
    if d = b then c else if c = b then b else c]

theorem univ_aux : ∀ a b c d : Fin 3, a ≠ b → c ≠ d →
    (∀ i : Fin 4, (altEdge (w a b c d) true i).1 ≠ (altEdge (w a b c d) true i).2) ∧
    (∃ i : Fin 4, altEdge (w a b c d) true i = (a, b)) ∧
    ∃ j : Fin 4, altEdge (w a b c d) true j = (c, d) := by decide

theorem hat : IsHighlyArcTransitive K3 := by
  intro s x y hx hy
  have aut : ∀ σ : Equiv.Perm (Fin 3), ∀ a b, K3.Adj (σ a) (σ b) ↔ K3.Adj a b :=
    fun σ a b => σ.injective.ne_iff
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine ⟨Equiv.swap (x 0) (y 0), aut _, fun i => ?_⟩
    have : i = 0 := Fin.ext (by omega)
    subst this
    simp
  · have hx01 : x ⟨0, by omega⟩ ≠ x ⟨1, by omega⟩ := hx.1 ⟨0, hs⟩
    have hy01 : y ⟨0, by omega⟩ ≠ y ⟨1, by omega⟩ := hy.1 ⟨0, hs⟩
    obtain ⟨σ, h0, h1⟩ := exPerm _ _ _ _ hx01 hy01
    refine ⟨σ, aut σ, ?_⟩
    have key : ∀ i : ℕ, ∀ h : i + 1 < s + 1,
        σ (x ⟨i, by omega⟩) = y ⟨i, by omega⟩ ∧ σ (x ⟨i + 1, h⟩) = y ⟨i + 1, h⟩ := by
      intro i
      induction i with
      | zero => intro h; exact ⟨h0, h1⟩
      | succ i ih =>
        intro h
        obtain ⟨e1, e2⟩ := ih (by omega)
        refine ⟨e2, ?_⟩
        have a1 : x ⟨i + 1, by omega⟩ ≠ x ⟨i + 2, h⟩ := hx.1 ⟨i + 1, by omega⟩
        have a2 : x ⟨i, by omega⟩ ≠ x ⟨i + 2, h⟩ := hx.2 i h
        have b0 : y ⟨i, by omega⟩ ≠ y ⟨i + 1, by omega⟩ := hy.1 ⟨i, by omega⟩
        have b1 : y ⟨i + 1, by omega⟩ ≠ y ⟨i + 2, h⟩ := hy.1 ⟨i + 1, by omega⟩
        have b2 : y ⟨i, by omega⟩ ≠ y ⟨i + 2, h⟩ := hy.2 i h
        refine third _ _ _ _ b0 ?_ ?_ b2.symm b1.symm
        · rw [← e1]; exact fun hh => a2 (σ.injective hh).symm
        · rw [← e2]; exact fun hh => a1 (σ.injective hh).symm
    rintro ⟨i, hi⟩
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact h0
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact (key j hi).2

theorem univ : IsUniversal K3 := by
  intro a b c d hab hcd
  obtain ⟨h1, h2, h3⟩ := univ_aux a b c d hab hcd
  exact ⟨4, w a b c d, true, h1, h2, h3⟩

end OMA.P_opg_hat

open OMA.S_opg_universal_highly_arc_transitive_digraphs in
theorem OMA.solution : type_of% @OMA.S_opg_universal_highly_arc_transitive_digraphs.main :=
  ⟨Fin 3, OMA.P_opg_hat.K3, fun v h => h rfl, ⟨0, 1, (by decide : (0 : Fin 3) ≠ 1)⟩,
    fun v => ⟨Set.toFinite _, Set.toFinite _⟩, OMA.P_opg_hat.hat, OMA.P_opg_hat.univ⟩

import OMAStatements.S_arxiv_2210_11650
import Mathlib

-- Problem: Theorem 1.2 of arXiv 2210.11650, as formalized (a finitely generated stably finite
-- algebra that is not linear sofic).
-- Proof: the formal statement allows the zero algebra. It is finitely generated and stably
-- finite, and it has no ring homomorphism to the ultraproduct, where 1 - 0 has full rank so 1 /= 0.

open OMA.S_arxiv_2210_11650 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2210_11650.main := by
  intro F _
  refine ⟨PUnit, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · exact Algebra.FiniteType.of_surjective (Algebra.ofId F PUnit)
      (fun x => ⟨0, Subsingleton.elim _ _⟩)
  · intro n x y _
    exact Subsingleton.elim _ _
  · rintro ⟨U, n, -, -, hpos, Φ, -⟩
    have h2 : (1 : (rankRingCon F U n).Quotient) = 0 :=
      calc (1 : (rankRingCon F U n).Quotient) = Φ 1 := (map_one Φ).symm
        _ = Φ 0 := congrArg Φ (Subsingleton.elim _ _)
        _ = 0 := map_zero Φ
    have hrel : rankRel F U n 1 0 := (RingCon.eq (rankRingCon F U n)).mp h2
    have h3 := hrel (1/2) (by norm_num)
    have hempty : { k : ℕ | ((((1 : ∀ k, Matrix (Fin (n k)) (Fin (n k)) F) - 0) k).rank : ℝ)
        ≤ 1/2 * (n k : ℝ) } = ∅ := by
      ext k
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have e1 : ((1 : ∀ k, Matrix (Fin (n k)) (Fin (n k)) F) - 0) k
          = (1 : Matrix (Fin (n k)) (Fin (n k)) F) := by simp
      rw [e1, Matrix.rank_one, Fintype.card_fin]
      have h4 : (0:ℝ) < n k := by exact_mod_cast hpos k
      linarith
    rw [hempty] at h3
    exact Filter.empty_notMem _ h3

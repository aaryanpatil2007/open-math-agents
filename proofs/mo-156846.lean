import OMAStatements.S_mo_156846
import Mathlib

-- Problem: MathOverflow 156846 (existence of a solution of the linear system, as formalized).
-- Refutation: n = 1. The single row reads w_0 - w_0 = 1/2 - 1, that is 0 = -1/2, so no
-- solution exists.

open OMA.S_mo_156846 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156846.main) := by
  intro h
  obtain ⟨w, hw, -⟩ := h 1 one_pos
  have := hw 0 one_pos
  simp [forcing, constant] at this
  norm_num at this

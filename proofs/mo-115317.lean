import OMAStatements.S_mo_115317
import Mathlib

-- Problem: MathOverflow 115317 (are all eigenvalues of the block matrix real under the bounds).
-- Refutation: n = 4, all a_i = 1, all c_i = 9/10, all C_ij = -200/243, so each off-diagonal entry
-- is -1/3 up to sign. The vector with entries 1 and i in each block is an eigenvector with
-- eigenvalue i, which is not real.

open OMA.S_mo_115317 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_115317.main) := by
  intro h
  have key := h 4 (fun _ => 1) (fun _ => 9/10) (fun _ _ => -200/243)
    (by intro i; norm_num)
    (by intro i j; refine ⟨rfl, ?_⟩; rw [abs_lt]; constructor <;> norm_num)
    Complex.I ⟨fun p => if p.2 = 0 then 1 else Complex.I, ?_, ?_⟩
  · simp at key
  · intro hv
    have := congrFun hv (0, 0)
    simp at this
  · funext p
    rcases p with ⟨i, j⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, giuliaMatrix,
      Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num <;>
      (apply Complex.ext <;> simp <;> norm_num)

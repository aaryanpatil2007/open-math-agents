import OMAStatements.S_mo_368623
import Mathlib

-- Problem: MathOverflow 368623 (norms of powers of a nonnegative 4 x 4 matrix, operator sup norm).
-- Proof: with t = (C + 1)^3, let A swap the first two coordinates with weights t and 1 / t and
-- vanish elsewhere. Then A^2 = diag(1, 1, 0, 0) has norm 1 and A^3 = A has norm t, and
-- t^(1/3) = C + 1 exceeds C.

open scoped Matrix.Norms.Operator in
open OMA.S_mo_368623 in
theorem OMA.solution : type_of% @OMA.S_mo_368623.main := by
  intro C hC
  have hC1 : (1 : ℝ) ≤ C + 1 := by linarith
  have ht1 : (1 : ℝ) ≤ (C + 1) ^ 3 := one_le_pow₀ hC1
  have ht0 : (0 : ℝ) < (C + 1) ^ 3 := by positivity
  have hinv : ((C + 1) ^ 3)⁻¹ ≤ (C + 1) ^ 3 := (inv_le_one_of_one_le₀ ht1).trans ht1
  have hne : ((C + 1) ^ 3 : ℝ) ≠ 0 := ht0.ne'
  have h2 : (!![0, (C + 1) ^ 3, 0, 0; ((C + 1) ^ 3)⁻¹, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] :
      Matrix (Fin 4) (Fin 4) ℝ) ^ 2 = Matrix.diagonal ![1, 1, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pow_two, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal, hne]
  have h3 : (!![0, (C + 1) ^ 3, 0, 0; ((C + 1) ^ 3)⁻¹, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] :
      Matrix (Fin 4) (Fin 4) ℝ) ^ 3 =
      !![0, (C + 1) ^ 3, 0, 0; ((C + 1) ^ 3)⁻¹, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
    rw [pow_succ, h2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal]
  have hn2 : ‖(Matrix.diagonal ![1, 1, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ)‖ = 1 := by
    rw [Matrix.linfty_opNorm_diagonal]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; fin_cases i <;> simp
    · have := norm_le_pi_norm (![1, 1, 0, 0] : Fin 4 → ℝ) 0
      simpa using this
  have hn3 : ‖(!![0, (C + 1) ^ 3, 0, 0; ((C + 1) ^ 3)⁻¹, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] :
      Matrix (Fin 4) (Fin 4) ℝ)‖ = (C + 1) ^ 3 := by
    rw [Matrix.linfty_opNorm_def]
    have e : (Finset.univ.sup fun i : Fin 4 => ∑ j : Fin 4,
        ‖(!![0, (C + 1) ^ 3, 0, 0; ((C + 1) ^ 3)⁻¹, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] :
          Matrix (Fin 4) (Fin 4) ℝ) i j‖₊) = ‖(C + 1) ^ 3‖₊ := by
      apply le_antisymm
      · apply Finset.sup_le
        intro i _
        fin_cases i
        · simp [Fin.sum_univ_four]
        · simp only [Fin.sum_univ_four]
          rw [← NNReal.coe_le_coe]
          simp [abs_of_pos (by linarith : (0:ℝ) < C + 1)]
          exact hinv
        · simp [Fin.sum_univ_four]
        · simp [Fin.sum_univ_four]
      · refine Finset.le_sup_of_le (Finset.mem_univ 0) ?_
        simp [Fin.sum_univ_four]
    rw [e]
    simp [abs_of_pos (by linarith : (0:ℝ) < C + 1)]
  refine ⟨!![0, (C + 1) ^ 3, 0, 0; ((C + 1) ^ 3)⁻¹, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0], ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp <;> positivity
  · rw [h2, hn2]
  · rw [h2, hn2, h3, hn3, Real.one_rpow, mul_one]
    have : ((C + 1) ^ 3 : ℝ) ^ (1 / 3 : ℝ) = C + 1 := by
      have h := Real.pow_rpow_inv_natCast (x := C + 1) (by linarith) (n := 3) (by norm_num)
      have e3 : (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ := by norm_num
      rw [e3]; exact h
    rw [this]; linarith

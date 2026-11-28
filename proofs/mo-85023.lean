import OMAStatements.S_mo_85023
import Mathlib

-- Problem: MathOverflow 85023 (a proposed bound on the Kummer function at negative integers a).
-- Proof: n = 1, b = 3/2, x = 0. The Kummer sum equals 1, while Gamma(3/2) = sqrt(pi) / 2 is
-- less than 1, so the claimed inequality fails there.

open OMA.S_mo_85023 in
theorem OMA.solution : type_of% @OMA.S_mo_85023.main := by
  intro h
  have h1 := h 1 (3/2) 0 one_pos (by norm_num)
  have hk : kummerNeg 1 (3/2) 0 = 1 := by
    simp [kummerNeg, Finset.sum_range_succ]
  rw [hk] at h1
  have hG : Real.Gamma (3/2) = Real.sqrt Real.pi / 2 := by
    have : (3/2:ℝ) = 1/2 + 1 := by norm_num
    rw [this, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  rw [hG] at h1
  have hpi : Real.sqrt Real.pi < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [Real.pi_lt_d2]
  simp at h1
  linarith

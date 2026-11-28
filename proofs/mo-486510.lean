import OMAStatements.S_mo_486510
import Mathlib

-- Problem: MathOverflow 486510.
-- Refutation: s = 5, uc = 1, nL = 1, nR = 2. Every term of the weighted sum vanishes (the
-- partition counts are zero above capacity), so the sum is 0 while sign (1 - 2) = -1.

namespace OMA.P_mo_486510
open OMA.S_mo_486510

theorem eta_big (n m : ℕ) (s : ℤ) (h : (((n + 1) * (m + 1) : ℕ) : ℤ) < s) :
    eta (n + 1) (m + 1) s = 0 := by
  rw [eta]; exact if_pos (Or.inr h)

end OMA.P_mo_486510

open OMA.S_mo_486510 OMA.P_mo_486510 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486510.main) := by
  intro h
  have h1 := h 5 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e2 : eta 1 1 2 = 0 := eta_big 0 0 2 (by norm_num)
  have e3 : eta 1 1 3 = 0 := eta_big 0 0 3 (by norm_num)
  have e4 : eta 1 1 4 = 0 := eta_big 0 0 4 (by norm_num)
  have f3 : eta 2 1 3 = 0 := eta_big 1 0 3 (by norm_num)
  have f4 : eta 2 1 4 = 0 := eta_big 1 0 4 (by norm_num)
  have hw : weightedSum 5 1 1 2 = 0 := by
    simp [weightedSum, Finset.sum_range_succ, e2, e3, e4, f3, f4]
  rw [hw] at h1
  norm_num at h1

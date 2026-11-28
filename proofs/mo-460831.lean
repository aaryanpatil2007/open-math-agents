import OMAStatements.S_mo_460831
import Mathlib

-- Problem: MathOverflow 460831 (projection of a set of finite (n-2)-dimensional Hausdorff measure).
-- Proof: the coordinate projection is 1-Lipschitz, so the image has finite (n-2)-dimensional
-- Hausdorff measure; hence its (n-1)-dimensional Hausdorff measure is zero.

open MeasureTheory in
open OMA.S_mo_460831 in
theorem OMA.solution : type_of% @OMA.S_mo_460831.main := by
  intro n hn S hS
  have hlip : LipschitzWith 1 (proj n) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    apply Real.sqrt_le_sqrt
    rw [Fin.sum_univ_castSucc (f := fun i => dist (x i) (y i) ^ 2)]
    have : ∀ i : Fin n, dist (proj n x i) (proj n y i) = dist (x i.castSucc) (y i.castSucc) := by
      intro i; rfl
    simp only [this]
    have h0 : 0 ≤ dist (x (Fin.last n)) (y (Fin.last n)) ^ 2 := by positivity
    linarith
  have hd : (0 : ℝ) ≤ (n : ℝ) - 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h1 := hlip.hausdorffMeasure_image_le hd S
  have h2 : μH[(n : ℝ) - 2] (proj n '' S) < ⊤ := by
    refine lt_of_le_of_lt h1 ?_
    simpa using hS
  rcases Measure.hausdorffMeasure_zero_or_top (show (n : ℝ) - 2 < (n : ℝ) - 1 by linarith) (proj n '' S) with h | h
  · exact h
  · exact absurd h h2.ne

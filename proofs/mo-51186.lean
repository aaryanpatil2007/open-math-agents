import OMAStatements.S_mo_51186
import Mathlib

-- Problem: MathOverflow 51186 (q-analogue of a positivity criterion via Gaussian polynomials).
-- Proof: a_0 = q, a_1 = 1 - q + q^2, a_n = 0 for n >= 2. Every bivariate coefficient is q or
-- q + (1 - q + q^2) [i]_q [j]_q, which has nonnegative coefficients since (1 - q + q^2) [m]_q does
-- for m >= 2 and the case i = j = 1 gives 1 + q^2; but a_1 has the coefficient -1.

namespace OMA.P_mo_51186
open OMA.S_mo_51186
open Polynomial

theorem gauss_zero (n : ℕ) : gauss n 0 = 1 := by
  cases n <;> simp [gauss]

theorem gauss_one_succ (n : ℕ) : gauss (n + 1) 1 = 1 + X * gauss n 1 := by
  show gauss (n + 1) (0 + 1) = _
  rw [gauss, gauss_zero]
  simp

theorem nonneg_mul {p q : ℝ[X]} (hp : CoeffNonneg p) (hq : CoeffNonneg q) :
    CoeffNonneg (p * q) := by
  intro k
  rw [coeff_mul]
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (hp _) (hq _))

theorem nonneg_add {p q : ℝ[X]} (hp : CoeffNonneg p) (hq : CoeffNonneg q) :
    CoeffNonneg (p + q) := by
  intro k
  rw [coeff_add]
  exact add_nonneg (hp _) (hq _)

theorem nonneg_X : CoeffNonneg (X : ℝ[X]) := by
  intro k
  rw [coeff_X]
  split_ifs <;> norm_num

theorem nonneg_one : CoeffNonneg (1 : ℝ[X]) := by
  intro k
  rw [coeff_one]
  split_ifs <;> norm_num

theorem g_nonneg (m : ℕ) : CoeffNonneg (gauss m 1) := by
  induction m with
  | zero => intro k; simp [gauss]
  | succ m ih =>
    rw [gauss_one_succ]
    exact nonneg_add nonneg_one (nonneg_mul nonneg_X ih)

theorem h_step (m : ℕ) : (1 - X + X ^ 2) * gauss (m + 1) 1 =
    (1 - X + X ^ 2) + X * ((1 - X + X ^ 2) * gauss m 1) := by
  rw [gauss_one_succ]; ring

theorem h_pos (m : ℕ) (hm : 2 ≤ m) :
    ((1 - X + X ^ 2) * gauss m 1 : ℝ[X]).coeff 0 = 1 ∧
      CoeffNonneg ((1 - X + X ^ 2) * gauss m 1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have e : ((1 - X + X ^ 2) * gauss 2 1 : ℝ[X]) = 1 + X ^ 3 := by
      rw [gauss_one_succ, gauss_one_succ]
      simp [gauss]
      ring
    rw [e]
    refine ⟨by simp, fun k => ?_⟩
    rw [coeff_add, coeff_one, coeff_X_pow]
    split_ifs <;> norm_num
  | succ m hm ih =>
    obtain ⟨h0, hnn⟩ := ih
    rw [h_step]
    refine ⟨by simp, fun k => ?_⟩
    rcases k with _ | _ | _ | k
    · simp
    · simp [coeff_X, coeff_one, h0]
    · have := hnn 1
      simp [coeff_X, coeff_one]
      linarith
    · have := hnn (k + 2)
      simp [coeff_X, coeff_one, coeff_X_pow]
      exact this

end OMA.P_mo_51186

open Polynomial in
open OMA.S_mo_51186 OMA.P_mo_51186 in
theorem OMA.solution : type_of% @OMA.S_mo_51186.main := by
  intro H
  let a : ℕ → ℝ[X] := fun n => if n = 0 then X else if n = 1 then 1 - X + X ^ 2 else 0
  have hT : ∀ i j, CoeffNonneg (T a i j) := by
    intro i j
    by_cases hmin : min i j = 0
    · unfold T
      rw [hmin]
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, gauss_zero, mul_one]
      exact nonneg_X
    · have hi : 1 ≤ i := by
        rcases Nat.eq_zero_or_pos i with h | h
        · exfalso; apply hmin; rw [h]; simp
        · exact h
      have hj : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with h | h
        · exfalso; apply hmin; rw [h]; simp
        · exact h
      have hsub : Finset.range 2 ⊆ Finset.range (min i j + 1) := by
        intro x hx
        simp only [Finset.mem_range] at hx ⊢
        have : 1 ≤ min i j := le_min hi hj
        omega
      have e : T a i j = X + (1 - X + X ^ 2) * gauss i 1 * gauss j 1 := by
        unfold T
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_range_succ, Finset.sum_range_one]
          simp [a, gauss_zero]
        · intro x hx hx2
          simp only [Finset.mem_range, not_lt] at hx2
          have h0 : x ≠ 0 := by omega
          have h1 : x ≠ 1 := by omega
          simp [a, h0, h1]
      rw [e]
      by_cases hi2 : 2 ≤ i
      · exact nonneg_add nonneg_X (nonneg_mul (h_pos i hi2).2 (g_nonneg j))
      · by_cases hj2 : 2 ≤ j
        · have e2 : (1 - X + X ^ 2) * gauss i 1 * gauss j 1 =
              ((1 - X + X ^ 2) * gauss j 1) * gauss i 1 := by ring
          rw [e2]
          exact nonneg_add nonneg_X (nonneg_mul (h_pos j hj2).2 (g_nonneg i))
        · have hi1 : i = 1 := by omega
          have hj1 : j = 1 := by omega
          subst hi1; subst hj1
          have e3 : (X + (1 - X + X ^ 2) * gauss 1 1 * gauss 1 1 : ℝ[X]) = 1 + X ^ 2 := by
            rw [gauss_one_succ]
            simp [gauss]
            ring
          rw [e3]
          intro k
          rw [coeff_add, coeff_one, coeff_X_pow]
          split_ifs <;> norm_num
  have h1 := (H a).mpr hT 1 1
  simp [a, coeff_X, coeff_one] at h1
  linarith

import OMAStatements.S_wp_exponent_pair_conjecture

-- Problem: exponent pair conjecture, as formalized (s ranges over all positive reals, with
-- delta and R chosen before s).
-- Refutation at epsilon = 1/2, sigma = 4: take f(x) = -x^(-m) with m large (s = m + 1, T = 1),
-- which is admissible, and the one-term sum a = b = N; the bound would force 1 <= C / N.

namespace OMA.P_wp_exponent_pair_conjecture
open OMA.S_wp_exponent_pair_conjecture
open scoped BigOperators
open Finset Set

lemma prodA (m : ℝ) (k : ℕ) :
    ∏ i ∈ Finset.range k, (-m - (i:ℝ)) = (-1) ^ k * ∏ i ∈ Finset.range k, (m + i) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.prod_range_succ, Finset.prod_range_succ, ih]; ring

lemma relAB (m : ℝ) (r : ℕ) :
    rising (m + 1) r * m = (∏ i ∈ Finset.range (r + 1), (m + i)) * (m + r + 1) := by
  unfold rising
  induction r with
  | zero => simp; ring
  | succ r ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ _ (r + 1)]
    have : (∏ i ∈ Finset.range (r + 1), (m + 1 + (i:ℝ))) * (m + 1 + ((r + 1 : ℕ) : ℝ)) * m
        = ((∏ i ∈ Finset.range (r + 1), (m + 1 + (i:ℝ))) * m) * (m + 1 + ((r + 1 : ℕ) : ℝ)) := by
      ring
    rw [this, ih]; push_cast; ring

end OMA.P_wp_exponent_pair_conjecture

open OMA.S_wp_exponent_pair_conjecture OMA.P_wp_exponent_pair_conjecture Finset Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_exponent_pair_conjecture.main) := by
  intro h
  obtain ⟨-, -, -, -, hσ⟩ := h (1/2) (by norm_num) le_rfl
  obtain ⟨δ, hδ, R, C, hC, hb⟩ := hσ 4 (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt ((R:ℝ) / δ)
  obtain ⟨N, hN⟩ := exists_nat_gt (max C 1)
  have hN1 : (1:ℝ) ≤ N := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hN)
  have hCN : C < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hRm : (R:ℝ) < δ * m := by
    rw [div_lt_iff₀ hδ] at hm; linarith
  have hm0 : (0:ℝ) < m := by
    have : (0:ℝ) ≤ R := Nat.cast_nonneg R
    have h1 : (0:ℝ) < δ * m := lt_of_le_of_lt this hRm
    by_contra hneg
    rw [not_lt] at hneg
    nlinarith
  set f : ℝ → ℝ := -(fun x : ℝ => x ^ (-(m:ℤ))) with hf
  have hadm : Admissible R ((m:ℝ) + 1) 1 δ N f := by
    refine ⟨?_, ?_⟩
    · have hfe : f = fun x : ℝ => -((x ^ m)⁻¹) := by
        funext x; simp [hf, zpow_neg, zpow_natCast]
      rw [hfe]
      apply ContDiffOn.neg
      apply ContDiffOn.inv
      · exact (contDiff_id.pow m).contDiffOn
      · intro x hx
        have : (0:ℝ) < x := lt_of_lt_of_le (by linarith) hx.1
        exact pow_ne_zero _ this.ne'
    · intro x hx r hr
      have hx0 : (0:ℝ) < x := lt_of_lt_of_le (by linarith) hx.1
      set y : ℝ := x ^ (-(m:ℤ) - ((r + 1 : ℕ) : ℤ)) with hy
      have hy0 : 0 < y := zpow_pos hx0 _
      have hpow : x ^ (-((m:ℝ) + 1) - (r:ℝ)) = y := by
        rw [hy, ← Real.rpow_intCast]; congr 1; push_cast; ring
      set A : ℝ := ∏ i ∈ Finset.range (r + 1), ((m:ℝ) + i) with hA
      set B : ℝ := rising ((m:ℝ) + 1) r with hB
      have hA0 : 0 < A := Finset.prod_pos (fun i _ => by positivity)
      have hB0 : 0 < B := Finset.prod_pos (fun i _ => by positivity)
      have hrel : B * m = A * (m + r + 1) := relAB m r
      have hder : iteratedDeriv (r + 1) f x = (-1) ^ r * A * y := by
        have hprod : ∏ i ∈ Finset.range (r + 1), (((-(m:ℤ) : ℤ) : ℝ) - (i:ℝ)) = (-1) ^ (r + 1) * A := by
          have := prodA (m:ℝ) (r + 1)
          push_cast
          exact this
        rw [hf, iteratedDeriv_neg, iteratedDeriv_eq_iterate, iter_deriv_zpow, hprod, ← hy]
        ring
      rw [hder, hpow, Real.norm_eq_abs]
      have hr1 : (r:ℝ) + 1 ≤ R := by exact_mod_cast hr
      have hBA : (B - A) * (m + r + 1) = B * (r + 1) := by linear_combination hrel
      have hle : B - A ≤ δ * B := by
        have hpos : (0:ℝ) < m + r + 1 := by positivity
        have : (B - A) * (m + r + 1) ≤ δ * B * (m + r + 1) := by
          rw [hBA]
          have : (r:ℝ) + 1 ≤ δ * (m + r + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) r]
          nlinarith
        exact le_of_mul_le_mul_right this hpos
      have hAB : A ≤ B := by
        have hpos : (0:ℝ) < m + r + 1 := by positivity
        have : (0:ℝ) ≤ (B - A) * (m + r + 1) := by rw [hBA]; positivity
        have : 0 ≤ B - A := nonneg_of_mul_nonneg_left this hpos
        linarith
      have heq : (-1 : ℝ) ^ r * A * y - (-1) ^ r * B * 1 * y = (-1) ^ r * ((A - B) * y) := by ring
      rw [heq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul,
        abs_of_nonpos (by linarith), abs_of_pos hy0]
      nlinarith
  have key := hb (N:ℝ) 1 ((m:ℝ) + 1) (N:ℤ) (N:ℤ) f hN1 le_rfl (by positivity) (by simp)
    (by push_cast; linarith) le_rfl hadm
  simp only [Finset.Icc_self, Finset.sum_singleton] at key
  have he : ‖e (f ((N:ℤ):ℝ))‖ = 1 := by
    unfold e
    rw [Complex.norm_exp]
    simp
  have hrhs : (1 / (N:ℝ) ^ (4:ℝ)) ^ ((1:ℝ) / 2) * (N:ℝ) ^ ((1:ℝ) / 2 + 1 / 2) = 1 / N := by
    have h4 : (N:ℝ) ^ (4:ℝ) = ((N:ℝ) ^ 2) ^ 2 := by
      rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]; ring
    have h5 : (1 / (N:ℝ) ^ (4:ℝ)) = (1 / (N:ℝ) ^ 2) ^ 2 := by rw [h4]; ring
    rw [h5, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    rw [show ((1:ℝ) / 2 + 1 / 2) = 1 by norm_num, Real.rpow_one]
    have : (N:ℝ) ≠ 0 := by positivity
    field_simp
  rw [he, mul_assoc, hrhs] at key
  have hNpos : (0:ℝ) < N := by linarith
  have : C * (1 / (N:ℝ)) < 1 := by
    rw [mul_one_div, div_lt_one hNpos]; exact hCN
  linarith

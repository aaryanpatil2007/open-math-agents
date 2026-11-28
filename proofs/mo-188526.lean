import OMAStatements.S_mo_188526
import Mathlib

-- Problem: MathOverflow 188526 (bounded size of families of ellipsoids with a common point, none
-- containing the centre of another).
-- Refutation: d = 2, exponent bound 4. For N = M + 1 take R = 3^(-2N), centres
-- (3/5 * 3^(k-4N), 4/5 * 3^(-k-4N)) and axis exponents 2 - k/(2N), 2 + k/(2N). The origin lies in
-- all N ellipsoids, and no centre lies in another one.

namespace OMA.P_mo_188526
open OMA.S_mo_188526

theorem aux_far (x y : ℝ) (hx : 0 < x) (h : 3 * x ≤ y) (q : ℝ) (hq : 9 / 25 ≤ q ^ 2) :
    1 < ((q * x⁻¹ - q * y⁻¹) * y) ^ 2 := by
  have hy : 0 < y := by linarith
  have h1 : 2 ≤ y / x - 1 := by
    have : 3 ≤ y / x := by rw [le_div_iff₀ hx]; linarith
    linarith
  have h2 : (q * x⁻¹ - q * y⁻¹) * y = q * (y / x - 1) := by
    field_simp
  rw [h2, mul_pow]
  nlinarith [sq_nonneg q, sq_nonneg (y / x - 1)]

end OMA.P_mo_188526

open OMA.S_mo_188526 OMA.P_mo_188526 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188526.main) := by
  intro h
  obtain ⟨M, hM⟩ := h 2 le_rfl 4 (by norm_num)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = M + 1 := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have third : (0 : ℝ) < 1 / 3 := by norm_num
  have hRa : ∀ k : ℕ, k < N →
      ((1 / 3 : ℝ) ^ (2 * N)) ^ (2 - (k : ℝ) / (2 * N)) = (1 / 3 : ℝ) ^ (4 * N - k) := by
    intro k hk
    rw [← Real.rpow_natCast, ← Real.rpow_mul third.le, ← Real.rpow_natCast]
    congr 1
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
    ring
  have hRb : ∀ k : ℕ, k < N →
      ((1 / 3 : ℝ) ^ (2 * N)) ^ (2 + (k : ℝ) / (2 * N)) = (1 / 3 : ℝ) ^ (4 * N + k) := by
    intro k hk
    rw [← Real.rpow_natCast, ← Real.rpow_mul third.le, ← Real.rpow_natCast]
    congr 1
    push_cast
    field_simp
    ring
  have key := hM N
    (fun k => !₂[(3 / 5) * (1 / 3 : ℝ) ^ (4 * N - k), (4 / 5) * (1 / 3 : ℝ) ^ (4 * N + k)])
    (fun _ => LinearIsometryEquiv.refl ℝ _)
    (fun _ => (1 / 3 : ℝ) ^ (2 * N))
    (fun k => ![2 - (k : ℝ) / (2 * N), 2 + (k : ℝ) / (2 * N)]) ?_ ?_ ?_ ?_
  · omega
  · intro k
    refine ⟨by positivity, ?_⟩
    exact pow_lt_one₀ third.le (by norm_num) (by omega)
  · intro k i
    have hk : ((k : ℕ) : ℝ) < N := by exact_mod_cast k.2
    have hk0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := by positivity
    have h1 : ((k : ℕ) : ℝ) / (2 * N) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    have h0 : 0 ≤ ((k : ℕ) : ℝ) / (2 * N) := by positivity
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      constructor <;> linarith
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      constructor <;> linarith
  · refine ⟨0, fun k => ?_⟩
    simp only [ellipsoid, Set.mem_ofPred_eq, Fin.sum_univ_two, LinearIsometryEquiv.coe_refl, id_eq]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hRa k k.2, hRb k k.2,
      zero_sub, PiLp.neg_apply]
    have ha : (0 : ℝ) < (1 / 3 : ℝ) ^ (4 * N - k) := by positivity
    have hb : (0 : ℝ) < (1 / 3 : ℝ) ^ (4 * N + k) := by positivity
    simp
    norm_num
  · intro j k hjk
    by_contra hne
    simp only [ellipsoid, Set.mem_ofPred_eq, Fin.sum_univ_two, LinearIsometryEquiv.coe_refl, id_eq]
      at hjk
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hRa k k.2, hRb k k.2,
      PiLp.sub_apply] at hjk
    simp at hjk
    have hjN := j.2
    have hkN := k.2
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h) : (j : ℕ) ≠ k) with hlt | hgt
    · have e : (3 : ℝ) ^ (4 * N + k) = (3 : ℝ) ^ (k - j : ℕ) * (3 : ℝ) ^ (4 * N + j) := by
        rw [← pow_add]; congr 1; omega
      have hle : (3 : ℝ) ≤ (3 : ℝ) ^ (k - j : ℕ) := by
        calc (3 : ℝ) = (3 : ℝ) ^ 1 := by norm_num
          _ ≤ (3 : ℝ) ^ (k - j : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hbj : (0 : ℝ) < (3 : ℝ) ^ (4 * N + j) := by positivity
      have h3 : 3 * (3 : ℝ) ^ (4 * N + j) ≤ (3 : ℝ) ^ (4 * N + k) := by
        rw [e]; nlinarith
      have far := aux_far _ _ hbj h3 (4 / 5) (by norm_num)
      have nn := sq_nonneg ((3 / 5 * ((3 : ℝ) ^ (4 * N - (j : ℕ)))⁻¹ -
        3 / 5 * ((3 : ℝ) ^ (4 * N - (k : ℕ)))⁻¹) * (3 : ℝ) ^ (4 * N - (k : ℕ)))
      linarith
    · have e : (3 : ℝ) ^ (4 * N - k) = (3 : ℝ) ^ (j - k : ℕ) * (3 : ℝ) ^ (4 * N - j) := by
        rw [← pow_add]; congr 1; omega
      have hle : (3 : ℝ) ≤ (3 : ℝ) ^ (j - k : ℕ) := by
        calc (3 : ℝ) = (3 : ℝ) ^ 1 := by norm_num
          _ ≤ (3 : ℝ) ^ (j - k : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
      have haj : (0 : ℝ) < (3 : ℝ) ^ (4 * N - j) := by positivity
      have h3 : 3 * (3 : ℝ) ^ (4 * N - j) ≤ (3 : ℝ) ^ (4 * N - k) := by
        rw [e]; nlinarith
      have far := aux_far _ _ haj h3 (3 / 5) (by norm_num)
      have nn := sq_nonneg ((4 / 5 * ((3 : ℝ) ^ (4 * N + (j : ℕ)))⁻¹ -
        4 / 5 * ((3 : ℝ) ^ (4 * N + (k : ℕ)))⁻¹) * (3 : ℝ) ^ (4 * N + (k : ℕ)))
      linarith

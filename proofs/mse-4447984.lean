import OMAStatements.S_mse_4447984
import Mathlib

-- Problem: Math.SE 4447984 (fractional parts of (k + 1/2)^n are dense in the unit interval).
-- Proof: for k = 2^j (s + 2^j) and n = 2 (j + 1), the binomial expansion gives that (k + 1/2)^n
-- is an integer plus 4^(-(j+1)) + s (j + 1) / 2^j. Taking j large makes the step (j + 1) / 2^j
-- small, and varying s then approximates any point of the interval.

namespace OMA.P_mse_4447984

open OMA.S_mse_4447984

lemma bin (a n : ℕ) : ∃ N : ℕ, (1 + a) ^ n = 1 + n * a + a ^ 2 * N := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨N, h⟩ := ih
    exact ⟨n + N + a * N, by rw [pow_succ, h]; ring⟩

lemma exists_small (ε : ℝ) (hε : 0 < ε) : ∃ j : ℕ, ((j : ℝ) + 1) / 2 ^ (j + 1) < ε := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two (α := ℝ))).eventually
    (gt_mem_nhds hε)
  obtain ⟨m, hm, hm1⟩ := (h.and (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  refine ⟨j, ?_⟩
  simpa using hm

lemma value (j s N : ℕ)
    (hN : (1 + 2 ^ (j + 1) * (s + 2 ^ j)) ^ (2 * (j + 1))
      = 1 + (2 * (j + 1)) * (2 ^ (j + 1) * (s + 2 ^ j)) + (2 ^ (j + 1) * (s + 2 ^ j)) ^ 2 * N) :
    (((2 ^ j * (s + 2 ^ j) : ℕ) : ℝ) + 1 / 2) ^ (2 * (j + 1))
      = (1 / 4 ^ (j + 1) + (s : ℝ) * (((j : ℝ) + 1) / 2 ^ j))
        + (((j + 1) + (s + 2 ^ j) ^ 2 * N : ℕ) : ℝ) := by
  have hN' : ((1 : ℝ) + 2 ^ (j + 1) * (s + 2 ^ j)) ^ (2 * (j + 1))
      = 1 + (2 * (j + 1)) * (2 ^ (j + 1) * (s + 2 ^ j)) + (2 ^ (j + 1) * (s + 2 ^ j)) ^ 2 * N := by
    exact_mod_cast hN
  have hP : (0 : ℝ) < 2 ^ j := by positivity
  have h1 : (((2 ^ j * (s + 2 ^ j) : ℕ) : ℝ) + 1 / 2)
      = ((1 : ℝ) + 2 ^ (j + 1) * (s + 2 ^ j)) / 2 := by
    push_cast; ring
  have h4 : (4 : ℝ) ^ (j + 1) = (2 * 2 ^ j) ^ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_succ', ← pow_mul, mul_comm]
  have h2 : (2 : ℝ) ^ (2 * (j + 1)) = (2 * 2 ^ j) ^ 2 := by
    rw [← pow_succ', ← pow_mul, mul_comm]
  rw [h1, div_pow, hN', h4, h2]
  push_cast
  rw [pow_succ]
  generalize (2 : ℝ) ^ j = P at hP
  field_simp
  ring

end OMA.P_mse_4447984

open OMA.P_mse_4447984 in
theorem OMA.solution : type_of% @OMA.S_mse_4447984.main := by
  intro x hx
  obtain ⟨hx0, hx1⟩ := hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_small (ε / 4) (by positivity)
  have hP : (0 : ℝ) < 2 ^ j := by positivity
  have hP1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hd0 : (0 : ℝ) < ((j : ℝ) + 1) / 2 ^ j := by positivity
  have hdε : ((j : ℝ) + 1) / 2 ^ j < ε / 2 := by
    have : ((j : ℝ) + 1) / 2 ^ j = 2 * (((j : ℝ) + 1) / 2 ^ (j + 1)) := by
      rw [pow_succ]; field_simp
    rw [this]; linarith
  have hc0 : (0 : ℝ) < 1 / 4 ^ (j + 1) := by positivity
  have hc4 : (1 : ℝ) / 4 ^ (j + 1) ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num)
    calc (4 : ℝ) = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hcd : (1 : ℝ) / 4 ^ (j + 1) ≤ ((j : ℝ) + 1) / 2 ^ j := by
    rw [div_le_div_iff₀ (by positivity) hP]
    have h4 : (2 : ℝ) ^ j ≤ 4 ^ (j + 1) := by
      calc (2 : ℝ) ^ j ≤ 4 ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
        _ ≤ 4 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith [mul_nonneg hj0 (le_of_lt (show (0 : ℝ) < 4 ^ (j + 1) by positivity))]
  set d : ℝ := ((j : ℝ) + 1) / 2 ^ j with hd
  set c : ℝ := 1 / 4 ^ (j + 1) with hc
  have hnn : 0 ≤ x * (1 - 2 * c) / d := by
    apply div_nonneg (mul_nonneg hx0 (by linarith)) hd0.le
  set s : ℕ := ⌊x * (1 - 2 * c) / d⌋₊ with hs
  have hs1 : (s : ℝ) * d ≤ x * (1 - 2 * c) := by
    have := Nat.floor_le hnn
    rwa [le_div_iff₀ hd0] at this
  have hs2 : x * (1 - 2 * c) < (s : ℝ) * d + d := by
    have := Nat.lt_floor_add_one (x * (1 - 2 * c) / d)
    rw [div_lt_iff₀ hd0] at this
    linarith
  obtain ⟨N, hN⟩ := bin (2 ^ (j + 1) * (s + 2 ^ j)) (2 * (j + 1))
  have hv := value j s N hN
  have hs0 : (0 : ℝ) ≤ (s : ℝ) * d := mul_nonneg (Nat.cast_nonneg s) hd0.le
  have hxc : x * c ≤ c := by nlinarith
  have hxc0 : 0 ≤ x * c := mul_nonneg hx0 hc0.le
  have hx2 : x * (1 - 2 * c) ≤ 1 - 2 * c := by
    have h12 : 0 ≤ 1 - 2 * c := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hx1) h12]
  have hf : Int.fract (c + (s : ℝ) * d) = c + (s : ℝ) * d :=
    Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  refine ⟨c + (s : ℝ) * d, ⟨2 * (j + 1), 2 ^ j * (s + 2 ^ j), by omega, by positivity, ?_⟩, ?_⟩
  · rw [hv, Int.fract_add_natCast]
    exact hf.symm
  · rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

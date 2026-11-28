import OMAStatements.S_mo_156595
import Mathlib

-- Problem: MathOverflow 156595 (triangle count t choose 3 + s choose 2 for m = t choose 2 + s).
-- Proof: with x = sqrt(2 m), the count differs from x^3 / 6 by at most 12 m, by comparing t with
-- x and bounding the lower-order terms. Dividing by x^3 gives the limit 1 / 6.

namespace OMA.P_mo_156595

open OMA.S_mo_156595
open Filter
open scoped Topology

lemma choose3 (t : ℕ) : (6 : ℝ) * (t.choose 3 : ℝ) = t * (t - 1) * (t - 2) := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, mul_add, ih, Nat.cast_choose_two ℝ k]
    push_cast
    ring

lemma part1 (m t s : ℕ) (hm : 0 < m) (h : TriRep m t s) :
    |(TriCount t s : ℝ) - (Real.sqrt (2 * (m : ℝ))) ^ 3 / 6| ≤ 12 * (m : ℝ) := by
  obtain ⟨h1, h2⟩ := h
  have ht : 2 ≤ t := by
    by_contra hc
    have ht1 : t = 1 := by omega
    subst ht1
    have hs : s = 0 := by omega
    subst hs
    simp at h1
    omega
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hsR : (s : ℝ) + 1 ≤ t := by exact_mod_cast h2
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hmR : (m : ℝ) = (t : ℝ) * (t - 1) / 2 + s := by
    rw [h1, Nat.cast_add, Nat.cast_choose_two ℝ t]
  have hx0 : 0 ≤ Real.sqrt (2 * (m : ℝ)) := Real.sqrt_nonneg _
  have hx2 : Real.sqrt (2 * (m : ℝ)) ^ 2 = 2 * (m : ℝ) :=
    Real.sq_sqrt (by positivity)
  generalize Real.sqrt (2 * (m : ℝ)) = x at hx0 hx2 ⊢
  have hlo : (t : ℝ) - 1 ≤ x := by
    by_contra hc
    have hc' := not_le.mp hc
    nlinarith
  have hhi : x ≤ (t : ℝ) + 1 := by
    by_contra hc
    have hc' := not_le.mp hc
    nlinarith
  have hlo3 : ((t : ℝ) - 1) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by linarith) hlo 3
  have hhi3 : x ^ 3 ≤ ((t : ℝ) + 1) ^ 3 := pow_le_pow_left₀ hx0 hhi 3
  have hc3 := choose3 t
  have hc2 : (s.choose 2 : ℝ) = (s : ℝ) * (s - 1) / 2 := Nat.cast_choose_two ℝ s
  have hc2nn : (0 : ℝ) ≤ (s.choose 2 : ℝ) := Nat.cast_nonneg _
  have hc2le : (s : ℝ) * (s - 1) ≤ ((t : ℝ) - 1) * (t - 2) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (t : ℝ) - 1 - s)
      (by linarith : (0 : ℝ) ≤ (t : ℝ) - 2 + s)]
  unfold TriCount
  push_cast
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg ((t : ℝ) - 2)]
  · nlinarith [sq_nonneg ((t : ℝ) - 2)]

end OMA.P_mo_156595

open OMA.S_mo_156595 OMA.P_mo_156595
open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_156595.main := by
  refine ⟨part1, ?_⟩
  intro T S h
  have hlim : Tendsto (fun m : ℕ => (6 : ℝ) / Real.sqrt (2 * (m : ℝ))) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds
      (Real.tendsto_sqrt_atTop.comp
        (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with m hm
  have p1 := part1 m (T m) (S m) hm (h m)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hx0 : 0 < Real.sqrt (2 * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hx2 : Real.sqrt (2 * (m : ℝ)) ^ 2 = 2 * (m : ℝ) :=
    Real.sq_sqrt (by positivity)
  generalize Real.sqrt (2 * (m : ℝ)) = x at hx0 hx2 p1 ⊢
  generalize (TriCount (T m) (S m) : ℝ) = c at p1 ⊢
  have hx3 : 0 < x ^ 3 := by positivity
  rw [Real.norm_eq_abs, show c / x ^ 3 - 1 / 6 = (c - x ^ 3 / 6) / x ^ 3 by field_simp,
    abs_div, abs_of_pos hx3, div_le_div_iff₀ hx3 hx0]
  have h3 := mul_le_mul_of_nonneg_right p1 hx0.le
  have hm' : (m : ℝ) = x ^ 2 / 2 := by linarith
  rw [hm'] at h3
  nlinarith

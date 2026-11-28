import OMAStatements.S_mo_426416
import Mathlib

-- Problem: MathOverflow 426416 (a nonnegative solution of the normal equations after deleting a column).
-- Proof: if some x_i = 0 take y = x. If the Gram matrix G is singular, move x along a kernel vector
-- until a coordinate vanishes. Otherwise with u_i the columns of the inverse of G, pick i maximizing
-- u_ii / x_i^2 and take y = x - (x_i / u_ii) u_i, nonnegative by Cauchy-Schwarz; only equation i changes.

namespace OMA.P_mo_426416

open OMA.S_mo_426416

lemma sing {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ) (x v : ι → ℝ)
    (hx : ∀ k, 0 < x k) (hv : G.mulVec v = 0) (j : ι) (hj : 0 < v j) :
    ∃ (i : ι) (y : ι → ℝ), y i = 0 ∧ (∀ k, 0 ≤ y k) ∧ G.mulVec y = G.mulVec x := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun k => v k / x k) ⟨j, Finset.mem_univ j⟩
  have hvi : 0 < v i := by
    have h1 := hi j (Finset.mem_univ j)
    have h2 : 0 < v j / x j := div_pos hj (hx j)
    have h3 : 0 < v i / x i := lt_of_lt_of_le h2 h1
    by_contra hneg
    have : v i / x i ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) (hx i).le
    linarith
  refine ⟨i, x - (x i / v i) • v, ?_, ?_, ?_⟩
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  · intro k
    have h1 := hi k (Finset.mem_univ k)
    rw [div_le_div_iff₀ (hx k) (hx i)] at h1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have : x i / v i * v k = (v k * x i) / v i := by ring
    rw [this, sub_nonneg, div_le_iff₀ hvi]
    linarith
  · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hv]
    simp

lemma nonsing {μ ι : Type} [Fintype μ] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix μ ι ℝ) (x : ι → ℝ)
    (hx : ∀ k, 0 < x k) (u : ι → ι → ℝ)
    (hu : ∀ k, A.transpose.mulVec (A.mulVec (u k)) = Pi.single k 1) :
    ∃ (i : ι) (y : ι → ℝ), y i = 0 ∧ (∀ k, 0 ≤ y k) ∧
      ∀ k, k ≠ i → A.transpose.mulVec (A.mulVec y) k = A.transpose.mulVec (A.mulVec x) k := by
  have hdot : ∀ k l, (A.mulVec (u k)) ⬝ᵥ (A.mulVec (u l)) = u k l := by
    intro k l
    have h := congrArg (fun z => u k ⬝ᵥ z) (hu l)
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h
    rw [h]
    simp
  have hsymm : ∀ k l, u k l = u l k := by
    intro k l
    rw [← hdot, ← hdot, dotProduct_comm]
  have hD : ∀ k, 0 < u k k := by
    intro k
    have h0 : 0 ≤ u k k := by
      rw [← hdot]
      exact Finset.sum_nonneg (fun r _ => mul_self_nonneg _)
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← hdot, eq_comm, dotProduct_self_eq_zero] at h
      have h2 := congrFun (hu k) k
      rw [h] at h2
      simp at h2
  have hCS : ∀ k l, (u k l) ^ 2 ≤ u k k * u l l := by
    intro k l
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A.mulVec (u k)) (A.mulVec (u l))
    have e1 := hdot k l
    have e2 := hdot k k
    have e3 := hdot l l
    simp only [dotProduct] at e1 e2 e3
    simp only [sq] at h ⊢
    rw [e1, e2, e3] at h
    exact h
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun k => u k k / (x k) ^ 2)
    Finset.univ_nonempty
  refine ⟨i, x - (x i / u i i) • u i, ?_, ?_, ?_⟩
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have := (hD i).ne'
    field_simp
    ring
  · intro k
    have h1 := hi k (Finset.mem_univ k)
    rw [div_le_div_iff₀ (by have := hx k; positivity) (by have := hx i; positivity)] at h1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have : x i / u i i * u i k = (x i * u i k) / u i i := by ring
    rw [this, sub_nonneg, div_le_iff₀ (hD i)]
    have h2 := hCS i k
    have h3 : (x i * u i k) ^ 2 ≤ (x k * u i i) ^ 2 := by
      have hxi := (hx i).le
      have hDi := (hD i).le
      calc (x i * u i k) ^ 2 = (x i) ^ 2 * (u i k) ^ 2 := by ring
        _ ≤ (x i) ^ 2 * (u i i * u k k) := by
            apply mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = u i i * (u k k * x i ^ 2) := by ring
        _ ≤ u i i * (u i i * x k ^ 2) := by
            apply mul_le_mul_of_nonneg_left h1 hDi
        _ = (x k * u i i) ^ 2 := by ring
    exact (abs_le_of_sq_le_sq' h3 (mul_nonneg (hx k).le (hD i).le)).2
  · intro k hk
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, hu]
    simp [hk]

end OMA.P_mo_426416

open OMA.P_mo_426416 in
theorem OMA.solution : type_of% @OMA.S_mo_426416.main := by
  intro m n A b x hx hAx
  by_cases h0 : ∃ i, x i = 0
  · obtain ⟨i, hi⟩ := h0
    exact ⟨i, x, hi, hx, fun k _ => by rw [hAx]⟩
  have hpos : ∀ k, 0 < x k := by
    intro k
    rcases (hx k).lt_or_eq with h | h
    · exact h
    · exact absurd ⟨k, h.symm⟩ h0
  rw [← hAx]
  by_cases hdet : (A.transpose * A).det = 0
  · obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hex : ∃ j, v j ≠ 0 := by
      by_contra hcon
      apply hv0
      funext j
      by_contra hj
      exact hcon ⟨j, hj⟩
    obtain ⟨j, hj⟩ := hex
    have key : ∃ (i : Fin (n + 1)) (y : Fin (n + 1) → ℝ), y i = 0 ∧ (∀ k, 0 ≤ y k) ∧
        (A.transpose * A).mulVec y = (A.transpose * A).mulVec x := by
      rcases lt_or_gt_of_ne hj with h | h
      · exact sing _ x (-v) hpos (by rw [Matrix.mulVec_neg, hv, neg_zero]) j (by simpa using h)
      · exact sing _ x v hpos hv j h
    obtain ⟨i, y, hy0, hy, hG⟩ := key
    refine ⟨i, y, hy0, hy, fun k _ => ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hG]
  · apply nonsing A x hpos (fun k => (A.transpose * A)⁻¹.mulVec (Pi.single k 1))
    intro k
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]

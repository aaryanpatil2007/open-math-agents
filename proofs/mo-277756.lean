import OMAStatements.S_mo_277756
import Mathlib

-- Problem: MathOverflow 277756 (holomorphic choice of the semisimple part of a matrix).
-- Refutation: n = 2. For nonzero e the matrix [[0, 1], [e, 0]] has distinct eigenvalues, so its
-- semisimple part is itself. By continuity the choice at e = 0 would be [[0, 1], [0, 0]], which is
-- nilpotent and nonzero, hence not semisimple.

namespace OMA.P_mo_277756
open OMA.S_mo_277756
open scoped Matrix.Norms.Elementwise

theorem aux_key (ε : ℂ) (hε : ε ≠ 0) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (h : IsSemisimplePart !![0, 1; ε, 0] S) : S = !![0, 1; ε, 0] := by
  obtain ⟨-, hn, hc⟩ := h
  rw [← map_sub] at hn hc
  set N : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; ε, 0] - S with hN
  have hinj : Function.Injective (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin 2)) :=
    (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin 2)).injective
  have hc' : N * S = S * N := by
    apply hinj
    rw [map_mul, map_mul]; exact hc
  obtain ⟨k, hk⟩ := hn
  have hk' : N ^ k = 0 := by
    apply hinj
    rw [map_pow, hk, map_zero]
  have hS : S = !![0, 1; ε, 0] - N := by rw [hN]; abel
  have hcm : N * !![0, 1; ε, 0] = !![0, 1; ε, 0] * N := by
    have : (!![0, 1; ε, 0] : Matrix (Fin 2) (Fin 2) ℂ) = N + S := by rw [hS]; abel
    rw [this, mul_add, add_mul, hc']
  have e00 := congrFun (congrFun hcm 0) 0
  have e01 := congrFun (congrFun hcm 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01
  -- e00 : N 0 1 * ε = N 1 0 ; e01 : N 0 0 = N 1 1
  have hform : N = !![N 0 0, N 0 1; ε * N 0 1, N 0 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [← e00, ← e01, mul_comm]
  have hdet : N.det = 0 := by
    have h1 : N.det ^ k = 0 := by rw [← Matrix.det_pow, hk', Matrix.det_zero]
    by_contra hne
    exact pow_ne_zero k hne h1
  have hdet' : N 0 0 * N 0 0 - ε * N 0 1 * N 0 1 = 0 := by
    rw [hform, Matrix.det_fin_two] at hdet
    simp at hdet
    linear_combination hdet
  have hNN : N * N = (2 * N 0 0) • N := by
    rw [hform]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination (-1 : ℂ) * hdet' | linear_combination hdet' | linear_combination (0 : ℂ) * hdet'
  have hpow : ∀ m : ℕ, N ^ (m + 1) = (2 * N 0 0) ^ m • N := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, Matrix.smul_mul, hNN, smul_smul, pow_succ]
  have hN0 : N = 0 := by
    cases k with
    | zero =>
      rw [pow_zero] at hk'
      have := congrFun (congrFun hk' 0) 0
      simp at this
    | succ m =>
      rw [hpow m] at hk'
      rcases smul_eq_zero.mp hk' with h | h
      · have ha : N 0 0 = 0 := by
          by_contra hne
          exact pow_ne_zero m (mul_ne_zero two_ne_zero hne) h
        have hb : N 0 1 = 0 := by
          rw [ha] at hdet'
          have h2 : ε * (N 0 1 * N 0 1) = 0 := by linear_combination -hdet'
          rcases mul_eq_zero.mp h2 with h3 | h3
          · exact absurd h3 hε
          · exact mul_self_eq_zero.mp h3
        rw [hform, ha, hb]
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      · exact h
  rw [hS, hN0, sub_zero]

end OMA.P_mo_277756

open scoped Matrix.Norms.Elementwise in
open OMA.S_mo_277756 OMA.P_mo_277756 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277756.main) := by
  intro h
  obtain ⟨σ, hσ, hd⟩ := h 2
  have hc : Continuous σ := hd.continuous
  have hγ : Continuous (fun ε : ℂ => (!![0, 1; ε, 0] : Matrix (Fin 2) (Fin 2) ℂ)) := by
    refine continuous_matrix (fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  have key : ∀ ε : ℂ, ε ≠ 0 → σ !![0, 1; ε, 0] = !![0, 1; ε, 0] :=
    fun ε hε => aux_key ε hε _ (hσ _)
  have h0 : σ !![0, 1; 0, 0] = !![0, 1; 0, 0] := by
    have hdense : Dense ({0}ᶜ : Set ℂ) := dense_compl_singleton 0
    have := Continuous.ext_on hdense (hc.comp hγ) hγ (fun ε hε => key ε hε)
    exact congrFun this 0
  have hs := (hσ !![0, 1; 0, 0]).1
  rw [h0] at hs
  have hn : IsNilpotent (Matrix.toLinAlgEquiv' (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)) := by
    refine ⟨2, ?_⟩
    rw [← map_pow]
    have : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
    rw [this, map_zero]
  have hz := Module.End.eq_zero_of_isNilpotent_isSemisimple hn hs
  have hz' : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) = 0 :=
    (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin 2)).injective (by rw [hz, map_zero])
  have := congrFun (congrFun hz' 0) 1
  simp at this

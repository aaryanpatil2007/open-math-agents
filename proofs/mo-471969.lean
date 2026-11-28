import OMAStatements.S_mo_471969

-- Problem: MathOverflow 471969 (diagonal cofactors of an odd-order symmetric zero-one matrix).
-- Refutation: an explicit symmetric 0/1 matrix A of order 11 with zero diagonal and an integer
-- matrix B with zero diagonal such that A * B = 128 * I. Hence det A is nonzero and
-- adj A = (det A / 128) * B has zero diagonal, so every diagonal cofactor vanishes.

namespace OMA.P_mo_471969
open OMA.S_mo_471969 

def Az : Matrix (Fin 11) (Fin 11) ℤ :=
  !![0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0;
    1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1;
    1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1;
    1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0;
    0, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1;
    1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1;
    1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1;
    1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0;
    0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0;
    0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0;
    0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0]

def Bz : Matrix (Fin 11) (Fin 11) ℤ :=
  !![0, -48, 64, 48, -64, 64, -16, 16, -32, 32, -32;
    -48, 0, 32, -32, 0, -32, 0, 32, -16, 64, 48;
    64, 32, 0, -32, 0, 0, -32, 32, 0, -64, 0;
    48, -32, -32, 0, 0, 32, 32, 0, 16, 0, -48;
    -64, 0, 0, 0, 0, 0, 0, 0, 64, 0, 64;
    64, -32, 0, 32, 0, 0, 32, -32, 0, -64, 0;
    -16, 0, -32, 32, 0, 32, 0, -32, -48, 64, 16;
    16, 32, 32, 0, 0, -32, -32, 0, 48, 0, -16;
    -32, -16, 0, 16, 64, 0, -48, 48, 0, -32, 0;
    32, 64, -64, 0, 0, -64, 64, 0, -32, 0, -32;
    -32, 48, 0, -48, 64, 0, 16, -16, 0, -32, 0]

set_option maxRecDepth 100000 in
lemma hAB : Az * Bz = (128 : ℤ) • (1 : Matrix (Fin 11) (Fin 11) ℤ) := by
  decide

set_option maxRecDepth 100000 in
lemma hsymm : Az.transpose = Az := by decide

set_option maxRecDepth 100000 in
lemma h01m : Matrix.of (fun i j => Az i j * (Az i j - 1)) = (0 : Matrix (Fin 11) (Fin 11) ℤ) := by
  decide

lemma h01 (i j : Fin 11) : Az i j = 0 ∨ Az i j = 1 := by
  have := congrFun (congrFun h01m i) j
  simp only [Matrix.of_apply, Matrix.zero_apply] at this
  rcases mul_eq_zero.mp this with h | h
  · left; exact h
  · right; omega

set_option maxRecDepth 100000 in
lemma hdiag : ∀ i, Az i i = 0 := by decide

set_option maxRecDepth 100000 in
lemma hBdiag : ∀ i, Bz i i = 0 := by decide

lemma hdet : Az.det ≠ 0 := by
  intro h
  have := congrArg Matrix.det hAB
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_smul, Matrix.det_one] at this
  norm_num at this

lemma hadj (i : Fin 11) : Az.adjugate i i = 0 := by
  have h1 : Az.adjugate * (Az * Bz) = Az.det • Bz := by
    rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  rw [hAB, Matrix.mul_smul, Matrix.mul_one] at h1
  have h3 : (128 : ℤ) * Az.adjugate i i = Az.det * Bz i i := by
    have := congrFun (congrFun h1 i) i
    simpa only [Matrix.smul_apply, smul_eq_mul] using this
  rw [hBdiag i, mul_zero] at h3
  rcases mul_eq_zero.mp h3 with h | h
  · norm_num at h
  · exact h

end OMA.P_mo_471969

open OMA.S_mo_471969 OMA.P_mo_471969 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471969.main) := by
  intro h
  have hs : ((Int.castRingHom ℝ).mapMatrix Az).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    show (Int.castRingHom ℝ) (Az j i) = (Int.castRingHom ℝ) (Az i j)
    have := congrFun (congrFun hsymm i) j
    rw [Matrix.transpose_apply] at this
    rw [this]
  have h01' : ∀ i j, ((Int.castRingHom ℝ).mapMatrix Az) i j = 0 ∨
      ((Int.castRingHom ℝ).mapMatrix Az) i j = 1 := by
    intro i j
    rcases h01 i j with h | h
    · left
      show (Int.castRingHom ℝ) (Az i j) = 0
      rw [h]; simp
    · right
      show (Int.castRingHom ℝ) (Az i j) = 1
      rw [h]; simp
  have hd' : ∀ i, ((Int.castRingHom ℝ).mapMatrix Az) i i = 0 := by
    intro i
    show (Int.castRingHom ℝ) (Az i i) = 0
    rw [hdiag i]; simp
  have hdet' : ((Int.castRingHom ℝ).mapMatrix Az).det ≠ 0 := by
    rw [← RingHom.map_det]
    intro h0
    exact hdet (by simpa using h0)
  obtain ⟨i, hi⟩ := h 11 (by decide) _ hs h01' hd' hdet'
  apply hi
  rw [← RingHom.map_adjugate]
  show (Int.castRingHom ℝ) (Az.adjugate i i) = 0
  rw [hadj i]; simp

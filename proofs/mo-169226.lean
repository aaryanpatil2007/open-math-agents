import OMAStatements.S_mo_169226
import Mathlib

-- Problem: MathOverflow 169226 (parametrization of the solutions of x^2 + y^2 - b (z^2 + w^2) = 1).
-- Proof: given a solution, let q be the gcd of (|x| + 1, y, z, w) and divide by it to get the
-- primitive vector (m, n, r, s); expanding the equation gives quad * q = 2 m. Conversely the
-- parametrized quadruple satisfies the equation by direct expansion.

open OMA.S_mo_169226 in
theorem OMA.solution : type_of% @OMA.S_mo_169226.main := by
  intro b x y z w
  constructor
  · intro h
    have hx : 0 < |x| + 1 := by positivity
    have hgne : content (|x| + 1) y z w ≠ 0 := by
      unfold content
      intro h0
      rw [Int.gcd_eq_zero_iff] at h0
      have h1 := h0.1
      norm_cast at h1
      rw [Int.gcd_eq_zero_iff] at h1
      omega
    have hgpos : (0 : ℤ) < (content (|x| + 1) y z w : ℤ) := by
      exact_mod_cast Nat.pos_of_ne_zero hgne
    have dA : (content (|x| + 1) y z w : ℤ) ∣ (Int.gcd (|x| + 1) y : ℤ) := Int.gcd_dvd_left _ _
    have dB : (content (|x| + 1) y z w : ℤ) ∣ (Int.gcd z w : ℤ) := Int.gcd_dvd_right _ _
    obtain ⟨m, hm⟩ := dA.trans (Int.gcd_dvd_left (|x| + 1) y)
    obtain ⟨n, hn⟩ := dA.trans (Int.gcd_dvd_right (|x| + 1) y)
    obtain ⟨r, hr⟩ := dB.trans (Int.gcd_dvd_left z w)
    obtain ⟨s, hs⟩ := dB.trans (Int.gcd_dvd_right z w)
    set g : ℤ := (content (|x| + 1) y z w : ℤ) with hg
    have hmpos : 0 < m := by
      have : 0 < g * m := by rw [← hm]; exact hx
      exact (pos_iff_pos_of_mul_pos this).mp hgpos
    refine ⟨m, n, r, s, g, hmpos, hgpos, ?_, ?_, ?_, hn, hr, hs⟩
    · have key : content (g * m) (g * n) (g * r) (g * s) = g.natAbs * content m n r s := by
        unfold content
        rw [Int.gcd_mul_left, Int.gcd_mul_left]
        push_cast
        rw [Int.gcd_mul_left]
        simp [abs_of_pos hgpos]
      rw [← hm, ← hn, ← hr, ← hs] at key
      have h2 : (g.natAbs : ℤ) = g := Int.natAbs_of_nonneg hgpos.le
      have h3 : (content (|x| + 1) y z w : ℤ) = g * (content m n r s : ℤ) := by
        rw [key]; push_cast; rw [abs_of_pos hgpos]
      have h4 : g * (content m n r s : ℤ) = g * 1 := by rw [← h3]; simp [hg]
      have := mul_left_cancel₀ hgpos.ne' h4
      exact_mod_cast this
    · have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
      unfold quad at h ⊢
      have e : g * ((m ^ 2 + n ^ 2 - (b : ℤ) * (r ^ 2 + s ^ 2)) * g) = g * (2 * m) := by
        have : g * ((m ^ 2 + n ^ 2 - (b : ℤ) * (r ^ 2 + s ^ 2)) * g)
            = (g * m) ^ 2 + (g * n) ^ 2 - (b : ℤ) * ((g * r) ^ 2 + (g * s) ^ 2) := by ring
        rw [this, ← hm, ← hn, ← hr, ← hs]
        have : g * (2 * m) = 2 * (g * m) := by ring
        rw [this, ← hm]
        nlinarith
      exact mul_left_cancel₀ hgpos.ne' e
    · linarith
  · rintro ⟨m, n, r, s, q, hm, hq, hc, hquad, hx, hy, hz, hw⟩
    have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
    unfold quad at hquad ⊢
    rw [← hsq, hx, hy, hz, hw]
    have : (q * m - 1) ^ 2 + (q * n) ^ 2 - (b : ℤ) * ((q * r) ^ 2 + (q * s) ^ 2)
        = q * ((m ^ 2 + n ^ 2 - (b : ℤ) * (r ^ 2 + s ^ 2)) * q) - 2 * q * m + 1 := by ring
    rw [this, hquad]; ring

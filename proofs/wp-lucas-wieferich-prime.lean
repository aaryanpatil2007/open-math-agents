import OMAStatements.S_wp_lucas_wieferich_prime

-- Problem: Lucas-Wieferich primes, as formalized (p divides U at index p - (D/p); the classical
-- Wieferich condition asks for divisibility by p^2).
-- Proof: every odd prime p satisfies the formalized condition, by the Frobenius identity
-- (2M)^p = N^p + a^p in 2x2 matrices over ZMod p, where M = [[a,1],[1,0]] and N = 2M - a.

namespace OMA.P_wp_lucas_wieferich_prime
open OMA.S_wp_lucas_wieferich_prime 

open Matrix

lemma pow_M (R : Type) [CommRing R] (a : ℤ) (n : ℕ) :
    (!![(a : R), 1; 1, 0] : Matrix (Fin 2) (Fin 2) R) ^ (n + 1) =
      !![(lucasU a (n + 2) : R), (lucasU a (n + 1) : R);
         (lucasU a (n + 1) : R), (lucasU a n : R)] := by
  induction n with
  | zero => simp [lucasU]
  | succ n ih =>
    rw [pow_succ, ih]
    have h3 : lucasU a (n + 1 + 2) = a * (a * lucasU a (n + 1) + lucasU a n) + lucasU a (n + 1) := rfl
    have hh : lucasU a (n + 1 + 1) = a * lucasU a (n + 1) + lucasU a n := rfl
    have h2 : lucasU a (n + 2) = a * lucasU a (n + 1) + lucasU a n := rfl
    rw [h3, hh]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma key (a : ℤ) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : IsLucasWieferichPrime a p := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨hp, ?_⟩
  have hodd : Odd p := hp.eq_two_or_odd'.resolve_left hp2
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h'
    have := Nat.le_of_dvd (by norm_num) hd
    have := hp.two_le
    omega
  set A : ZMod p := (a : ZMod p) with hA
  let M : Matrix (Fin 2) (Fin 2) (ZMod p) := !![A, 1; 1, 0]
  let N : Matrix (Fin 2) (Fin 2) (ZMod p) := !![A, 2; 2, -A]
  have hN2 : N * N = (A ^ 2 + 4) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hMN : (2 : ZMod p) • M = N + A • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, N] <;> ring
  obtain ⟨k, hk⟩ := hodd
  have hk2 : p / 2 = k := by omega
  have hNp : N ^ p = (A ^ 2 + 4) ^ (p / 2) • N := by
    rw [hk2, congrArg (fun n => N ^ n) hk]
    show N ^ (2 * k + 1) = _
    rw [pow_succ, pow_mul, pow_two, hN2, smul_pow, one_pow, smul_mul_assoc, one_mul]
  have hJ : (A ^ 2 + 4) ^ (p / 2) = ((jacobiSym (lucasDiscriminant a) p : ℤ) : ZMod p) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym p, legendreSym.eq_pow]
    simp [lucasDiscriminant, hA]
  have hcomm : Commute N (A • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) :=
    (Commute.one_right N).smul_right A
  have hfrob : ((2 : ZMod p) • M) ^ p
      = N ^ p + (A • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) ^ p := by
    rw [hMN]; exact add_pow_char_of_commute p hcomm
  rw [smul_pow, smul_pow, one_pow, ZMod.pow_card, ZMod.pow_card, hNp, hJ] at hfrob
  have hpm := pow_M (ZMod p) a (p - 1)
  have hp1 := hp.pos
  rw [show p - 1 + 1 = p by omega, show p - 1 + 2 = p + 1 by omega] at hpm
  change M ^ p = _ at hpm
  have hL : ∀ x y z : ZMod p, (2 : ZMod p) • (!![x, y; y, z] : Matrix (Fin 2) (Fin 2) (ZMod p))
      = !![2 * x, 2 * y; 2 * y, 2 * z] := by
    intro x y z; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hR : ∀ c : ZMod p, c • N + A • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))
      = !![c * A + A, c * 2; c * 2, -(c * A) + A] := by
    intro c; ext i j; fin_cases i <;> fin_cases j <;> simp [N]
  rw [hpm, hL, hR] at hfrob
  rcases jacobiSym.trichotomy (lucasDiscriminant a) p with h | h | h
  · have e01 : (2 : ZMod p) * ((lucasU a p : ℤ) : ZMod p)
        = ((jacobiSym (lucasDiscriminant a) p : ℤ) : ZMod p) * 2 := congrFun (congrFun hfrob 0) 1
    rw [h] at e01 ⊢
    have hidx : ((p : ℤ) - 0).toNat = p := by omega
    rw [hidx]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    have : (2 : ZMod p) * ((lucasU a p : ℤ) : ZMod p) = 0 := by
      rw [e01]; simp
    exact (mul_eq_zero.mp this).resolve_left h2ne
  · have e11 : (2 : ZMod p) * ((lucasU a (p - 1) : ℤ) : ZMod p)
        = -(((jacobiSym (lucasDiscriminant a) p : ℤ) : ZMod p) * A) + A :=
      congrFun (congrFun hfrob 1) 1
    rw [h] at e11 ⊢
    have hidx : ((p : ℤ) - 1).toNat = p - 1 := by omega
    rw [hidx]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    have : (2 : ZMod p) * ((lucasU a (p - 1) : ℤ) : ZMod p) = 0 := by
      rw [e11]; simp
    exact (mul_eq_zero.mp this).resolve_left h2ne
  · have e00 : (2 : ZMod p) * ((lucasU a (p + 1) : ℤ) : ZMod p)
        = ((jacobiSym (lucasDiscriminant a) p : ℤ) : ZMod p) * A + A :=
      congrFun (congrFun hfrob 0) 0
    rw [h] at e00 ⊢
    have hidx : ((p : ℤ) - (-1)).toNat = p + 1 := by omega
    rw [hidx]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    have : (2 : ZMod p) * ((lucasU a (p + 1) : ℤ) : ZMod p) = 0 := by
      rw [e00]; simp
    exact (mul_eq_zero.mp this).resolve_left h2ne

end OMA.P_wp_lucas_wieferich_prime

open OMA.S_wp_lucas_wieferich_prime OMA.P_wp_lucas_wieferich_prime in
theorem OMA.solution : type_of% @OMA.S_wp_lucas_wieferich_prime.main := by
  intro a _
  refine (Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)).mono ?_
  rintro p ⟨hp, hp2⟩
  exact key a p hp hp2

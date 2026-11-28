import OMAStatements.S_mo_419459
import Mathlib

-- Problem: MathOverflow 419459 (central binomial coefficients of multiples of M not divisible by p).
-- Proof: by Lucas, if p does not divide C(2m, m) then the same holds for m / p and the last digit
-- of m is below p / 2, so at most ((p + 1) / 2)^k such m lie below p^k. The map n -> n * M sends the
-- exceptional n injectively into these m, missing m = 0; the two populations partition [1, X).

namespace OMA.P_mo_419459
open OMA.S_mo_419459

theorem lucas_step (p : ℕ) (hp : p.Prime) (m : ℕ) (h : ¬ p ∣ (m + m).choose m) :
    m % p < (p + 1) / 2 ∧ ¬ p ∣ (m / p + m / p).choose (m / p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpos := hp.pos
  have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := m + m) (k := m) (p := p)
  have hr : m % p < p := Nat.mod_lt _ hpos
  have hm : m = p * (m / p) + m % p := (Nat.div_add_mod m p).symm
  generalize m / p = q at *
  generalize m % p = r at *
  by_cases h2 : r + r < p
  · have e0 : m + m = (r + r) + p * (q + q) := by rw [mul_add]; omega
    have e1 : (m + m) % p = r + r := by
      rw [e0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
    have e2 : (m + m) / p = q + q := by
      rw [e0, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt h2, zero_add]
    rw [e1, e2] at hl
    refine ⟨by omega, fun hdiv => h ?_⟩
    have h3 : p ∣ (r + r).choose r * (q + q).choose q := Dvd.dvd.mul_left hdiv _
    exact (Nat.modEq_zero_iff_dvd.mp (hl.trans (Nat.modEq_zero_iff_dvd.mpr h3)))
  · exfalso
    apply h
    have e0 : m + m = (r + r - p) + p * (q + q + 1) := by
      rw [mul_add, mul_add, mul_one]; omega
    have e1 : (m + m) % p = r + r - p := by
      rw [e0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [e1, Nat.choose_eq_zero_of_lt (by omega : r + r - p < r), zero_mul] at hl
    exact Nat.modEq_zero_iff_dvd.mp hl

theorem count_good (p : ℕ) (hp : p.Prime) : ∀ k : ℕ,
    ((Finset.range (p ^ k)).filter (fun m => ¬ p ∣ (m + m).choose m)).card ≤
      ((p + 1) / 2) ^ k := by
  intro k
  induction k with
  | zero => simpa using Finset.card_filter_le (Finset.range 1) (fun m => ¬ p ∣ (m + m).choose m)
  | succ k ih =>
    calc ((Finset.range (p ^ (k + 1))).filter (fun m => ¬ p ∣ (m + m).choose m)).card
        ≤ ((Finset.range ((p + 1) / 2)) ×ˢ
          ((Finset.range (p ^ k)).filter (fun m => ¬ p ∣ (m + m).choose m))).card := by
          apply Finset.card_le_card_of_injOn (fun m => (m % p, m / p))
          · intro m hm
            simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hm
            obtain ⟨h1, h2⟩ := lucas_step p hp m hm.2
            simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range,
              Finset.mem_filter]
            refine ⟨h1, ?_, h2⟩
            apply Nat.div_lt_of_lt_mul
            rw [← pow_succ']
            exact hm.1
          · intro a _ b _ hab
            simp only [Prod.mk.injEq] at hab
            rw [← Nat.div_add_mod a p, ← Nat.div_add_mod b p, hab.1, hab.2]
      _ = ((p + 1) / 2) * ((Finset.range (p ^ k)).filter
            (fun m => ¬ p ∣ (m + m).choose m)).card := by
          rw [Finset.card_product, Finset.card_range]
      _ ≤ ((p + 1) / 2) * ((p + 1) / 2) ^ k := Nat.mul_le_mul_left _ ih
      _ = ((p + 1) / 2) ^ (k + 1) := by rw [pow_succ']

end OMA.P_mo_419459

open OMA.S_mo_419459 OMA.P_mo_419459 in
theorem OMA.solution : type_of% @OMA.S_mo_419459.main := by
  intro p M X k hp hM hX hle
  have hcount := count_good p hp k
  generalize hS : (Finset.range (p ^ k)).filter (fun m => ¬ p ∣ (m + m).choose m) = S at hcount
  have h0 : 0 ∈ S := by
    rw [← hS]
    simp [hp.pos, hp.ne_one, Nat.dvd_one]
  have h1 : (exceptional p M X).card ≤ (S.erase 0).card := by
    apply Finset.card_le_card_of_injOn (fun n => n * M)
    · intro n hn
      simp only [exceptional, Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq] at hn
      rw [Finset.mem_coe, Finset.mem_erase, ← hS, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_, hn.2⟩
      · have := Nat.mul_pos hn.1.1 hM
        show n * M ≠ 0
        omega
      · calc n * M < X * M := Nat.mul_lt_mul_of_pos_right hn.1.2 hM
          _ = M * X := mul_comm _ _
          _ ≤ _ := hle
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_right hM hab
  rw [Finset.card_erase_of_mem h0] at h1
  have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨0, h0⟩
  have hfirst : (exceptional p M X).card + 1 ≤ ((p + 1) / 2) ^ k := by omega
  refine ⟨hfirst, ?_⟩
  have hsum : (divisible p M X).card + (exceptional p M X).card = X - 1 := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.Ico 1 X)
      (fun n => p ∣ (n * M + n * M).choose (n * M))
    simpa [divisible, exceptional] using this
  omega

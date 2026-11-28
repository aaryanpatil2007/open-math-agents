import OMAStatements.S_mo_373001

-- Problem: MathOverflow 373001 (commutator power realizing a twist of a generating pair).
-- Proof: G = A_7 with a = (3 4)(5 6), b a 7-cycle, r = 3. Generation is shown by exhibiting
-- elements of orders 7, 5, 3, 4, so a proper subgroup would have index at most 6, impossible
-- in a simple group of order 2520.

namespace OMA.P_mo_373001

open Equiv

theorem index_bound {G : Type*} [Group G] [Finite G] [IsSimpleGroup G] (H : Subgroup G)
    (hne : H ≠ ⊤) : Nat.card G ≤ (H.index).factorial := by
  have hcore : H.normalCore = ⊥ := by
    rcases (Subgroup.normalCore_normal H).eq_bot_or_eq_top with h | h
    · exact h
    · exact absurd (top_le_iff.mp (h ▸ Subgroup.normalCore_le H)) hne
  have hinj : Function.Injective (MulAction.toPermHom G (G ⧸ H)) := by
    rw [← MonoidHom.ker_eq_bot_iff, ← Subgroup.normalCore_eq_ker, hcore]
  have hle := Nat.card_le_card_of_injective _ hinj
  rwa [Nat.card_perm] at hle

def a0 : Perm (Fin 7) := swap 3 4 * swap 5 6
def b0 : Perm (Fin 7) := swap 0 3 * swap 3 2 * swap 2 5 * swap 5 1 * swap 1 4 * swap 4 6

theorem a0_mem : a0 ∈ alternatingGroup (Fin 7) := by
  rw [Perm.mem_alternatingGroup]; decide
theorem b0_mem : b0 ∈ alternatingGroup (Fin 7) := by
  rw [Perm.mem_alternatingGroup]; decide

set_option maxRecDepth 100000 in
theorem ea2 : a0 ^ 2 = 1 ∧ a0 ≠ 1 := by decide
set_option maxRecDepth 100000 in
theorem eb7 : b0 ^ 7 = 1 ∧ b0 ≠ 1 := by decide
set_option maxRecDepth 100000 in
theorem e5 : (a0 * b0 * b0 * b0) ^ 5 = 1 ∧ a0 * b0 * b0 * b0 ≠ 1 := by decide
set_option maxRecDepth 100000 in
theorem e3 : (a0 * b0 * a0 * b0 * b0 * b0) ^ 3 = 1 ∧ a0 * b0 * a0 * b0 * b0 * b0 ≠ 1 := by decide
set_option maxRecDepth 100000 in
theorem e4 : (a0 * b0 * a0 * b0 * b0 * a0 * b0 * b0 * b0 * b0) ^ 2 ^ (1 + 1) = 1 ∧
    ¬ (a0 * b0 * a0 * b0 * b0 * a0 * b0 * b0 * b0 * b0) ^ 2 ^ 1 = 1 := by decide
set_option maxRecDepth 100000 in
theorem eg : (a0⁻¹ * b0⁻¹ * a0 * b0) ^ 3 * a0 * ((a0⁻¹ * b0⁻¹ * a0 * b0) ^ 3)⁻¹ = a0 ∧
    (a0⁻¹ * b0⁻¹ * a0 * b0) ^ 3 * b0 * ((a0⁻¹ * b0⁻¹ * a0 * b0) ^ 3)⁻¹ = a0 * b0 := by decide

def a : alternatingGroup (Fin 7) := ⟨a0, a0_mem⟩
def b : alternatingGroup (Fin 7) := ⟨b0, b0_mem⟩

theorem card_G : Nat.card (alternatingGroup (Fin 7)) = 2520 := by
  have h := two_mul_card_alternatingGroup (α := Fin 7)
  rw [Fintype.card_perm, Fintype.card_fin] at h
  have h7 : (7 : ℕ).factorial = 5040 := by decide
  rw [Nat.card_eq_fintype_card]
  omega

instance : IsSimpleGroup (alternatingGroup (Fin 7)) :=
  alternatingGroup.isSimpleGroup (by simp)

theorem closure_top : Subgroup.closure ({a, b} : Set (alternatingGroup (Fin 7))) = ⊤ := by
  obtain ⟨H, hH⟩ : ∃ H : Subgroup (alternatingGroup (Fin 7)), H = Subgroup.closure {a, b} :=
    ⟨_, rfl⟩
  rw [← hH]
  have ha : a ∈ H := hH ▸ Subgroup.subset_closure (by simp)
  have hb : b ∈ H := hH ▸ Subgroup.subset_closure (by simp)
  clear hH
  have h7 : 7 ∣ Nat.card H := by
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    have ho : orderOf b = 7 := by
      rw [← Subgroup.orderOf_coe]
      show orderOf b0 = 7
      exact orderOf_eq_prime eb7.1 eb7.2
    have h := Subgroup.orderOf_dvd_natCard H hb
    rwa [ho] at h
  have h5 : 5 ∣ Nat.card H := by
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have ho : orderOf (a * b * b * b) = 5 := by
      rw [← Subgroup.orderOf_coe]
      show orderOf (a0 * b0 * b0 * b0) = 5
      exact orderOf_eq_prime e5.1 e5.2
    have h := Subgroup.orderOf_dvd_natCard H
      (H.mul_mem (H.mul_mem (H.mul_mem ha hb) hb) hb)
    rwa [ho] at h
  have h3 : 3 ∣ Nat.card H := by
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have ho : orderOf (a * b * a * b * b * b) = 3 := by
      rw [← Subgroup.orderOf_coe]
      show orderOf (a0 * b0 * a0 * b0 * b0 * b0) = 3
      exact orderOf_eq_prime e3.1 e3.2
    have h := Subgroup.orderOf_dvd_natCard H
      (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem ha hb) ha) hb) hb) hb)
    rwa [ho] at h
  have h4 : 4 ∣ Nat.card H := by
    have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    have ho : orderOf (a * b * a * b * b * a * b * b * b * b) = 2 ^ (1 + 1) := by
      rw [← Subgroup.orderOf_coe]
      show orderOf (a0 * b0 * a0 * b0 * b0 * a0 * b0 * b0 * b0 * b0) = 2 ^ (1 + 1)
      exact orderOf_eq_prime_pow e4.2 e4.1
    have h := Subgroup.orderOf_dvd_natCard H
      (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem
        (H.mul_mem (H.mul_mem ha hb) ha) hb) hb) ha) hb) hb) hb) hb)
    rwa [ho] at h
  have h420 : 420 ∣ Nat.card H := by
    have h35 : 35 ∣ Nat.card H := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h7 h5
    have h105 : 105 ∣ Nat.card H := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h35 h3
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h105 h4
  have hidx : Nat.card H * H.index = 2520 := by
    rw [Subgroup.card_mul_index, card_G]
  by_contra hne
  have hbound := index_bound H hne
  rw [card_G] at hbound
  obtain ⟨k, hk⟩ := h420
  rw [hk] at hidx
  have hindex : H.index ≤ 6 := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · omega
    · nlinarith
  have h6 : (H.index).factorial ≤ (6 : ℕ).factorial := Nat.factorial_le hindex
  have h6' : (6 : ℕ).factorial = 720 := by decide
  omega

end OMA.P_mo_373001

open OMA.P_mo_373001 in
theorem OMA.solution : type_of% @OMA.S_mo_373001.main := by
  refine ⟨alternatingGroup (Fin 7), inferInstance, inferInstance, inferInstance,
    a, b, 3, ?_, closure_top, ?_⟩
  · have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    have ho : orderOf a = 2 := by
      rw [← Subgroup.orderOf_coe]
      show orderOf a0 = 2
      exact orderOf_eq_prime ea2.1 ea2.2
    rw [ho]; exact Nat.prime_two
  · have hz : (a⁻¹ * b⁻¹ * a * b) ^ (3 : ℤ) = (a⁻¹ * b⁻¹ * a * b) ^ 3 := zpow_natCast _ 3
    simp only [hz]
    exact ⟨Subtype.ext eg.1, Subtype.ext eg.2⟩

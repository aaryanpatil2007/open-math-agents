import OMAStatements.S_mo_119430
import Mathlib

-- Problem: MathOverflow 119430 (bounded common block size for two maps with A^3 = A, B^3 = B).
-- Refutation: on dimension 2k + 2 take two explicit idempotents A, B whose product N = B A is
-- nilpotent with N^k nonzero. On a common invariant summand of dimension at most k the map N^k
-- vanishes, so a decomposition into such blocks would force N^k = 0.

namespace OMA.P_mo_119430
open OMA.S_mo_119430

def ex {n : ℕ} (g : Fin n → ℂ) (m : ℕ) : ℂ := if h : m < n then g ⟨m, h⟩ else 0

theorem ex_add {n : ℕ} (f g : Fin n → ℂ) (m : ℕ) : ex (f + g) m = ex f m + ex g m := by
  unfold ex; split_ifs <;> simp

theorem ex_smul {n : ℕ} (c : ℂ) (g : Fin n → ℂ) (m : ℕ) : ex (c • g) m = c * ex g m := by
  unfold ex; split_ifs <;> simp

theorem ex_val {n : ℕ} (g : Fin n → ℂ) (i : Fin n) : ex g i.val = g i := by
  unfold ex; simp

def opA (n : ℕ) : Module.End ℂ (Fin n → ℂ) where
  toFun f i := if i.val % 2 = 1 then f i + ex f (i.val - 1) else 0
  map_add' f g := by
    funext i
    simp only [Pi.add_apply, ex_add]
    split_ifs <;> ring
  map_smul' c f := by
    funext i
    simp only [Pi.smul_apply, ex_smul, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

def opB (n : ℕ) : Module.End ℂ (Fin n → ℂ) where
  toFun f i := if i.val % 2 = 0 then f i + (if 0 < i.val then ex f (i.val - 1) else 0) else 0
  map_add' f g := by
    funext i
    simp only [Pi.add_apply, ex_add]
    split_ifs <;> ring
  map_smul' c f := by
    funext i
    simp only [Pi.smul_apply, ex_smul, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem opA_apply {n : ℕ} (f : Fin n → ℂ) (i : Fin n) :
    opA n f i = if i.val % 2 = 1 then f i + ex f (i.val - 1) else 0 := rfl

theorem opB_apply {n : ℕ} (f : Fin n → ℂ) (i : Fin n) :
    opB n f i = if i.val % 2 = 0 then f i + (if 0 < i.val then ex f (i.val - 1) else 0) else 0 :=
  rfl

theorem ex_lt {n : ℕ} (g : Fin n → ℂ) (m : ℕ) (h : m < n) : ex g m = g ⟨m, h⟩ := by
  unfold ex; simp [h]

theorem ex_opA {n : ℕ} (f : Fin n → ℂ) (m : ℕ) (h : m < n) :
    ex (opA n f) m = if m % 2 = 1 then ex f m + ex f (m - 1) else 0 := by
  rw [ex_lt _ m h, ex_lt _ m h, opA_apply]

theorem ex_opB {n : ℕ} (f : Fin n → ℂ) (m : ℕ) (h : m < n) :
    ex (opB n f) m = if m % 2 = 0 then ex f m + (if 0 < m then ex f (m - 1) else 0) else 0 := by
  rw [ex_lt _ m h, ex_lt _ m h, opB_apply]

theorem opA_idem (n : ℕ) : opA n ^ 3 = opA n := by
  have h : opA n * opA n = opA n := by
    refine LinearMap.ext fun f => funext fun i => ?_
    rw [Module.End.mul_apply, opA_apply, ex_opA _ _ (by omega), opA_apply]
    by_cases h1 : i.val % 2 = 1
    · have h2 : ¬ (i.val - 1) % 2 = 1 := by omega
      simp [h1, h2]
    · simp [h1]
  rw [pow_succ, pow_two, h, h]

theorem opB_idem (n : ℕ) : opB n ^ 3 = opB n := by
  have h : opB n * opB n = opB n := by
    refine LinearMap.ext fun f => funext fun i => ?_
    rw [Module.End.mul_apply, opB_apply, ex_opB _ _ (by omega), opB_apply]
    by_cases h1 : i.val % 2 = 0
    · by_cases h3 : 0 < i.val
      · have h2 : ¬ (i.val - 1) % 2 = 0 := by omega
        simp [h1, h2, h3]
      · simp [h1, h3]
    · simp [h1]
  rw [pow_succ, pow_two, h, h]

theorem ex_N {n : ℕ} (f : Fin n → ℂ) (m : ℕ) (hm : m < n) :
    ex ((opB n * opA n) f) m =
      if m % 2 = 0 ∧ 0 < m then ex f (m - 1) + ex f (m - 2) else 0 := by
  rw [Module.End.mul_apply, ex_opB _ _ hm, ex_opA _ _ hm, ex_opA _ _ (by omega)]
  by_cases h1 : m % 2 = 0
  · by_cases h3 : 0 < m
    · have h2 : ¬ m % 2 = 1 := by omega
      have h4 : (m - 1) % 2 = 1 := by omega
      have h5 : m - 1 - 1 = m - 2 := by omega
      simp [h1, h3, h4, h5]
    · have h2 : ¬ m % 2 = 1 := by omega
      simp [h1, h3]
  · simp [h1]

theorem N_vanish {n : ℕ} (f : Fin n → ℂ) :
    ∀ j m : ℕ, m < n → m < 2 * j → ex (((opB n * opA n) ^ j) f) m = 0 := by
  intro j
  induction j with
  | zero => intro m _ hm; omega
  | succ j ih =>
    intro m hmn hm
    rw [pow_succ', Module.End.mul_apply, ex_N _ _ hmn]
    split_ifs with h
    · rw [ih (m - 1) (by omega) (by omega), ih (m - 2) (by omega) (by omega), add_zero]
    · rfl

theorem N_delta {n : ℕ} (f : Fin n → ℂ) (hf : ∀ m, m < n → ex f m = if m = 0 then 1 else 0) :
    ∀ j m : ℕ, m < n → ex (((opB n * opA n) ^ j) f) m = if m = 2 * j then 1 else 0 := by
  intro j
  induction j with
  | zero =>
    intro m hm; rw [pow_zero, Module.End.one_apply, hf m hm]
  | succ j ih =>
    intro m hm
    rw [pow_succ', Module.End.mul_apply, ex_N _ _ hm]
    by_cases h1 : m % 2 = 0 ∧ 0 < m
    · rw [if_pos h1, ih (m - 1) (by omega), ih (m - 2) (by omega)]
      have h2 : ¬ (m - 1 = 2 * j) := by omega
      rw [if_neg h2, zero_add]
      by_cases h3 : m = 2 * (j + 1)
      · rw [if_pos h3, if_pos (by omega)]
      · rw [if_neg h3, if_neg (by omega)]
    · rw [if_neg h1, if_neg (by omega)]

theorem aux_nil {n : ℕ} (N : Module.End ℂ (Fin n → ℂ)) (m : ℕ) (hN : N ^ m = 0)
    (V : Submodule ℂ (Fin n → ℂ)) (hV : ∀ v ∈ V, N v ∈ V) (k : ℕ)
    (hk : Module.finrank ℂ V ≤ k) : ∀ v ∈ V, (N ^ k) v = 0 := by
  intro v hv
  have hnil : IsNilpotent (N.restrict hV) := by
    refine ⟨m, ?_⟩
    rw [Module.End.pow_restrict]
    ext x
    simp [hN]
  have h1 := LinearMap.aeval_self_charpoly (N.restrict hV)
  rw [hnil.charpoly_eq_X_pow_finrank] at h1
  simp only [map_pow, Polynomial.aeval_X] at h1
  have h2 : (N.restrict hV) ^ k = 0 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, h1, zero_mul]
  have h3 : ((((N.restrict hV) ^ k) ⟨v, hv⟩ : V) : Fin n → ℂ) = 0 := by rw [h2]; rfl
  rw [Module.End.pow_restrict] at h3
  exact h3

end OMA.P_mo_119430

open OMA.S_mo_119430 OMA.P_mo_119430 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_119430.main) := by
  rintro ⟨k, h⟩
  obtain ⟨m, V, hint, hV⟩ := h (2 * k + 2) (opA _) (opB _) (opA_idem _) (opB_idem _)
  have hNm : (opB (2 * k + 2) * opA (2 * k + 2)) ^ (k + 1) = 0 := by
    refine LinearMap.ext fun f => funext fun i => ?_
    have h1 := N_vanish f (k + 1) i.val i.2 (by omega)
    rw [ex_val] at h1
    rw [h1]; rfl
  have hzero : ∀ v : Fin (2 * k + 2) → ℂ, ((opB (2 * k + 2) * opA (2 * k + 2)) ^ k) v = 0 := by
    intro v
    have hv : v ∈ ⨆ i, V i := by rw [hint.submodule_iSup_eq_top]; trivial
    refine Submodule.iSup_induction V (motive := fun v =>
      ((opB (2 * k + 2) * opA (2 * k + 2)) ^ k) v = 0) hv ?_ ?_ ?_
    · intro i x hx
      exact aux_nil _ (k + 1) hNm (V i)
        (fun y hy => (hV i).2.2 _ ((hV i).2.1 _ hy)) k (hV i).1 x hx
    · simp
    · intro x y hx hy; rw [map_add, hx, hy, add_zero]
  have hd := N_delta (n := 2 * k + 2) (fun i => if i.val = 0 then 1 else 0) (by
    intro m hm
    rw [ex_lt _ m hm]) k (2 * k) (by omega)
  rw [hzero] at hd
  rw [ex_lt _ _ (by omega)] at hd
  simp at hd

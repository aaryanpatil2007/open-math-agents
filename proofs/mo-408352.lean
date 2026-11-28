import OMAStatements.S_mo_408352
import Mathlib

-- Problem: MathOverflow 408352 (lights-out type puzzle on a path of odd length).
-- Proof: the presses are forced by the recursion press (k+2) = press k + 1 + bits (k+1) with
-- press 0 = 0, press 1 = 1 + bits 0; the last equation holds exactly under the parity hypothesis.

namespace OMA.P_mo_408352
open OMA.S_mo_408352 

def pr (bits : ℕ → ZMod 2) : ℕ → ZMod 2
  | 0 => 0
  | 1 => 1 + bits 0
  | (k+2) => pr bits k + (1 + bits (k+1))

lemma h2 : (2 : ZMod 2) = 0 := by decide

lemma ep_step (bits : ℕ → ZMod 2) (m : ℕ) :
    evenParity (2*(m+1)+1) bits = evenParity (2*m+1) bits + bits (2*m+1+1) := by
  have e : 2*(m+1)+1 = (2*m+1)+1+1 := by ring
  rw [e]
  unfold evenParity
  rw [Finset.sum_range_succ, Finset.sum_range_succ, if_neg (by omega), if_pos (by omega), add_zero]

lemma pr_odd (bits : ℕ → ZMod 2) (m : ℕ) :
    pr bits (2*m+1) = ((m+1 : ℕ) : ZMod 2) + evenParity (2*m+1) bits := by
  induction m with
  | zero => simp [pr, evenParity]
  | succ m ih =>
    have e : 2*(m+1)+1 = (2*m+1)+2 := by ring
    rw [ep_step bits m, e]
    show pr bits (2*m+1) + (1 + bits (2*m+1+1)) = _
    rw [ih]; push_cast; ring

lemma key (M : ℕ) (bits : ℕ → ZMod 2)
    (h : ((M+1 : ℕ) : ZMod 2) + evenParity (2*M+1) bits = 0) : reachable (2*M+1) bits := by
  refine ⟨pr bits, ?_⟩
  intro i hi
  rcases i with _ | k
  · rw [if_pos rfl, add_zero]
    by_cases hM : 0 + 1 < 2*M+1
    · rw [if_pos hM]
      show bits 0 + (1 + bits 0) = 1
      linear_combination (bits 0) * h2
    · rw [if_neg hM, add_zero]
      have hM0 : M = 0 := by omega
      subst hM0
      have e1 : evenParity (2*0+1) bits = bits 0 := by simp [evenParity]
      rw [e1] at h
      push_cast at h
      linear_combination h - h2
  · rw [if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel]
    by_cases hlt : k+1+1 < 2*M+1
    · rw [if_pos hlt]
      show bits (k+1) + pr bits k + (pr bits k + (1 + bits (k+1))) = 1
      linear_combination (bits (k+1) + pr bits k) * h2
    · rw [if_neg hlt, add_zero]
      obtain ⟨m, rfl⟩ : ∃ m, M = m+1 := ⟨M-1, by omega⟩
      have hk : k = 2*m+1 := by omega
      subst hk
      have e := pr_odd bits m
      rw [ep_step bits m] at h
      rw [e]
      push_cast at h ⊢
      linear_combination h - h2

end OMA.P_mo_408352

open OMA.S_mo_408352 OMA.P_mo_408352 in
theorem OMA.solution : type_of% @OMA.S_mo_408352.main := by
  constructor
  · intro n bits h
    have e : 4*n+1 = 2*(2*n)+1 := by ring
    rw [e] at h ⊢
    apply key
    rw [h]; push_cast; linear_combination ((n:ZMod 2) + 1) * h2
  · intro n bits h
    have e : 4*n+3 = 2*(2*n+1)+1 := by ring
    rw [e] at h ⊢
    apply key
    rw [h]; push_cast; linear_combination ((n:ZMod 2) + 1) * h2

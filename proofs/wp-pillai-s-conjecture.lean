import OMAStatements.S_wp_pillai_s_conjecture

-- Problem: Pillai conjecture, as formalized (A, B, C range over all integers, zero included).
-- Refutation: A = B = C = 0, m = n = 3; every pair of positive integers is then a solution,
-- so the solution set is infinite.

open OMA.S_wp_pillai_s_conjecture in
theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_pillai_s_conjecture.main) := by
  intro h
  have hfin := h 0 0 0 3 3 (by norm_num) (by norm_num) (by norm_num)
  have hinf : Set.Infinite {p : ℤ × ℤ | 0 < p.1 ∧ 0 < p.2 ∧ (0:ℤ) * p.1 ^ 3 - 0 * p.2 ^ 3 = 0} := by
    apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (((k : ℤ) + 1, (1 : ℤ)) : ℤ × ℤ))
    · intro a b hab
      simp only [Prod.mk.injEq, and_true] at hab
      omega
    · intro k
      refine ⟨?_, ?_, ?_⟩
      · show (0:ℤ) < (k:ℤ) + 1
        omega
      · show (0:ℤ) < 1
        norm_num
      · simp
  exact hinf hfin

import OMAStatements.S_mo_265886

-- Problem: Is this set empty? (MathOverflow 265886)
-- Upstream: statements/mo-265886.lean (declaration OMA.S_mo_265886.main)
-- Refutation of the statement as formalized: T is an unconstrained real, so a negative T
-- (T = -2) makes the lower bounds on |c i|, |d i| vacuous while T ^ 2 = 4 stays large.
-- Witness: m = 2, c = (1,-1), d = (1,1), e = (5,6), f = (-17,5), v = (1,1,2).

open OMA.S_mo_265886 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265886.main) := by
  intro h
  have key := h 2 (-2) ![1, -1] ![1, 1] ![5, 6] ![-17, 5] ?_ ?_ ?_ ?_ ?_ ![1, 1, 2] ?_ ?_ ?_
  · obtain ⟨i, hi⟩ := key
    fin_cases i <;> norm_num at hi
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    have h2 := congrFun hg 2
    simp [Fin.sum_univ_two, bidiagonalRows] at h0 h2
    intro i; fin_cases i <;> simp <;> linarith
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    have h2 := congrFun hg 2
    simp [Fin.sum_univ_two, bidiagonalRows] at h0 h2
    intro i; fin_cases i <;> simp <;> linarith
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · norm_num [Fin.prod_univ_two]
  · intro hv
    have := congrFun hv 0
    simp at this
  · have e : (fun i => (((![1, 1, 2] : Fin 3 → ℤ) i : ℤ) : ℝ)) =
        (1 : ℝ) • bidiagonalRows ![1, -1] ![1, 1] 0 +
          (-2 : ℝ) • bidiagonalRows ![1, -1] ![1, 1] 1 := by
      funext i; fin_cases i <;> norm_num [bidiagonalRows]
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  · have e : (fun i => (((![1, 1, 2] : Fin 3 → ℤ) i : ℤ) : ℝ)) =
        (1 / 5 : ℝ) • bidiagonalRows ![5, 6] ![-17, 5] 0 +
          (-2 / 5 : ℝ) • bidiagonalRows ![5, 6] ![-17, 5] 1 := by
      funext i; fin_cases i <;> norm_num [bidiagonalRows]
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

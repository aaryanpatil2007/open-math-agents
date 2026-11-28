import OMAStatements.S_mo_85848

-- Problem: MathOverflow 85848.
-- Proof: by downward induction the tail intersections lose one dimension at each step, so the
-- intersection of W 1, ..., W d is zero; then W 0 would have to be everything, contradicting
-- its dimension d - 1.

open OMA.S_mo_85848 Submodule in
theorem OMA.solution : type_of% @OMA.S_mo_85848.main := by
  intro p d _ V _ _ _ hd
  rintro ⟨W, -, hrank, hsup, x, hx⟩
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · have hsub : Subsingleton V := Module.finrank_zero_iff.mp hd
    exact hx 0 (by rw [Subsingleton.elim x 0]; exact zero_mem _)
  · have key : ∀ m : ℕ, m + 1 ≤ d →
        Module.finrank (ZMod p) (tailIntersection W (d - m)) + m + 1 ≤ d := by
      intro m
      induction m with
      | zero =>
        intro _
        have hle : tailIntersection W (d - 0) ≤ W (Fin.last d) := by
          unfold tailIntersection
          exact iInf₂_le (Fin.last d) (by simp)
        have h2 := Submodule.finrank_mono hle
        rw [hrank] at h2
        omega
      | succ m ih =>
        intro hm
        have ih' := ih (by omega)
        have hi : d - (m + 1) < d := by omega
        have h1 := hsup ⟨d - (m + 1), hi⟩
        have hidx : d - (m + 1) + 1 = d - m := by omega
        simp only [hidx] at h1
        have hle : tailIntersection W (d - (m + 1)) ≤
            W (Fin.castSucc ⟨d - (m + 1), hi⟩) ⊓ tailIntersection W (d - m) := by
          apply le_inf
          · unfold tailIntersection
            exact iInf₂_le (Fin.castSucc ⟨d - (m + 1), hi⟩) (by simp)
          · unfold tailIntersection
            exact le_iInf₂ fun j hj => iInf₂_le j (by omega)
        have h2 := Submodule.finrank_mono hle
        have h3 := Submodule.finrank_sup_add_finrank_inf_eq
          (W (Fin.castSucc ⟨d - (m + 1), hi⟩)) (tailIntersection W (d - m))
        rw [h1, finrank_top, hd, hrank] at h3
        omega
    have h0 := key (d - 1) (by omega)
    have hd1 : d - (d - 1) = 1 := by omega
    rw [hd1] at h0
    have hz : Module.finrank (ZMod p) (tailIntersection W 1) = 0 := by omega
    have hbot : tailIntersection W 1 = ⊥ := Submodule.finrank_eq_zero.mp hz
    have h1 := hsup ⟨0, hpos⟩
    simp only [zero_add] at h1
    rw [hbot, sup_bot_eq] at h1
    have h4 := hrank (Fin.castSucc ⟨0, hpos⟩)
    rw [h1, finrank_top, hd] at h4
    omega

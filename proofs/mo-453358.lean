import OMAStatements.S_mo_453358

-- Problem: MathOverflow 453358 (covering by half balls versus packing, and iterated packing).
-- Proof: (1) cover a ball by M half balls and each of those by M quarter balls; an (r/2)-separated
-- set has at most one point in each quarter ball. (2) induction on k: a maximal (r/2)-separated
-- subset T of S has at most N points, and S is covered by the balls of radius r/2 around T.

namespace OMA.P_mo_453358
open OMA.S_mo_453358 Set Metric

lemma encard_biUnion_le {α ι : Type} (T : Finset ι) (f : ι → Set α) (c : ℕ∞)
    (h : ∀ t ∈ T, (f t).encard ≤ c) : (⋃ t ∈ T, f t).encard ≤ T.card * c := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha]
    calc (f a ∪ ⋃ t ∈ s, f t).encard ≤ (f a).encard + (⋃ t ∈ s, f t).encard :=
          Set.encard_union_le _ _
      _ ≤ c + s.card * c :=
          add_le_add (h a (Finset.mem_insert_self _ _))
            (ih (fun t ht => h t (Finset.mem_insert_of_mem ht)))
      _ = ((s.card + 1 : ℕ) : ℕ∞) * c := by push_cast; ring

end OMA.P_mo_453358

open OMA.S_mo_453358 OMA.P_mo_453358 Set Metric in
theorem OMA.solution : type_of% @OMA.S_mo_453358.main := by
  intro X _
  constructor
  · intro M hM hcov
    refine ⟨Nat.one_le_pow _ _ hM, ?_⟩
    intro x r hr S hS hsep
    obtain ⟨C, hCcard, hCcov⟩ := hcov x r hr
    have hc := fun c : X => hcov c (r/2) (by positivity)
    choose C' hC'card hC'cov using hc
    have hcover : S ⊆ ⋃ c ∈ C, ⋃ c' ∈ C' c, (S ∩ ball c' (r/2/2)) := by
      intro s hs
      have h1 := hCcov (hS hs)
      simp only [Set.mem_iUnion, exists_prop] at h1 ⊢
      obtain ⟨c, hcC, hsc⟩ := h1
      have h2 := hC'cov c hsc
      simp only [Set.mem_iUnion, exists_prop] at h2
      obtain ⟨c', hc', hsc'⟩ := h2
      exact ⟨c, hcC, c', hc', hs, hsc'⟩
    have hpiece : ∀ c' : X, (S ∩ ball c' (r/2/2)).encard ≤ 1 := by
      intro c'
      rw [Set.encard_le_one_iff]
      rintro a b ⟨haS, ha⟩ ⟨hbS, hb⟩
      by_contra hab
      have h1 : r/2 ≤ dist a b := hsep haS hbS hab
      have h2 := dist_triangle_right a b c'
      rw [mem_ball] at ha hb
      linarith
    have hinner : ∀ c ∈ C, (⋃ c' ∈ C' c, (S ∩ ball c' (r/2/2))).encard ≤ (M : ℕ∞) := by
      intro c _
      calc (⋃ c' ∈ C' c, (S ∩ ball c' (r/2/2))).encard ≤ (C' c).card * 1 :=
            encard_biUnion_le _ _ _ (fun t _ => hpiece t)
        _ ≤ (M : ℕ∞) := by
            rw [mul_one]; exact_mod_cast hC'card c
    calc S.encard ≤ (⋃ c ∈ C, ⋃ c' ∈ C' c, (S ∩ ball c' (r/2/2))).encard :=
          Set.encard_le_encard hcover
      _ ≤ C.card * (M : ℕ∞) := encard_biUnion_le _ _ _ hinner
      _ ≤ (M : ℕ∞) * (M : ℕ∞) := by
          have hC' : (C.card : ℕ∞) ≤ (M : ℕ∞) := by exact_mod_cast hCcard
          exact mul_le_mul_left hC' _
      _ = ((M ^ 2 : ℕ) : ℕ∞) := by push_cast; ring
  · intro N hN k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro x r hr S hS hsep
      have := hN.2 x r hr S hS (by simpa using hsep)
      simpa using this
    | succ k hk ih =>
      intro x r hr S hS hsep
      have hr2 : 0 < r / 2 := by positivity
      obtain ⟨T, hTS, hTsep, hTmax⟩ : ∃ T : Set X, T ⊆ S ∧ distSeparated (r/2) T ∧
          ∀ s ∈ S, ∃ t ∈ T, dist s t < r/2 := by
        let A : Set ℕ := {n | ∃ T : Set X, T ⊆ S ∧ distSeparated (r/2) T ∧ T.ncard = n}
        have hA0 : A.Nonempty := ⟨0, ∅, Set.empty_subset _, Set.pairwise_empty _, Set.ncard_empty _⟩
        have hAb : BddAbove A := by
          refine ⟨N, ?_⟩
          rintro n ⟨T, hTS, hTsep, rfl⟩
          have := hN.2 x r hr T (hTS.trans hS) hTsep
          exact ENat.toNat_le_of_le_natCast this
        obtain ⟨T, hTS, hTsep, hTn⟩ := Nat.sSup_mem hA0 hAb
        refine ⟨T, hTS, hTsep, fun s hs => ?_⟩
        by_contra hcon
        push Not at hcon
        have hsT : s ∉ T := fun h => by
          have := hcon s h
          simp at this
          linarith
        have hfinT : T.Finite :=
          Set.finite_of_encard_le_coe (hN.2 x r hr T (hTS.trans hS) hTsep)
        have hmem : (insert s T).ncard ∈ A := by
          refine ⟨insert s T, Set.insert_subset hs hTS, ?_, rfl⟩
          unfold distSeparated
          rw [Set.pairwise_insert]
          exact ⟨hTsep, fun b hb _ => ⟨hcon b hb, by rw [dist_comm]; exact hcon b hb⟩⟩
        have hle := le_csSup hAb hmem
        rw [Set.ncard_insert_of_notMem hsT hfinT, ← hTn] at hle
        omega
      have hTenc : T.encard ≤ N := hN.2 x r hr T (hTS.trans hS) hTsep
      have hTfin : T.Finite := Set.finite_of_encard_le_coe hTenc
      have hcover : S ⊆ ⋃ t ∈ hTfin.toFinset, (S ∩ ball t (r/2)) := by
        intro s hs
        obtain ⟨t, ht, hst⟩ := hTmax s hs
        simp only [Set.mem_iUnion, exists_prop, Set.Finite.mem_toFinset]
        exact ⟨t, ht, hs, mem_ball.mpr hst⟩
      have e : r / 2 ^ (k+1) = r/2/2^k := by
        rw [pow_succ]; field_simp
      have hpiece : ∀ t ∈ hTfin.toFinset, (S ∩ ball t (r/2)).encard ≤ ((N^k : ℕ) : ℕ∞) := by
        intro t _
        refine ih t (r/2) hr2 _ Set.inter_subset_right ?_
        have h := hsep
        unfold distSeparated at h ⊢
        rw [e] at h
        exact h.mono Set.inter_subset_left
      have hcard : (hTfin.toFinset.card : ℕ∞) ≤ N := by
        rw [← Set.Finite.encard_eq_coe_toFinset_card]; exact hTenc
      calc S.encard ≤ (⋃ t ∈ hTfin.toFinset, (S ∩ ball t (r/2))).encard :=
            Set.encard_le_encard hcover
        _ ≤ hTfin.toFinset.card * ((N^k : ℕ) : ℕ∞) := encard_biUnion_le _ _ _ hpiece
        _ ≤ (N : ℕ∞) * ((N^k : ℕ) : ℕ∞) := by gcongr
        _ = ((N^(k+1) : ℕ) : ℕ∞) := by push_cast; ring

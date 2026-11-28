import OMAStatements.S_opg_outer_reloid_of_restricted_funcoid

-- Problem: outer reloid of restricted funcoid (Open Problem Garden), as formalized.
-- Refutation: A = B = the naturals, f the identity funcoid (X [f] Y iff X meets Y), both filters
-- cofinite. The left side is the bottom filter (it contains the diagonal and the strict upper
-- triangle), while the right side is not, since the diagonal meets every cofinite rectangle.

open OMA.S_opg_outer_reloid_of_restricted_funcoid in
theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_outer_reloid_of_restricted_funcoid.main) := by
  intro H
  let f : Set ℕ → Set ℕ → Prop := fun X Y => (X ∩ Y).Nonempty
  have hf : IsFuncoid f := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro Y h; simp [f] at h
    · intro X h; simp [f] at h
    · intro X X' Y; simp only [f, Set.union_inter_distrib_right, Set.union_nonempty]
    · intro X Y Y'; simp only [f, Set.inter_union_distrib_left, Set.union_nonempty]
  have h := H ℕ ℕ f Filter.cofinite Filter.cofinite hf
  have hL : rldOut (fcdMeet f (fcdProd (Filter.cofinite : Filter ℕ) (Filter.cofinite : Filter ℕ))) = ⊥ := by
    rw [← Filter.empty_mem_iff_bot]
    have h1 : {p : ℕ × ℕ | p.1 = p.2} ∈
        rldOut (fcdMeet f (fcdProd (Filter.cofinite : Filter ℕ) (Filter.cofinite : Filter ℕ))) := by
      apply Filter.mem_generate_of_mem
      rintro X Y ⟨h, hh, hle, -, hXY⟩
      obtain ⟨a, ha⟩ := hle X Y hXY
      exact ⟨(a, a), ⟨⟨ha.1, ha.2⟩, rfl⟩⟩
    have h2 : {p : ℕ × ℕ | p.1 < p.2} ∈
        rldOut (fcdMeet f (fcdProd (Filter.cofinite : Filter ℕ) (Filter.cofinite : Filter ℕ))) := by
      apply Filter.mem_generate_of_mem
      rintro X Y ⟨h, hh, hle, hprod, hXY⟩
      have e1 : X = (X \ Y) ∪ (X ∩ Y) := (Set.diff_union_inter X Y).symm
      have e2 : Y = (Y \ X) ∪ (X ∩ Y) := by
        rw [Set.inter_comm]; exact (Set.diff_union_inter Y X).symm
      have s1 : h (X ∩ Y) Y := by
        have t : h ((X \ Y) ∪ (X ∩ Y)) Y := (congrArg (fun Z => h Z Y) e1).mp hXY
        rcases (hh.2.2.1 _ _ _).1 t with h' | h'
        · exfalso
          obtain ⟨a, ha⟩ := hle _ _ h'
          exact ha.1.2 ha.2
        · exact h'
      have s2 : h (X ∩ Y) (X ∩ Y) := by
        have t : h (X ∩ Y) ((Y \ X) ∪ (X ∩ Y)) := (congrArg (h (X ∩ Y)) e2).mp s1
        rcases (hh.2.2.2 _ _ _).1 t with h' | h'
        · exfalso
          obtain ⟨a, ha⟩ := hle _ _ h'
          exact ha.2.2 ha.1.1
        · exact h'
      have hp := hprod _ _ s2
      have hinf : (X ∩ Y).Infinite := by
        intro hfin
        apply hp.1
        rw [Filter.inf_principal_eq_bot, Filter.mem_cofinite, compl_compl]
        exact hfin
      obtain ⟨a, ha⟩ := hinf.nonempty
      obtain ⟨b, hb, hab⟩ := hinf.exists_gt a
      exact ⟨(a, b), ⟨⟨ha.1, hb.2⟩, hab⟩⟩
    have h3 := Filter.inter_mem h1 h2
    have e : {p : ℕ × ℕ | p.1 = p.2} ∩ {p : ℕ × ℕ | p.1 < p.2} = ∅ := by
      ext ⟨a, b⟩
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h; omega
    rw [e] at h3
    exact h3
  have hR : rldOut f ⊓ (Filter.cofinite : Filter ℕ) ×ˢ (Filter.cofinite : Filter ℕ) ≠ ⊥ := by
    intro hbot
    have hle : Filter.principal {p : ℕ × ℕ | p.1 = p.2} ≤ rldOut f := by
      rw [rldOut, Filter.le_generate_iff]
      intro K hK
      show K ∈ Filter.principal _
      rw [Filter.mem_principal]
      rintro ⟨a, b⟩ hab
      have hab' : a = b := hab
      subst hab'
      obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hk⟩ := hK {a} {a} ⟨a, ⟨rfl, rfl⟩⟩
      have hx' : x = a := hx
      have hy' : y = a := hy
      subst hx'; subst hy'
      exact hk
    have hb : Filter.principal {p : ℕ × ℕ | p.1 = p.2} ⊓
        (Filter.cofinite : Filter ℕ) ×ˢ (Filter.cofinite : Filter ℕ) = ⊥ :=
      le_bot_iff.1 (hbot ▸ inf_le_inf_right _ hle)
    rw [inf_comm, Filter.inf_principal_eq_bot] at hb
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.1 hb
    obtain ⟨a, ha⟩ := Filter.nonempty_of_mem (Filter.inter_mem hU hV)
    exact hUV (Set.mk_mem_prod ha.1 ha.2) rfl
  exact hR (h.symm.trans hL)

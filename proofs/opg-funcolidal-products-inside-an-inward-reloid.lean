import OMAStatements.S_opg_funcolidal_products_inside_an_inward_reloid

-- Problem: funcoidal products inside an inward reloid (Open Problem Garden), as formalized.
-- Proof: if X [f] Y fails, the complement of X x Y lies in every ultrafilter product a x b with
-- a x^FCD b below f, hence in (RLD)_in f, hence in the product filter; a rectangle U x V inside
-- that complement contradicts X meeting U and Y meeting V.

open OMA.S_opg_funcolidal_products_inside_an_inward_reloid Filter in
theorem OMA.solution : type_of% @OMA.S_opg_funcolidal_products_inside_an_inward_reloid.main := by
  intro A B δ _ 𝒜 ℬ hle X Y hXY
  by_contra hδ
  have hS : (X ×ˢ Y)ᶜ ∈ rldIn δ := by
    unfold rldIn
    simp only [Filter.mem_iSup]
    intro a b hab
    by_cases hX : X ∈ a
    · by_cases hY : Y ∈ b
      · exfalso
        apply hδ
        apply hab
        refine ⟨?_, ?_⟩
        · rw [inf_of_le_left (Filter.le_principal_iff.mpr hX)]; exact a.neBot
        · rw [inf_of_le_left (Filter.le_principal_iff.mpr hY)]; exact b.neBot
      · have hY' : Yᶜ ∈ b := Ultrafilter.compl_mem_iff_notMem.mpr hY
        refine Filter.mem_prod_iff.mpr ⟨Set.univ, Filter.univ_mem, Yᶜ, hY', ?_⟩
        rintro ⟨x, y⟩ ⟨_, hy⟩ ⟨_, hy'⟩
        exact hy hy'
    · have hX' : Xᶜ ∈ a := Ultrafilter.compl_mem_iff_notMem.mpr hX
      refine Filter.mem_prod_iff.mpr ⟨Xᶜ, hX', Set.univ, Filter.univ_mem, ?_⟩
      rintro ⟨x, y⟩ ⟨hx, _⟩ ⟨hx', _⟩
      exact hx hx'
  have hS' := hle hS
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hS'
  obtain ⟨h1, h2⟩ := hXY
  obtain ⟨x, hxU, hxX⟩ := (Filter.inf_principal_neBot_iff.mp h1) U hU
  obtain ⟨y, hyV, hyY⟩ := (Filter.inf_principal_neBot_iff.mp h2) V hV
  exact hUV (Set.mk_mem_prod hxU hyV) (Set.mk_mem_prod hxX hyY)

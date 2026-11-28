import OMAStatements.S_mo_201232
import Mathlib

-- Problem: MathOverflow 201232 (lifting chains along rank-preserving surjections of face posets).
-- Refutation: P is two disjoint edges 01, 23 and Q is the path 01, 12. Send vertices 0, 1, 2, 3
-- to 0, 0, 1, 2, the edge 01 to 01 and the edge 23 to 12. This is surjective, monotone and
-- rank-preserving, but the incidence of vertex 1 in edge 01 of Q has no lift.

open OMA.S_mo_201232 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201232.main) := by
  intro h
  have hmem : ∀ x ∈ faces ({{0,1},{2,3}} : Finset (Finset (Fin 4))),
      (if x = {0,1} then ({0,1} : Finset (Fin 3)) else x.image ![0,0,1,2]) ∈
        faces ({{0,1},{1,2}} : Finset (Finset (Fin 3))) := by decide
  have hP : PureGraph ({{0,1},{2,3}} : Finset (Finset (Fin 4))) := by
    unfold PureGraph; decide
  have hQ : PureGraph ({{0,1},{1,2}} : Finset (Finset (Fin 3))) := by
    unfold PureGraph; decide
  have hv : ({1} : Finset (Fin 3)) ∈ faces ({{0,1},{1,2}} : Finset (Finset (Fin 3))) := by decide
  have he : ({0,1} : Finset (Fin 3)) ∈ faces ({{0,1},{1,2}} : Finset (Finset (Fin 3))) := by decide
  have key := h 4 3 _ _ hP hQ
    (fun x => ⟨if x.val = {0,1} then ({0,1} : Finset (Fin 3)) else x.val.image ![0,0,1,2],
      hmem x.val x.property⟩)
    (by unfold Function.Surjective; decide +revert) (by decide +revert) (by decide +revert)
    ⟨_, hv⟩ ⟨_, he⟩ (by decide +revert) (by decide +revert) (by decide +revert)
  revert key
  decide +revert

import OMAStatements.S_arxiv_2404_04039

-- Problem: Caceres-Pelayo conjecture (arXiv 2404.04039): a connected graph is determined by its
-- order, its boundary and its boundary distance matrix.
-- Refutation: two connected graphs on 7 vertices with the same boundary and the same distances on
-- it, checked from certified distance tables; they are not isomorphic, since vertex 2 of the first
-- has three pairwise nonadjacent neighbours 0, 1, 3 and no vertex of the second does.

namespace OMA.P_arxiv_2404_04039
open OMA.S_arxiv_2404_04039 

def L1 : List (ℕ × ℕ) := [(0,2),(0,5),(0,6),(1,2),(1,4),(1,6),(2,3),(2,4),(3,4),(3,5)]
def L2 : List (ℕ × ℕ) := [(0,2),(0,5),(0,6),(1,4),(1,6),(2,3),(2,4),(2,5),(3,4),(3,5)]

def G1 : SimpleGraph (Fin 7) := SimpleGraph.fromRel (fun u v => (u.val, v.val) ∈ L1)
def G2 : SimpleGraph (Fin 7) := SimpleGraph.fromRel (fun u v => (u.val, v.val) ∈ L2)

instance : DecidableRel G1.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ((u.val, v.val) ∈ L1 ∨ (v.val, u.val) ∈ L1)))
instance : DecidableRel G2.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ((u.val, v.val) ∈ L2 ∨ (v.val, u.val) ∈ L2)))

def T1 : List (List ℕ) :=
  [[0, 2, 1, 2, 2, 1, 1], [2, 0, 1, 2, 1, 3, 1], [1, 1, 0, 1, 1, 2, 2], [2, 2, 1, 0, 1, 1, 3],
   [2, 1, 1, 1, 0, 2, 2], [1, 3, 2, 1, 2, 0, 2], [1, 1, 2, 3, 2, 2, 0]]
def T2 : List (List ℕ) :=
  [[0, 2, 1, 2, 2, 1, 1], [2, 0, 2, 2, 1, 3, 1], [1, 2, 0, 1, 1, 1, 2], [2, 2, 1, 0, 1, 1, 3],
   [2, 1, 1, 1, 0, 2, 2], [1, 3, 1, 1, 2, 0, 2], [1, 1, 2, 3, 2, 2, 0]]

def d1 (u v : Fin 7) : ℕ := (T1.getD u.val []).getD v.val 0
def d2 (u v : Fin 7) : ℕ := (T2.getD u.val []).getD v.val 0

lemma dist_eq_of_cert {n : ℕ} (G : SimpleGraph (Fin n)) (d : Fin n → Fin n → ℕ)
    (h0 : ∀ u, d u u = 0)
    (hlow : ∀ u u' v, G.Adj u u' → d u v ≤ d u' v + 1)
    (hup : ∀ u v, d u v ≠ 0 → ∃ w, G.Adj u w ∧ d w v + 1 = d u v)
    (hz : ∀ u v, d u v = 0 → u = v) :
    ∀ u v, G.Reachable u v ∧ G.dist u v = d u v := by
  have hwalk : ∀ k u v, d u v = k → ∃ p : G.Walk u v, p.length = k := by
    intro k
    induction k with
    | zero =>
      intro u v h
      obtain rfl := hz u v h
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | succ k ih =>
      intro u v h
      obtain ⟨w, hw, hd⟩ := hup u v (by omega)
      obtain ⟨p, hp⟩ := ih w v (by omega)
      exact ⟨SimpleGraph.Walk.cons hw p, by simp [hp]⟩
  have hlb : ∀ {u v} (p : G.Walk u v), d u v ≤ p.length := by
    intro u v p
    induction p with
    | nil => simp [h0]
    | @cons a b c hadj p ih =>
      have := hlow a b c hadj
      simp only [SimpleGraph.Walk.length_cons]
      omega
  intro u v
  obtain ⟨p, hp⟩ := hwalk _ u v rfl
  have hr : G.Reachable u v := ⟨p⟩
  refine ⟨hr, le_antisymm ?_ ?_⟩
  · have := SimpleGraph.dist_le p; omega
  · obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
    have := hlb q; omega

end OMA.P_arxiv_2404_04039

open OMA.S_arxiv_2404_04039 OMA.P_arxiv_2404_04039 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2404_04039.main) := by
  intro H
  have c1 := dist_eq_of_cert G1 d1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have c2 := dist_eq_of_cert G2 d2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have hd1 : ∀ u v, G1.dist u v = d1 u v := fun u v => (c1 u v).2
  have hd2 : ∀ u v, G2.dist u v = d2 u v := fun u v => (c2 u v).2
  have hconn1 : G1.Connected := ⟨fun u v => (c1 u v).1⟩
  have hconn2 : G2.Connected := ⟨fun u v => (c2 u v).1⟩
  have hB : boundarySet G1 = boundarySet G2 := by
    ext v
    simp only [boundarySet, IsBoundaryVertex, Set.mem_setOf_eq, hd1, hd2]
    revert v
    decide +kernel
  have hD : ∀ x ∈ boundarySet G1, ∀ y ∈ boundarySet G1, G1.dist x y = G2.dist x y := by
    intro x hx y hy
    simp only [boundarySet, IsBoundaryVertex, Set.mem_setOf_eq, hd1] at hx hy
    rw [hd1, hd2]
    revert x y
    decide +kernel
  obtain ⟨f⟩ := H 7 (by norm_num) G1 G2 hconn1 hconn2 hB hD
  have h2 : ∀ c x y z : Fin 7, G2.Adj c x → G2.Adj c y → G2.Adj c z → x ≠ y → x ≠ z → y ≠ z →
      G2.Adj x y ∨ G2.Adj x z ∨ G2.Adj y z := by
    set_option synthInstance.maxHeartbeats 400000 in
    set_option synthInstance.maxSize 4096 in
    decide +kernel
  have key := h2 (f 2) (f 0) (f 1) (f 3) (f.map_adj_iff.2 (by decide)) (f.map_adj_iff.2 (by decide))
    (f.map_adj_iff.2 (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
    (f.injective.ne (by decide))
  rcases key with h | h | h
  · exact absurd (f.map_adj_iff.1 h) (by decide)
  · exact absurd (f.map_adj_iff.1 h) (by decide)
  · exact absurd (f.map_adj_iff.1 h) (by decide)

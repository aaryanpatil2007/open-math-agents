import OMAStatements.S_wp_what_is_the_largest_possible_pathwidth_of_an_vertex_cubic_graph

-- Problem: largest pathwidth of an n-vertex cubic graph, as formalized (existence of a
-- maximum function).
-- Proof: the set of attained pathwidths is nonempty (Moebius-ladder type cubic graph on 2m
-- vertices) and bounded above by n (one bag with all vertices), so it has a greatest element.

namespace OMA.P_wp_pw
open OMA.S_wp_what_is_the_largest_possible_pathwidth_of_an_vertex_cubic_graph


def sN (n x : ℕ) : ℕ := if x + 1 < n then x + 1 else 0
def pN (n x : ℕ) : ℕ := if x = 0 then n - 1 else x - 1
def oN (m x : ℕ) : ℕ := if x < m then x + m else x - m

def cub (m : ℕ) : SimpleGraph (Fin (2 * m)) :=
  SimpleGraph.fromRel fun i j => j.val = sN (2 * m) i.val ∨ j.val = oN m i.val

theorem cub_adj (m : ℕ) (hm : 2 ≤ m) (i j : Fin (2 * m)) :
    (cub m).Adj i j ↔
      (j.val = sN (2 * m) i.val ∨ j.val = pN (2 * m) i.val ∨ j.val = oN m i.val) := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [cub, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff, sN, pN, oN]
  split_ifs <;> omega

theorem cub_reg (m : ℕ) (hm : 2 ≤ m) [inst : (cub m).LocallyFinite] :
    (cub m).IsRegularOfDegree 3 := by
  intro v
  have hv := v.isLt
  have hS : sN (2 * m) v.val < 2 * m := by unfold sN; split_ifs <;> omega
  have hP : pN (2 * m) v.val < 2 * m := by unfold pN; split_ifs <;> omega
  have hO : oN m v.val < 2 * m := by unfold oN; split_ifs <;> omega
  have d1 : sN (2 * m) v.val ≠ pN (2 * m) v.val := by unfold sN pN; split_ifs <;> omega
  have d2 : sN (2 * m) v.val ≠ oN m v.val := by unfold sN oN; split_ifs <;> omega
  have d3 : pN (2 * m) v.val ≠ oN m v.val := by unfold pN oN; split_ifs <;> omega
  unfold SimpleGraph.degree
  rw [Finset.card_eq_three]
  refine ⟨⟨_, hS⟩, ⟨_, hP⟩, ⟨_, hO⟩, ?_, ?_, ?_, ?_⟩
  · simpa [Fin.ext_iff] using d1
  · simpa [Fin.ext_iff] using d2
  · simpa [Fin.ext_iff] using d3
  · ext j
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
      cub_adj m hm, Fin.ext_iff]

theorem triv {n : ℕ} (G : SimpleGraph (Fin n)) : HasPathwidthAtMost G n := by
  refine ⟨0, fun _ => Finset.univ, fun v => ⟨0, Finset.mem_univ _⟩,
    fun u v _ => ⟨0, Finset.mem_univ _, Finset.mem_univ _⟩,
    fun _ _ _ v _ _ _ _ => Finset.mem_univ _, fun i => ?_⟩
  simp

end OMA.P_wp_pw

open OMA.S_wp_what_is_the_largest_possible_pathwidth_of_an_vertex_cubic_graph in
theorem OMA.solution : type_of% @OMA.S_wp_what_is_the_largest_possible_pathwidth_of_an_vertex_cubic_graph.main := by
  classical
  refine ⟨fun n => sSup {width : ℕ | IsCubicPathwidth n width}, fun n hn he => ?_⟩
  have hb : BddAbove {width : ℕ | IsCubicPathwidth n width} := by
    refine ⟨n, ?_⟩
    intro w hw
    obtain ⟨G, -, hw⟩ := hw
    exact hw.2 (OMA.P_wp_pw.triv G)
  have hne : {width : ℕ | IsCubicPathwidth n width}.Nonempty := by
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := by
      obtain ⟨m, hm⟩ := he
      exact ⟨m, by omega⟩
    have hm : 2 ≤ m := by omega
    exact ⟨sInf {w | HasPathwidthAtMost (OMA.P_wp_pw.cub m) w}, OMA.P_wp_pw.cub m, OMA.P_wp_pw.cub_reg m hm,
      Nat.sInf_mem ⟨_, OMA.P_wp_pw.triv _⟩, fun w hw => Nat.sInf_le hw⟩
  exact ⟨Nat.sSup_mem hne hb, fun w hw => le_csSup hb hw⟩

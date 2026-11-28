import OMAStatements.S_mo_120027
import Mathlib

-- Problem: MathOverflow 120027 (minimum outdegree forcing a closed walk of length m in a digraph).
-- Proof: if every outdegree exceeds n / 2, some vertex lies on closed walks of lengths 2 and 3,
-- hence of every length at least 2; so a feasible d is at most n / 2 for m >= 2 (and below n for
-- m = 1), which gives the bound. For odd m the bipartite digraph by parity of labels attains n / 2.

namespace OMA.P_mo_120027

open OMA.S_mo_120027

lemma walk_append {n : ℕ} {adj : Fin n → Fin n → Prop} {u v w : Fin n} {a b : ℕ}
    (h1 : Walk adj u v a) (h2 : Walk adj v w b) : Walk adj u w (a + b) := by
  induction h1 with
  | nil v => simpa using h2
  | step h _ ih =>
    have := Walk.step h (ih h2)
    convert this using 1
    omega

lemma closed_all {n : ℕ} {adj : Fin n → Fin n → Prop} {v : Fin n}
    (h2 : Walk adj v v 2) (h3 : Walk adj v v 3) : ∀ m, 2 ≤ m → Walk adj v v m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases h : m = 2
    · subst h; exact h2
    by_cases h' : m = 3
    · subst h'; exact h3
    have := walk_append (ih (m - 2) (by omega) (by omega)) h2
    convert this using 1
    omega

lemma inter_ne {n : ℕ} (A B : Finset (Fin n)) (h : n < A.card + B.card) :
    ∃ x, x ∈ A ∧ x ∈ B := by
  classical
  by_contra hc
  have he : A ∩ B = ∅ := by
    ext x
    simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
    intro hx
    exact hc ⟨x, hx.1, hx.2⟩
  have h1 := Finset.card_union_add_card_inter A B
  rw [he, Finset.card_empty] at h1
  have h2 : (A ∪ B).card ≤ n := by
    simpa using Finset.card_le_univ (A ∪ B)
  omega

lemma key {n d : ℕ} (hn : 0 < n) (adj : Fin n → Fin n → Prop)
    (hdeg : ∀ v, d ≤ outdegree adj v) (h : n < 2 * d) :
    ∃ v, Walk adj v v 2 ∧ Walk adj v v 3 := by
  classical
  have hout : ∀ v, d ≤ (Finset.univ.filter (adj v)).card := by
    intro v
    have := hdeg v
    unfold outdegree at this
    convert this
  have hsum : ∑ v : Fin n, (Finset.univ.filter (fun u => adj u v)).card
      = ∑ v : Fin n, (Finset.univ.filter (adj v)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have hle : ∑ _v : Fin n, d ≤ ∑ v : Fin n, (Finset.univ.filter (fun u => adj u v)).card := by
    rw [hsum]
    exact Finset.sum_le_sum (fun v _ => hout v)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨v, -, hv⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hle
  refine ⟨v, ?_, ?_⟩
  · obtain ⟨x, hx1, hx2⟩ := inter_ne _ _ (by have := hout v; omega :
      n < (Finset.univ.filter (adj v)).card + (Finset.univ.filter (fun u => adj u v)).card)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    exact Walk.step hx1 (Walk.step hx2 (Walk.nil v))
  · obtain ⟨a, ha⟩ : ∃ a, adj v a := by
      have := hout v
      have hpos : 0 < (Finset.univ.filter (adj v)).card := by omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
      exact ⟨a, by simpa using ha⟩
    obtain ⟨x, hx1, hx2⟩ := inter_ne _ _ (by have := hout a; omega :
      n < (Finset.univ.filter (adj a)).card + (Finset.univ.filter (fun u => adj u v)).card)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    exact Walk.step ha (Walk.step hx1 (Walk.step hx2 (Walk.nil v)))

lemma bound {n m d : ℕ} (hn : 0 < n) (hm : 2 ≤ m) (hf : FeasibleOutdegree n m d) :
    2 * d ≤ n := by
  obtain ⟨adj, -, hw, hdeg⟩ := hf
  by_contra hc
  obtain ⟨v, h2, h3⟩ := key hn adj hdeg (by omega)
  exact hw v (closed_all h2 h3 m hm)

lemma bound_one {n d : ℕ} (hn : 0 < n) (hf : FeasibleOutdegree n 1 d) : d < n := by
  classical
  obtain ⟨adj, hl, -, hdeg⟩ := hf
  by_contra hc
  have h0 := hdeg ⟨0, hn⟩
  have hout : d ≤ (Finset.univ.filter (adj ⟨0, hn⟩)).card := by
    unfold outdegree at h0
    convert h0
  have hle : (Finset.univ.filter (adj ⟨0, hn⟩)).card ≤ n := by
    simpa using Finset.card_le_univ (Finset.univ.filter (adj ⟨0, hn⟩))
  have heq : Finset.univ.filter (adj ⟨0, hn⟩) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp only [Fintype.card_fin]
    omega
  have : (⟨0, hn⟩ : Fin n) ∈ Finset.univ.filter (adj ⟨0, hn⟩) := by
    rw [heq]; exact Finset.mem_univ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact hl _ this

lemma parity_walk {n : ℕ} {u w : Fin n} {k : ℕ}
    (h : Walk (fun a b : Fin n => a.val % 2 ≠ b.val % 2) u w k) :
    (u.val + k) % 2 = w.val % 2 := by
  induction h with
  | nil v => simp
  | step h _ ih => omega

lemma feasible_half {n m : ℕ} (hm : Odd m) : FeasibleOutdegree n m (n / 2) := by
  classical
  refine ⟨fun a b : Fin n => a.val % 2 ≠ b.val % 2, fun v h => h rfl, ?_, ?_⟩
  · intro v h
    have := parity_walk h
    have := Nat.odd_iff.mp hm
    omega
  · intro v
    have hgoal : n / 2 ≤ (Finset.univ.filter
        (fun b : Fin n => v.val % 2 ≠ b.val % 2)).card := by
      let f : Fin (n / 2) → Fin n := fun i => ⟨2 * i.val + (v.val + 1) % 2, by
        have := i.isLt; omega⟩
      have hinj : Function.Injective f := by
        intro i j hij
        have := congrArg Fin.val hij
        simp only [f] at this
        apply Fin.ext
        omega
      have hcard : (Finset.univ.image f).card = n / 2 := by
        rw [Finset.card_image_of_injective _ hinj]
        simp
      rw [← hcard]
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
      obtain ⟨i, rfl⟩ := hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      omega
    unfold outdegree
    convert hgoal

end OMA.P_mo_120027

open OMA.S_mo_120027 OMA.P_mo_120027

theorem OMA.solution : type_of% @OMA.S_mo_120027.main := by
  refine ⟨?_, ?_⟩
  · intro n m d hn hm hf
    by_cases h1 : m = 1
    · subst h1
      have := bound_one hn hf
      simpa using this
    · have hb := bound hn (by omega) hf
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have e : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [e]
      have := Nat.mul_le_mul_left k hb
      nlinarith
  · intro n m hn hm hodd
    refine ⟨feasible_half hodd, ?_⟩
    intro d hd
    have := bound hn (by omega) hd
    omega

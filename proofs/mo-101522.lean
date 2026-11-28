import OMAStatements.S_mo_101522

-- Problem: MathOverflow 101522.
-- Refutation: m = n = 2, utilities 3 on the diagonal and 2 off it, all weights and capacities 1.
-- The global maximum is the diagonal assignment (value 6), but the first row of any rowwise
-- greedy order takes both items (value 5 for that row), so no global maximum is rowwise maximal.

namespace OMA.P_mo_101522

def U0 : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 3 else 2

end OMA.P_mo_101522

open OMA.S_mo_101522 OMA.P_mo_101522 Finset in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_101522.main) := by
  intro h
  obtain ⟨π, X, ⟨hfeas, hmax⟩, hrow⟩ := h 2 2 U0 (fun _ _ => 1) (fun _ => 1)
    ⟨fun _ _ => false, by intro j; simp [bitValue]⟩
  have h0 := (hrow 0).2 (fun _ => true) (by
    intro j
    have : (univ.filter (fun s : Fin 2 => s < 0)) = ∅ := by decide
    simp [this, bitValue])
  have hY := hmax (fun i j => decide (i = j)) (by
    intro j; fin_cases j <;> simp [Fin.sum_univ_two, bitValue])
  have f0 := hfeas 0
  have f1 := hfeas 1
  simp only [assignmentValue, rowValue, Fin.sum_univ_two, U0] at h0 hY f0 f1
  generalize π 0 = i0 at h0
  fin_cases i0 <;>
    rcases hX00 : X 0 0 <;> rcases hX01 : X 0 1 <;> rcases hX10 : X 1 0 <;>
    rcases hX11 : X 1 1 <;>
    simp [hX00, hX01, hX10, hX11, bitValue] at h0 hY f0 f1 <;> linarith

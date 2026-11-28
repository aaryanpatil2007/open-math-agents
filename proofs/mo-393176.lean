import OMAStatements.S_mo_393176

-- Problem: MathOverflow 393176 (sums of products of complex linear forms).
-- Refutation: n = 5, d = 2, where the proposed count is 2. A sum of two products of two linear
-- forms is constant along a common zero v of the four forms, but the quadratic form
-- x0^2 + ... + x4^2 is nondegenerate (rank 5 exceeds 4), so it is not such a sum.

namespace OMA.P_mo_393176
open OMA.S_mo_393176 MvPolynomial

lemma eval_linear {n : ℕ} (a v : Fin n → ℂ) : eval v (OMA.S_mo_393176.linear a) = ∑ i, a i * v i := by
  simp [OMA.S_mo_393176.linear]

end OMA.P_mo_393176

open OMA.S_mo_393176 OMA.P_mo_393176 MvPolynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393176.main) := by
  intro h
  have hc : OMA.S_mo_393176.count 5 2 = 2 := by decide
  let p : MvPolynomial (Fin 5) ℂ := ∑ i, X i * X i
  have hp : p.IsHomogeneous 2 := by
    apply IsHomogeneous.sum
    intro i _
    exact (isHomogeneous_X ℂ i).mul (isHomogeneous_X ℂ i)
  obtain ⟨a, ha⟩ := h 5 2 (by norm_num) (by norm_num) p hp
  -- linear map killing all forms
  let L : (Fin 5 → ℂ) →ₗ[ℂ] (Fin (OMA.S_mo_393176.count 5 2) × Fin 2 → ℂ) :=
    { toFun := fun v tj => ∑ i, a tj.1 tj.2 i * v i
      map_add' := by
        intro v w; funext tj; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c v; funext tj; simp [Finset.mul_sum, mul_left_comm] }
  have hlt : Module.finrank ℂ (Fin (OMA.S_mo_393176.count 5 2) × Fin 2 → ℂ) < Module.finrank ℂ (Fin 5 → ℂ) := by
    simp [hc]
  obtain ⟨v, hLv', hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hlt)
  have hLv : L v = 0 := LinearMap.mem_ker.mp hLv'
  have hkill : ∀ t j, ∑ i, a t j i * v i = 0 := fun t j => congrFun hLv (t, j)
  -- evaluate at v + w
  have key : ∀ w : Fin 5 → ℂ, eval (v + w) p = eval w p := by
    intro w
    rw [ha]
    simp only [map_sum, map_prod, eval_linear]
    refine Finset.sum_congr rfl fun t _ => Finset.prod_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hkill t j, zero_add]
  have hev : ∀ w : Fin 5 → ℂ, eval w p = ∑ i, w i * w i := by
    intro w; simp [p]
  have h0 : ∑ i, v i * v i = 0 := by
    have := key 0
    rw [hev, hev] at this
    simpa using this
  apply hv0
  funext k
  have := key (Pi.single k 1)
  rw [hev, hev] at this
  simp only [Pi.add_apply, Fin.sum_univ_five] at this h0
  have hk : v k = 0 := by
    fin_cases k <;> simp [Pi.single_apply] at this ⊢ <;> linear_combination (1/2 : ℂ) * this - (1/2 : ℂ) * h0
  simpa using hk

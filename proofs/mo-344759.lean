import OMAStatements.S_mo_344759

-- Problem: MathOverflow 344759 (global affine extension of compatible affine maps).
-- Proof: duality. Affine maps to the reals are linear functionals on homogeneous coordinates;
-- a compatible family is a functional on the copies killing the overlap span, and it extends
-- globally iff it factors through the coordinate sum on the point span.

namespace OMA.P_mo_344759
noncomputable section
open OMA.S_mo_344759

def affOf {n : ℕ} (ψ : Homogeneous n →ₗ[ℝ] ℝ) : Point n →ᵃ[ℝ] ℝ where
  toFun x := ψ (1, x)
  linear := ψ.comp (LinearMap.inr ℝ ℝ (Point n))
  map_vadd' p v := by
    simp only [vadd_eq_add, LinearMap.comp_apply, LinearMap.inr_apply]
    rw [← map_add]; congr 1; simp

def linOf {n : ℕ} (g : Point n →ᵃ[ℝ] ℝ) : Homogeneous n →ₗ[ℝ] ℝ :=
  (g 0) • LinearMap.fst ℝ ℝ (Point n) + g.linear.comp (LinearMap.snd ℝ ℝ (Point n))

lemma linOf_apply {n : ℕ} (g : Point n →ᵃ[ℝ] ℝ) (x : Point n) : linOf g (1, x) = g x := by
  have h := congrFun (AffineMap.decomp g) x
  simp only [Pi.add_apply] at h
  simp only [linOf, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
    LinearMap.comp_apply, LinearMap.snd_apply, smul_eq_mul, mul_one]
  rw [h]; ring

end
end OMA.P_mo_344759

open OMA.S_mo_344759 OMA.P_mo_344759 in
theorem OMA.solution : type_of% @OMA.S_mo_344759.main := by
  intro ι n A _
  have hcs : ∀ (i : ι) (v : Homogeneous n), coordinateSum ι n (Finsupp.single i v) = v := by
    intro i v; simp [coordinateSum]
  constructor
  · intro H w hw
    by_contra hnot
    obtain ⟨Φ, hΦw, hΦ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    have hΦ0 : ∀ v ∈ overlapSpan A, Φ v = 0 := by
      intro v hv
      have : Φ v ∈ (overlapSpan A).map Φ := Submodule.mem_map_of_mem hv
      rw [hΦ] at this
      simpa using this
    let f : ι → Point n →ᵃ[ℝ] ℝ := fun i => affOf (Φ.comp (Finsupp.lsingle i))
    have hf : ∀ i x, f i x = Φ (marked i x) := fun i x => rfl
    obtain ⟨g, hg⟩ := H f (by
      intro i j x hi hj
      rw [hf, hf, ← sub_eq_zero, ← map_sub]
      exact hΦ0 _ (Submodule.subset_span ⟨i, j, x, hi, hj, rfl⟩))
    have heq : ∀ v ∈ pointSpan A, Φ v = ((linOf g).comp (coordinateSum ι n)) v := by
      intro v hv
      have hv' : v ∈ Submodule.span ℝ {w : Copies ι n | ∃ i x, x ∈ A i ∧ w = marked i x} := hv
      refine LinearMap.eqOn_span ?_ hv'
      rintro _ ⟨i, x, hx, rfl⟩
      show Φ (marked i x) = linOf g (coordinateSum ι n (Finsupp.single i (1, x)))
      rw [hcs, linOf_apply, hg i x hx, hf]
    apply hΦw
    rw [heq w hw.1]
    have : coordinateSum ι n w = 0 := hw.2
    simp [this]
  · intro hle f hcompat
    let Φ : Copies ι n →ₗ[ℝ] ℝ := Finsupp.lsum ℝ (fun i => linOf (f i))
    have hΦm : ∀ i x, Φ (marked i x) = f i x := by
      intro i x; simp only [Φ, marked, Finsupp.lsum_single, linOf_apply]
    have hΦ0 : ∀ v ∈ overlapSpan A, Φ v = 0 := by
      intro v hv
      have : overlapSpan A ≤ LinearMap.ker Φ := by
        apply Submodule.span_le.2
        rintro _ ⟨i, j, x, hi, hj, rfl⟩
        simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hΦm]
        exact sub_eq_zero.2 (hcompat i j x hi hj)
      exact this hv
    let S : pointSpan A →ₗ[ℝ] Homogeneous n := (coordinateSum ι n).domRestrict (pointSpan A)
    let Φ' : pointSpan A →ₗ[ℝ] ℝ := Φ.domRestrict (pointSpan A)
    have hmem : Φ' ∈ (LinearMap.ker S).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro v hv
      exact hΦ0 _ (hle ⟨v.2, LinearMap.mem_ker.2 (LinearMap.mem_ker.1 hv)⟩)
    have hmem2 : Φ' ∈ LinearMap.range S.dualMap := by
      have key := LinearMap.range_dualMap_eq_dualAnnihilator_ker (K := ℝ)
        (V₁ := ↥(pointSpan A)) (V₂ := Homogeneous n) S
      exact key.ge hmem
    obtain ⟨ψ, hψ⟩ := hmem2
    refine ⟨affOf ψ, ?_⟩
    intro i x hx
    have hp : marked i x ∈ pointSpan A := Submodule.subset_span ⟨i, x, hx, rfl⟩
    have h1 : ψ (S ⟨marked i x, hp⟩) = Φ' ⟨marked i x, hp⟩ :=
      congrArg (fun L : Module.Dual ℝ (pointSpan A) => L ⟨marked i x, hp⟩) hψ
    have hS : S ⟨marked i x, hp⟩ = (1, x) := hcs i (1, x)
    show ψ (1, x) = f i x
    rw [← hΦm i x, ← hS]
    exact h1

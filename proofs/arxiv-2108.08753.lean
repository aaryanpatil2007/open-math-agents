import OMAStatements.S_arxiv_2108_08753

-- Problem: independence number of the parabola graphs (earlier version of arXiv 2108.08753).
-- Refutation (Tait-style box): for a prime p between 16 a^2 and 32 a^2 the box
-- [0, a) x [4 a^2, 8 a^2) is independent of size 4 a^3, about p^(3/2), which beats
-- C (p^2)^(1/2 + 1/8) for large a.

open OMA.S_arxiv_2108_08753 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2108_08753.main) := by
  intro h
  obtain ⟨C, hC⟩ := h (1/8) (by norm_num)
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = ⌈|C|⌉₊ + 256 := ⟨_, rfl⟩
  have hbC : C < (b:ℝ) := by
    have h1 := Nat.le_ceil |C|
    have h2 := le_abs_self C
    rw [hb]; push_cast; linarith
  have hb256 : (256:ℝ) ≤ b := by
    have h1 := Nat.cast_nonneg (α := ℝ) ⌈|C|⌉₊
    rw [hb]; push_cast; linarith
  have hb1 : 1 ≤ b := by omega
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = b ^ 4 := ⟨_, rfl⟩
  have ha1 : 1 ≤ a := by rw [ha]; exact Nat.one_le_pow _ _ hb1
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (16 * a ^ 2) (by positivity)
  have haa : a ≤ a ^ 2 := by nlinarith
  have hap : a < p := by omega
  let f : ℕ × ℕ → ZMod p × ZMod p := fun x => ((x.1 : ZMod p), (x.2 : ZMod p))
  let S : Finset (ℕ × ℕ) := Finset.range a ×ˢ Finset.Ico (4 * a ^ 2) (8 * a ^ 2)
  have hmem : ∀ x ∈ S, x.1 < a ∧ 4 * a ^ 2 ≤ x.2 ∧ x.2 < 8 * a ^ 2 := by
    intro x hx
    simpa [S, Finset.mem_product] using hx
  have hinj : Set.InjOn f S := by
    intro x hx y hy hxy
    have hx' := hmem x hx
    have hy' := hmem y hy
    have h1 : (x.1 : ZMod p) = (y.1 : ZMod p) := congrArg Prod.fst hxy
    have h2 : (x.2 : ZMod p) = (y.2 : ZMod p) := congrArg Prod.snd hxy
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1 h2
    exact Prod.ext h1 h2
  have hcard : (S.image f).card = 4 * a ^ 3 := by
    rw [Finset.card_image_of_injOn hinj]
    simp only [S, Finset.card_product, Finset.card_range, Nat.card_Ico]
    have : 8 * a ^ 2 - 4 * a ^ 2 = 4 * a ^ 2 := by omega
    rw [this]; ring
  have hind : IsParabolaIndep p (S.image f) := by
    intro u hu v hv hadj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    have hx' := hmem x hx
    have hy' := hmem y hy
    have h1 : (((x.1 + y.1) ^ 2 : ℕ) : ZMod p) = ((x.2 + y.2 : ℕ) : ZMod p) := by
      push_cast; exact hadj.2
    have hs : (x.1 + y.1) ^ 2 < (2 * a) ^ 2 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    have hs' : (2 * a) ^ 2 = 4 * a ^ 2 := by ring
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    omega
  have key := hC p hp (by omega) (S.image f) hind
  rw [hcard] at key
  have hpN : p ≤ 32 * b ^ 8 := by
    calc p ≤ 2 * (16 * a ^ 2) := hle
      _ = 32 * b ^ 8 := by rw [ha]; ring
  have hpR : (p:ℝ) ≤ 32 * (b:ℝ) ^ 8 := by exact_mod_cast hpN
  have hbpos : (0:ℝ) < b := by linarith
  have hpp : (p:ℝ) * p ≤ (2 * (b:ℝ)) ^ 16 := by
    have e1 : (32 * (b:ℝ) ^ 8) * (32 * (b:ℝ) ^ 8) = 1024 * (b:ℝ) ^ 16 := by ring
    have e2 : (2 * (b:ℝ)) ^ 16 = 65536 * (b:ℝ) ^ 16 := by ring
    have e3 : (p:ℝ) * p ≤ (32 * (b:ℝ) ^ 8) * (32 * (b:ℝ) ^ 8) :=
      mul_le_mul hpR hpR (by positivity) (by positivity)
    have e4 : (0:ℝ) ≤ (b:ℝ) ^ 16 := by positivity
    rw [e2]; linarith
  have hX0 : (0:ℝ) ≤ ((p:ℝ) * p) ^ ((1 / 2 : ℝ) + 1 / 8) := by positivity
  have hr : ((p:ℝ) * p) ^ ((1 / 2 : ℝ) + 1 / 8) ≤ 1024 * (b:ℝ) ^ 10 := by
    calc ((p:ℝ) * p) ^ ((1 / 2 : ℝ) + 1 / 8)
        ≤ ((2 * (b:ℝ)) ^ 16) ^ ((1 / 2 : ℝ) + 1 / 8) :=
          Real.rpow_le_rpow (by positivity) hpp (by norm_num)
      _ = (2 * (b:ℝ)) ^ 10 := by
          have e : ((16:ℕ):ℝ) * ((1 / 2 : ℝ) + 1 / 8) = ((10:ℕ):ℝ) := by norm_num
          rw [← Real.rpow_natCast (2 * (b:ℝ)) 16, ← Real.rpow_mul (by positivity), e,
            Real.rpow_natCast]
      _ = 1024 * (b:ℝ) ^ 10 := by ring
  have hcast : ((4 * a ^ 3 : ℕ) : ℝ) = 4 * (b:ℝ) ^ 12 := by
    rw [ha]; push_cast; ring
  rw [hcast] at key
  have hb10 : (0:ℝ) < (b:ℝ) ^ 10 := by positivity
  have hb12 : (0:ℝ) < (b:ℝ) ^ 12 := by positivity
  rcases le_or_gt C 0 with hC0 | hC0
  · have : C * ((p:ℝ) * p) ^ ((1 / 2 : ℝ) + 1 / 8) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC0 hX0
    linarith
  · have h1 : C * ((p:ℝ) * p) ^ ((1 / 2 : ℝ) + 1 / 8) ≤ C * (1024 * (b:ℝ) ^ 10) :=
      mul_le_mul_of_nonneg_left hr hC0.le
    have hb2 : 256 * C < (b:ℝ) * b := by nlinarith
    have h2 := mul_lt_mul_of_pos_right hb2 hb10
    nlinarith

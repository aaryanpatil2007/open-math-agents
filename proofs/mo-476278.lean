import OMAStatements.S_mo_476278

-- Problem: MathOverflow 476278 (standardized gap to the top point under a concave monotone map).
-- Proof: with Y = x_n - x and W = f(x_n) - f(x), concavity gives Y_i W_j <= W_i Y_j for i <= j.
-- Two Chebyshev-type double sums then give E[W] E[Y^2] <= E[Y] E[YW] and E[YW] E[W] <= E[Y] E[W^2],
-- hence E[W]^2 Var(Y) <= E[Y]^2 Var(W), which is the claimed inequality after taking square roots.

open OMA.S_mo_476278 in
theorem OMA.solution : type_of% @OMA.S_mo_476278.main := by
  intro n x hx hmono p hp hsum f hconc hfmono _hfnn hVx hVf
  obtain ⟨Y, hY⟩ : ∃ Y : Fin (n + 1) → ℝ, ∀ i, Y i = x (Fin.last n) - x i := ⟨_, fun _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Fin (n + 1) → ℝ, ∀ i, W i = f (x (Fin.last n)) - f (x i) :=
    ⟨_, fun _ => rfl⟩
  have hYnn : ∀ i, 0 ≤ Y i := fun i => by
    rw [hY]; exact sub_nonneg.2 (hmono (Fin.le_last i))
  have hWnn : ∀ i, 0 ≤ W i := fun i => by
    rw [hW]
    exact sub_nonneg.2 (hfmono (Set.mem_Ici.2 (hx i)) (Set.mem_Ici.2 (hx _))
      (hmono (Fin.le_last i)))
  have hYmono : ∀ i j, i ≤ j → Y j ≤ Y i := fun i j hij => by
    rw [hY, hY]; linarith [hmono hij]
  have hWmono : ∀ i j, i ≤ j → W j ≤ W i := fun i j hij => by
    rw [hW, hW]
    linarith [hfmono (Set.mem_Ici.2 (hx i)) (Set.mem_Ici.2 (hx j)) (hmono hij)]
  have hch : ∀ i j, i ≤ j → Y i * W j ≤ W i * Y j := by
    intro i j hij
    have hu : x i ≤ x j := hmono hij
    have hv : x j ≤ x (Fin.last n) := hmono (Fin.le_last j)
    rw [hY i, hW j, hW i, hY j]
    rcases eq_or_lt_of_le (hu.trans hv) with heq | hlt
    · have hj : x j = x (Fin.last n) := le_antisymm hv (heq ▸ hu)
      rw [hj, heq]; simp
    · have hd : 0 < x (Fin.last n) - x i := sub_pos.2 hlt
      have hc := hconc.2 (Set.mem_Ici.2 (hx i)) (Set.mem_Ici.2 (hx (Fin.last n)))
        (show 0 ≤ (x (Fin.last n) - x j) / (x (Fin.last n) - x i) from
          div_nonneg (sub_nonneg.2 hv) hd.le)
        (show 0 ≤ (x j - x i) / (x (Fin.last n) - x i) from
          div_nonneg (sub_nonneg.2 hu) hd.le)
        (by rw [← add_div, div_eq_one_iff_eq hd.ne']; ring)
      have hv' : ((x (Fin.last n) - x j) / (x (Fin.last n) - x i)) • x i +
          ((x j - x i) / (x (Fin.last n) - x i)) • x (Fin.last n) = x j := by
        simp only [smul_eq_mul]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd.ne']; ring
      rw [hv'] at hc
      simp only [smul_eq_mul] at hc
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hd] at hc
      linarith [hc]
  have ha_eq : f (x (Fin.last n)) - ∑ i, p i * f (x i) = ∑ i, p i * W i := by
    simp only [hW, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  have hb_eq : x (Fin.last n) - ∑ i, p i * x i = ∑ i, p i * Y i := by
    simp only [hY, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  obtain ⟨a, ha⟩ : ∃ a, a = ∑ i, p i * W i := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ∑ i, p i * Y i := ⟨_, rfl⟩
  obtain ⟨EY2, hEY2⟩ : ∃ t, t = ∑ i, p i * Y i ^ 2 := ⟨_, rfl⟩
  obtain ⟨EW2, hEW2⟩ : ∃ t, t = ∑ i, p i * W i ^ 2 := ⟨_, rfl⟩
  obtain ⟨EYW, hEYW⟩ : ∃ t, t = ∑ i, p i * (Y i * W i) := ⟨_, rfl⟩
  rw [← ha] at ha_eq
  rw [← hb] at hb_eq
  have ha_nn : 0 ≤ a := by
    rw [ha]; exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (hWnn i))
  have hb_nn : 0 ≤ b := by
    rw [hb]; exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (hYnn i))
  have hfi : ∀ i, f (x i) - ∑ j, p j * f (x j) = a - W i := by
    intro i; rw [← ha_eq, hW i]; ring
  have hxi : ∀ i, x i - ∑ j, p j * x j = b - Y i := by
    intro i; rw [← hb_eq, hY i]; ring
  have hVf_eq : ∑ i, p i * (f (x i) - ∑ j, p j * f (x j)) ^ 2 = EW2 - a ^ 2 := by
    simp only [hfi]
    calc ∑ i, p i * (a - W i) ^ 2
        = ∑ i, (a ^ 2 * p i - 2 * a * (p i * W i) + p i * W i ^ 2) :=
          Finset.sum_congr rfl (fun i _ => by ring)
      _ = a ^ 2 * ∑ i, p i - 2 * a * ∑ i, p i * W i + ∑ i, p i * W i ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = EW2 - a ^ 2 := by rw [hsum, ← ha, ← hEW2]; ring
  have hVx_eq : ∑ i, p i * (x i - ∑ j, p j * x j) ^ 2 = EY2 - b ^ 2 := by
    simp only [hxi]
    calc ∑ i, p i * (b - Y i) ^ 2
        = ∑ i, (b ^ 2 * p i - 2 * b * (p i * Y i) + p i * Y i ^ 2) :=
          Finset.sum_congr rfl (fun i _ => by ring)
      _ = b ^ 2 * ∑ i, p i - 2 * b * ∑ i, p i * Y i + ∑ i, p i * Y i ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = EY2 - b ^ 2 := by rw [hsum, ← hb, ← hEY2]; ring
  rw [hVf_eq] at hVf
  rw [hVx_eq] at hVx
  rw [ha_eq, hb_eq, hVf_eq, hVx_eq]
  have hmul : ∀ F G : Fin (n + 1) → ℝ, (∑ i, F i) * (∑ j, G j) = ∑ i, ∑ j, F i * G j :=
    fun F G => Finset.sum_mul_sum _ _ _ _
  have hA : a * EY2 ≤ b * EYW := by
    have h0 : 0 ≤ ∑ i, ∑ j, p i * p j * ((Y i * W j - W i * Y j) * (Y j - Y i)) := by
      refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
        mul_nonneg (mul_nonneg (hp i) (hp j)) ?_))
      rcases le_total i j with hij | hji
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hch i j hij])
          (by linarith [hYmono i j hij])
      · exact mul_nonneg (by linarith [hch j i hji]) (by linarith [hYmono j i hji])
    have h1 : ∑ i, ∑ j, p i * p j * ((Y i * W j - W i * Y j) * (Y j - Y i)) =
        2 * (b * EYW - a * EY2) := by
      rw [hb, hEYW, ha, hEY2]
      have e : 2 * ((∑ i, p i * Y i) * (∑ i, p i * (Y i * W i)) -
          (∑ i, p i * W i) * (∑ i, p i * Y i ^ 2)) =
          (∑ i, p i * Y i) * (∑ j, p j * (Y j * W j)) +
          (∑ i, p i * (Y i * W i)) * (∑ j, p j * Y j) -
          (∑ i, p i * W i) * (∑ j, p j * Y j ^ 2) -
          (∑ i, p i * Y i ^ 2) * (∑ j, p j * W j) := by ring
      rw [e]
      simp only [hmul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    linarith
  have hB : EYW * a ≤ b * EW2 := by
    have h0 : 0 ≤ ∑ i, ∑ j, p i * p j * ((Y i * W j - Y j * W i) * (W j - W i)) := by
      refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
        mul_nonneg (mul_nonneg (hp i) (hp j)) ?_))
      rcases le_total i j with hij | hji
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hch i j hij])
          (by linarith [hWmono i j hij])
      · exact mul_nonneg (by linarith [hch j i hji]) (by linarith [hWmono j i hji])
    have h1 : ∑ i, ∑ j, p i * p j * ((Y i * W j - Y j * W i) * (W j - W i)) =
        2 * (b * EW2 - EYW * a) := by
      rw [hb, hEYW, ha, hEW2]
      have e : 2 * ((∑ i, p i * Y i) * (∑ i, p i * W i ^ 2) -
          (∑ i, p i * (Y i * W i)) * (∑ i, p i * W i)) =
          (∑ i, p i * Y i) * (∑ j, p j * W j ^ 2) +
          (∑ i, p i * W i ^ 2) * (∑ j, p j * Y j) -
          (∑ i, p i * (Y i * W i)) * (∑ j, p j * W j) -
          (∑ i, p i * W i) * (∑ j, p j * (Y j * W j)) := by ring
      rw [e]
      simp only [hmul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    linarith
  have key : a ^ 2 * (EY2 - b ^ 2) ≤ b ^ 2 * (EW2 - a ^ 2) := by
    have h1 : a * (a * EY2) ≤ a * (b * EYW) := mul_le_mul_of_nonneg_left hA ha_nn
    have h2 : b * (EYW * a) ≤ b * (b * EW2) := mul_le_mul_of_nonneg_left hB hb_nn
    nlinarith [h1, h2]
  rw [div_le_div_iff₀ (Real.sqrt_pos.2 hVf) (Real.sqrt_pos.2 hVx)]
  by_contra hlt
  push_neg at hlt
  have h3 := mul_self_lt_mul_self (mul_nonneg hb_nn (Real.sqrt_nonneg _)) hlt
  have e1 : a * Real.sqrt (EY2 - b ^ 2) * (a * Real.sqrt (EY2 - b ^ 2)) =
      a ^ 2 * (EY2 - b ^ 2) := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt hVx.le]; ring
  have e2 : b * Real.sqrt (EW2 - a ^ 2) * (b * Real.sqrt (EW2 - a ^ 2)) =
      b ^ 2 * (EW2 - a ^ 2) := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt hVf.le]; ring
  linarith

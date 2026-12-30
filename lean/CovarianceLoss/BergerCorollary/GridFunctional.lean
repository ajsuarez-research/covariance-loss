import CovarianceLoss.BergerCorollary.PowerBounds















namespace CovarianceLoss.BergerCorollary

open MeasureTheory Finset SpectralCollapse

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {Λ : H →L[ℝ] H} {w : ℝ → H} {q : ℕ}

 
noncomputable def bergerFunctional {Ω : Type*} (Λ : H →L[ℝ] H) (W : ℝ → Ω → H) (ω : Ω) : H :=
  W 1 ω - Λ (∫ s in Set.Ioo (0 : ℝ) 1, algPow (Λ - 1) s (W s ω))

 
noncomputable def heldPath (q : ℕ) (w : ℝ → H) (s : ℝ) : H :=
  if ⌊((q : ℝ) + 1) * s⌋₊ = 0 then 0 else w (⌊((q : ℝ) + 1) * s⌋₊ / (q + 1))

 
noncomputable def gridFunctional (Λ : H →L[ℝ] H) (q : ℕ) (w : ℝ → H) : H :=
  w 1 - ∑ j ∈ range q, (algPow Λ (((j + 1 : ℕ) + 1 : ℝ) / (q + 1)) -
    algPow Λ ((j + 1 : ℕ) / (q + 1))) (w ((j + 1 : ℕ) / (q + 1)))

omit [NormedSpace ℝ H] in
theorem heldPath_of_mem {k : ℕ} {s : ℝ}
    (hs : s ∈ Set.Ioo ((k : ℝ) / (q + 1)) (((k : ℝ) + 1) / (q + 1))) :
    heldPath q w s = if k = 0 then 0 else w (k / (q + 1)) := by
  have hq : (0 : ℝ) < q + 1 := by positivity
  have h1 := (div_lt_iff₀ hq).1 hs.1
  have h2 := (lt_div_iff₀ hq).1 hs.2
  have h3 : ⌊((q : ℝ) + 1) * s⌋₊ = k := by
    rw [mul_comm]
    exact (Nat.floor_eq_iff (k.cast_nonneg.trans h1.le)).2 ⟨h1.le, h2⟩
  rw [heldPath, h3]

variable [CompleteSpace H]

 
theorem apply_integral_algPow (Λ : H →L[ℝ] H) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (v : H) :
    IntervalIntegrable (fun s => algPow (Λ - 1) s v) volume x y ∧
      Λ (∫ s in x..y, algPow (Λ - 1) s v) = (algPow Λ y - algPow Λ x) v := by
  have hpos (s : ℝ) (hs : s ∈ Set.uIcc x y) : 0 < s := by
    rw [Set.uIcc_of_le hxy] at hs
    exact hx.trans_le hs.1
  have hc : ContinuousOn (fun s => algPow (Λ - 1) s v) (Set.uIcc x y) :=
    (ContinuousLinearMap.apply ℝ H v).continuous.comp_continuousOn
      ((continuousOn_algPow (Λ - 1)).mono hpos)
  have hd (s : ℝ) (hs : s ∈ Set.uIcc x y) :
      HasDerivAt (fun s => algPow Λ s v) (Λ (algPow (Λ - 1) s v)) s :=
    (ContinuousLinearMap.apply ℝ H v).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_algPow Λ (hpos s hs))
  refine ⟨hc.intervalIntegrable, ?_⟩
  rw [← Λ.intervalIntegral_comp_comm hc.intervalIntegrable,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Λ.continuous.comp_continuousOn hc).intervalIntegrable]
  rfl

 
theorem apply_integral_heldPath_cell (Λ : H →L[ℝ] H) (w : ℝ → H) (q k : ℕ) :
    IntervalIntegrable (fun s => algPow (Λ - 1) s (heldPath q w s)) volume
        ((k : ℝ) / (q + 1)) (((k : ℝ) + 1) / (q + 1)) ∧
      Λ (∫ s in ((k : ℝ) / (q + 1))..(((k : ℝ) + 1) / (q + 1)),
          algPow (Λ - 1) s (heldPath q w s)) =
        if k = 0 then 0 else
          (algPow Λ (((k : ℝ) + 1) / (q + 1)) - algPow Λ (k / (q + 1))) (w (k / (q + 1))) := by
  have hq : (0 : ℝ) < q + 1 := by positivity
  have hle : (k : ℝ) / (q + 1) ≤ ((k : ℝ) + 1) / (q + 1) := by gcongr; linarith
  have h1 : ∀ᵐ s ∂volume, s ∈ Set.uIoc ((k : ℝ) / (q + 1)) (((k : ℝ) + 1) / (q + 1)) →
      algPow (Λ - 1) s (if k = 0 then 0 else w (k / (q + 1))) =
        algPow (Λ - 1) s (heldPath q w s) := by
    have h2 : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ ((k : ℝ) + 1) / (q + 1) := by
      rw [ae_iff]
      simp
    filter_upwards [h2] with s hs hmem
    rw [Set.uIoc_of_le hle] at hmem
    rw [heldPath_of_mem ⟨hmem.1, lt_of_le_of_ne hmem.2 hs⟩]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [ite_true, map_zero] at h1 ⊢
    refine ⟨(intervalIntegrable_const (c := (0 : H))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).2 h1), ?_⟩
    rw [← intervalIntegral.integral_congr_ae h1]
    simp
  · have hx : 0 < (k : ℝ) / (q + 1) := div_pos (by exact_mod_cast hk) hq
    simp only [hk.ne', ite_false] at h1 ⊢
    obtain ⟨h3, h4⟩ := apply_integral_algPow Λ hx hle (w (k / (q + 1)))
    refine ⟨h3.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 h1), ?_⟩
    rw [← intervalIntegral.integral_congr_ae h1, h4]

 
theorem gridFunctional_eq (Λ : H →L[ℝ] H) (q : ℕ) (w : ℝ → H) :
    IntegrableOn (fun s => algPow (Λ - 1) s (heldPath q w s)) (Set.Ioo 0 1) ∧
      gridFunctional Λ q w =
        w 1 - Λ (∫ s in Set.Ioo (0 : ℝ) 1, algPow (Λ - 1) s (heldPath q w s)) := by
  have hq : (0 : ℝ) < q + 1 := by positivity
  set a : ℕ → ℝ := fun k => (k : ℝ) / (q + 1) with ha
  have ha1 (k : ℕ) : a (k + 1) = ((k : ℝ) + 1) / (q + 1) := by
    rw [ha]
    push_cast
    rfl
  have hi (k : ℕ) (_ : k < q + 1) : IntervalIntegrable
      (fun s => algPow (Λ - 1) s (heldPath q w s)) volume (a k) (a (k + 1)) := by
    rw [ha1]
    exact (apply_integral_heldPath_cell Λ w q k).1
  have h0 : a 0 = 0 := by simp [ha]
  have hend : a (q + 1) = 1 := by
    rw [ha1]
    exact div_self hq.ne'
  have h1 := IntervalIntegrable.trans_iterate hi
  have h2 := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [h0, hend] at h1 h2
  have h3 : IntegrableOn (fun s => algPow (Λ - 1) s (heldPath q w s)) (Set.Ioo 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 h1).mono_set
      Set.Ioo_subset_Ioc_self
  refine ⟨h3, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, ← h2, map_sum,
    sum_range_succ', gridFunctional]
  congr 1
  have h4 : Λ (∫ s in a 0..a (0 + 1), algPow (Λ - 1) s (heldPath q w s)) = 0 := by
    rw [ha1]
    exact (apply_integral_heldPath_cell Λ w q 0).2
  rw [h4, add_zero]
  refine sum_congr rfl fun j _ => ?_
  have h5 := (apply_integral_heldPath_cell Λ w q (j + 1)).2
  rw [ite_eq_right (Nat.succ_ne_zero j)] at h5
  rw [ha1 (j + 1)]
  exact h5.symm

end CovarianceLoss.BergerCorollary

import CovarianceLoss.Intervention.CellNumbers









namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Finset RatPoly

 

theorem abs_oneInt_sub_mass_le {l r : ℤ} (hl : l.natAbs ≤ 48) (hr : r.natAbs ≤ 48) :
    |oneInt ((r : ℝ) / 8) - oneInt ((l : ℝ) / 8) - (massEntry l r : ℚ)| ≤ 4 / 10 ^ 12 := by
  have h1 := abs_le.1 (abs_oneInt_sub_entry_le hl)
  have h2 := abs_le.1 (abs_oneInt_sub_entry_le hr)
  rw [massEntry, Rat.cast_sub, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem abs_sinInt_sub_sin_le {l r : ℤ} (hl : l.natAbs ≤ 48) (hr : r.natAbs ≤ 48) :
    |sinInt ((r : ℝ) / 8) - sinInt ((l : ℝ) / 8) - (sinEntry l r : ℚ)| ≤ 4 / 10 ^ 12 := by
  have h1 := abs_le.1 (abs_sinInt_sub_entry_le hl)
  have h2 := abs_le.1 (abs_sinInt_sub_entry_le hr)
  rw [sinEntry, Rat.cast_sub, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem abs_cosInt_sub_cos_le {l r : ℤ} (hl : l.natAbs ≤ 48) (hr : r.natAbs ≤ 48) :
    |cosInt ((r : ℝ) / 8) - cosInt ((l : ℝ) / 8) - (cosEntry l r : ℚ)| ≤ 4 / 10 ^ 12 := by
  have h1 := abs_le.1 (abs_cosInt_sub_entry_le hl)
  have h2 := abs_le.1 (abs_cosInt_sub_entry_le hr)
  rw [cosEntry, Rat.cast_sub, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem abs_mul_sub_mul_le {c c₀ v v₀ : ℝ} (hc : |c| ≤ 1) (hc₀ : |c - c₀| ≤ 1 / 10 ^ 12)
    (hv : |v - v₀| ≤ 4 / 10 ^ 12) (hv₀ : |v₀| ≤ 1) : |c * v - c₀ * v₀| ≤ 5 / 10 ^ 12 := by
  have h1 : c * v - c₀ * v₀ = c * (v - v₀) + (c - c₀) * v₀ := by ring
  rw [h1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h2 := mul_le_mul hc hv (abs_nonneg _) zero_le_one
  have h3 := mul_le_mul hc₀ hv₀ (abs_nonneg _) (by positivity)
  linarith

 
noncomputable def shiftInt (l r : ℤ) : ℝ :=
  Real.cos (1 / 2) * (sinInt ((r : ℝ) / 8 - 1 / 2) - sinInt ((l : ℝ) / 8 - 1 / 2)) +
    Real.sin (1 / 2) * (cosInt ((r : ℝ) / 8 - 1 / 2) - cosInt ((l : ℝ) / 8 - 1 / 2))

theorem eighth_sub_half (l : ℤ) : (l : ℝ) / 8 - 1 / 2 = ((l - 4 : ℤ) : ℝ) / 8 := by
  push_cast
  ring

theorem abs_shiftInt_sub_le {l r : ℤ} (hl : (l - 4).natAbs ≤ 48) (hr : (r - 4).natAbs ≤ 48)
    (hs : |sinEntry (l - 4) (r - 4)| ≤ 1) (hc : |cosEntry (l - 4) (r - 4)| ≤ 1) :
    |shiftInt l r - (shiftEntry l r : ℚ)| ≤ 1 / 10 ^ 11 := by
  have hs' : |((sinEntry (l - 4) (r - 4) : ℚ) : ℝ)| ≤ 1 := by exact_mod_cast hs
  have hc' : |((cosEntry (l - 4) (r - 4) : ℚ) : ℝ)| ≤ 1 := by exact_mod_cast hc
  have h1 := abs_mul_sub_mul_le (Real.abs_cos_le_one _) abs_cos_half_sub_le
    (abs_sinInt_sub_sin_le hl hr) hs'
  have h2 := abs_mul_sub_mul_le (Real.abs_sin_le_one _) abs_sin_half_sub_le
    (abs_cosInt_sub_cos_le hl hr) hc'
  rw [shiftInt, eighth_sub_half, eighth_sub_half, shiftEntry]
  push_cast at h1 h2 ⊢
  have h3 := abs_le.1 h1
  have h4 := abs_le.1 h2
  rw [abs_le]
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

 

section Level

variable {j u N : ℕ}

theorem volume_ac_gaussian : volume ≪ gaussianReal 0 1 :=
  gaussianReal_absolutelyContinuous' 0 one_ne_zero

 
noncomputable def smoothedSin (j : ℕ) (y : ℝ) : ℝ :=
  ∫ z, Real.sin z ∂(cellKernel (gaussianReal 0 1) (chargesCells_dyadicIndex volume_ac_gaussian j) y)

theorem measurable_smoothedSin (j : ℕ) : Measurable (smoothedSin j) :=
  (Real.continuous_sin.measurable.stronglyMeasurable.integral_kernel
    (κ := cellKernel (gaussianReal 0 1) (chargesCells_dyadicIndex volume_ac_gaussian j))).measurable

theorem abs_smoothedSin_le (j : ℕ) (y : ℝ) : |smoothedSin j y| ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := cellKernel (gaussianReal 0 1)
    (chargesCells_dyadicIndex volume_ac_gaussian j) y) (f := Real.sin) (C := 1)
    (ae_of_all _ Real.abs_sin_le_one)
  rwa [probReal_univ, mul_one] at h

theorem inv_two_pow_eq (hu : u * 2 ^ j = 8) : ((2 : ℝ) ^ j)⁻¹ = u / 8 := by
  have h : (u : ℝ) * 2 ^ j = 8 := by exact_mod_cast hu
  rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff, mul_comm, h]
  rintro h0
  rw [h0, zero_mul] at h
  norm_num at h

 
theorem cell_eq_Ico (hu : u * 2 ^ j = 8) (i : ℕ) :
    dyadicIndex j ⁻¹' {(-(5 * 2 ^ j) : ℤ) + (i : ℤ)} =
      Set.Ico ((leftEnd u i : ℝ) / 8) (((leftEnd u i + u : ℤ) : ℝ) / 8) := by
  have h : (u : ℝ) * 2 ^ j = 8 := by exact_mod_cast hu
  rw [preimage_dyadicIndex, inv_two_pow_eq hu, leftEnd]
  congr 1 <;> push_cast <;> linear_combination (-5 / 8 : ℝ) * h

theorem iUnion_cells_eq (hu : u * 2 ^ j = 8) (hN : N * u = 88) :
    ⋃ i ∈ range N, dyadicIndex j ⁻¹' {(-(5 * 2 ^ j) : ℤ) + (i : ℤ)} = Set.Ico (-5 : ℝ) 6 := by
  have h : (u : ℝ) * 2 ^ j = 8 := by exact_mod_cast hu
  have h2 : (N : ℝ) * u = 88 := by exact_mod_cast hN
  rw [biUnion_cells, inv_two_pow_eq hu]
  congr 1 <;> push_cast
  · linear_combination (-5 / 8 : ℝ) * h
  · linear_combination (-5 / 8 : ℝ) * h + (1 / 8 : ℝ) * h2

 
theorem cell_integrals (hu : u * 2 ^ j = 8) {i : ℕ}
    (hc : cellOk (leftEnd u i) (leftEnd u i + u) = true) :
    |∫ x in dyadicIndex j ⁻¹' {(-(5 * 2 ^ j) : ℤ) + (i : ℤ)}, (smoothedSin j x - Real.sin x)
        ∂(gaussianReal (1 / 2) 1) - normalConst * (driftEntry u i : ℚ)| ≤
          normalConst * (11 / 10 ^ 10) ∧
    |∫ x in dyadicIndex j ⁻¹' {(-(5 * 2 ^ j) : ℤ) + (i : ℤ)}, smoothedSin j x ^ 2
        ∂(gaussianReal (1 / 2) 1) - normalConst * (squareEntry u i : ℚ)| ≤
          normalConst * (11 / 10 ^ 10) ∧
    |∫ x in dyadicIndex j ⁻¹' {(-(5 * 2 ^ j) : ℤ) + (i : ℤ)}, smoothedSin j x * Real.sin x
        ∂(gaussianReal (1 / 2) 1) - normalConst * (crossEntry u i : ℚ)| ≤
          normalConst * (11 / 10 ^ 10) := by
  set k : ℤ := -(5 * 2 ^ j) + i with hk
  set l := leftEnd u i with hl
  set r := l + (u : ℤ) with hr
  set A := dyadicIndex j ⁻¹' {k} with hA
  set κ := cellAverage (gaussianReal 0 1) Real.sin j k with hκ
  have hAI : A = Set.Ico ((l : ℝ) / 8) ((r : ℝ) / 8) := cell_eq_Ico hu i
  obtain ⟨hlr, h1, h2, h3, h4, hm, hp0, hpm, htm, hs1, hc1⟩ := of_decide_eq_true hc
  have hlr' : (l : ℝ) / 8 ≤ (r : ℝ) / 8 := by
    have : (l : ℝ) < r := by exact_mod_cast hlr
    linarith
  have hs0 := normalConst_pos
  set M := oneInt ((r : ℝ) / 8) - oneInt ((l : ℝ) / 8) with hM
  set S := sinInt ((r : ℝ) / 8) - sinInt ((l : ℝ) / 8) with hS
  set Pm := oneInt ((r : ℝ) / 8 - 1 / 2) - oneInt ((l : ℝ) / 8 - 1 / 2) with hPm
  have hm' : (1 : ℝ) / 10 ^ 10 ≤ (massEntry l r : ℚ) := by
    have h : (((1 : ℚ) / 10 ^ 10 : ℚ) : ℝ) ≤ (massEntry l r : ℚ) := by exact_mod_cast hm
    push_cast at h
    exact h
  have heM : |M - (massEntry l r : ℚ)| ≤ 1 / 10 ^ 11 :=
    (abs_oneInt_sub_mass_le h1 h2).trans (by norm_num)
  have heS : |S - (sinEntry l r : ℚ)| ≤ 1 / 10 ^ 11 :=
    (abs_sinInt_sub_sin_le h1 h2).trans (by norm_num)
  have heP : |Pm - (massEntry (l - 4) (r - 4) : ℚ)| ≤ 1 / 10 ^ 11 := by
    rw [hPm, eighth_sub_half, eighth_sub_half]
    exact (abs_oneInt_sub_mass_le h3 h4).trans (by norm_num)
  have heT := abs_shiftInt_sub_le h3 h4 hs1 hc1
  have hM0 : 0 < M := by
    have h5 := (abs_le.1 heM).1
    norm_num at h5 hm' ⊢
    linarith
  have hQA : (gaussianReal 0 1).real A = normalConst * M := by
    rw [hAI, setIntegral_one_gaussian 0 hlr', sub_zero, sub_zero]
  have hQS : ∫ x in A, Real.sin x ∂(gaussianReal 0 1) = normalConst * S := by
    rw [hAI, setIntegral_sin_gaussian hlr']
  have hκS : κ * M = S := by
    rw [hκ, cellAverage, ← hA, hQA, hQS, mul_div_mul_left _ _ hs0.ne', div_mul_cancel₀ _ hM0.ne']
  have hκ1 : |κ| ≤ 1 := by
    have h5 := norm_setIntegral_le_of_norm_le_const (μ := gaussianReal 0 1) (s := A)
      (f := Real.sin) (C := 1) (measure_lt_top _ _) fun x _ => Real.abs_sin_le_one x
    rw [one_mul, Real.norm_eq_abs] at h5
    rw [hκ, cellAverage, abs_div, ← hA, abs_of_nonneg measureReal_nonneg]
    exact div_le_one_of_le₀ h5 measureReal_nonneg
  have hPA : (gaussianReal (1 / 2) 1).real A = normalConst * Pm := by
    rw [hAI, setIntegral_one_gaussian (1 / 2) hlr']
  have hPS : ∫ x in A, Real.sin x ∂(gaussianReal (1 / 2) 1) = normalConst * shiftInt l r := by
    rw [hAI, setIntegral_sin_gaussian_half hlr', shiftInt]
  have hkey := cell_errors hκS hκ1 heM heS heP heT (by positivity)
    (by norm_num at hm' ⊢; linarith) (by exact_mod_cast hp0) (by exact_mod_cast hpm)
    (by exact_mod_cast htm)
  have hsin : IntegrableOn Real.sin A (gaussianReal (1 / 2) 1) :=
    (Integrable.of_bound Real.continuous_sin.aestronglyMeasurable 1
      (ae_of_all _ Real.abs_sin_le_one)).integrableOn
  have hsm : IntegrableOn (smoothedSin j) A (gaussianReal (1 / 2) 1) :=
    (Integrable.of_bound (measurable_smoothedSin j).aestronglyMeasurable 1
      (ae_of_all _ (abs_smoothedSin_le j))).integrableOn
  have hi1 : ∫ x in A, smoothedSin j x ∂(gaussianReal (1 / 2) 1) = κ * (normalConst * Pm) := by
    have h5 := setIntegral_cell_mul (P := gaussianReal (1 / 2) 1) (f := Real.sin)
      (chargesCells_dyadicIndex volume_ac_gaussian j) (fun v => v) (fun _ => 1) k
    simp only [mul_one, setIntegral_const, smul_eq_mul] at h5
    rw [← hPA]
    exact h5
  have hi2 : ∫ x in A, smoothedSin j x ^ 2 ∂(gaussianReal (1 / 2) 1) =
      κ ^ 2 * (normalConst * Pm) := by
    have h5 := setIntegral_cell_mul (P := gaussianReal (1 / 2) 1) (f := Real.sin)
      (chargesCells_dyadicIndex volume_ac_gaussian j) (fun v => v ^ 2) (fun _ => 1) k
    simp only [mul_one, setIntegral_const, smul_eq_mul] at h5
    rw [← hPA]
    exact h5
  have hi3 : ∫ x in A, smoothedSin j x * Real.sin x ∂(gaussianReal (1 / 2) 1) =
      κ * (normalConst * shiftInt l r) := by
    rw [← hPS]
    exact setIntegral_cell_mul (P := gaussianReal (1 / 2) 1) (f := Real.sin)
      (chargesCells_dyadicIndex volume_ac_gaussian j) (fun v => v) Real.sin k
  have habs {v w : ℝ} (h : |v - w| ≤ 110 * (1 / 10 ^ 11)) :
      |normalConst * v - normalConst * w| ≤ normalConst * (11 / 10 ^ 10) := by
    rw [← mul_sub, abs_mul, abs_of_pos hs0]
    refine mul_le_mul_of_nonneg_left (h.trans (by norm_num)) hs0.le
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_sub hsm hsin, hi1, hPS]
    have h5 := habs hkey.1
    rw [driftEntry]
    push_cast
    convert h5 using 2
    ring
  · rw [hi2]
    have h5 := habs hkey.2.1
    rw [squareEntry]
    push_cast
    convert h5 using 2
    ring
  · rw [hi3]
    have h5 := habs hkey.2.2
    rw [crossEntry]
    push_cast
    convert h5 using 2
    ring

end Level

 

 
theorem measureReal_compl_range_le :
    (gaussianReal (1 / 2) 1).real (Set.Ico (-5 : ℝ) 6)ᶜ ≤ 4 / 10 ^ 8 := by
  have h1 := abs_oneInt_sub_mass_le (l := -44) (r := 44) (by decide) (by decide)
  have h2 : ((2.50662817943 : ℚ) : ℝ) ≤ (massEntry (-44) 44 : ℚ) := by
    have h : (2.50662817943 : ℚ) ≤ massEntry (-44) 44 := by decide +kernel
    exact_mod_cast h
  have h3 : (gaussianReal (1 / 2) 1).real (Set.Ico (-5 : ℝ) 6) =
      normalConst * (oneInt (((44 : ℤ) : ℝ) / 8) - oneInt (((-44 : ℤ) : ℝ) / 8)) := by
    rw [setIntegral_one_gaussian (1 / 2) (by norm_num)]
    norm_num
  rw [probReal_compl_eq_one_sub measurableSet_Ico, h3]
  have h4 := (abs_le.1 h1).1
  have h5 := normalConst_bounds.1
  have h6 : (2.506628179425 : ℝ) ≤ oneInt (((44 : ℤ) : ℝ) / 8) - oneInt (((-44 : ℤ) : ℝ) / 8) := by
    norm_num at h2 h4 ⊢
    linarith
  have h7 := mul_le_mul h5.le h6 (by norm_num) normalConst_pos.le
  norm_num at h7 ⊢
  linarith

theorem abs_integral_sub_setIntegral_le {P : Measure ℝ} [IsProbabilityMeasure P] {G : ℝ → ℝ}
    (hG : Integrable G P) {C : ℝ} (hC : ∀ x, |G x| ≤ C) {s : Set ℝ} (hs : MeasurableSet s) :
    |∫ x, G x ∂P - ∫ x in s, G x ∂P| ≤ C * P.real sᶜ := by
  have h1 := integral_add_compl hs hG
  have h2 := norm_setIntegral_le_of_norm_le_const (μ := P) (s := sᶜ) (f := G) (C := C)
    (measure_lt_top _ _) fun x _ => hC x
  rw [← h1, add_sub_cancel_left]
  exact h2

 
theorem abs_integral_sub_sum_le {j u N : ℕ} (hu : u * 2 ^ j = 8) (hN : N * u = 88) {G : ℝ → ℝ}
    (hGm : Measurable G) (hG : ∀ x, |G x| ≤ 2) {e : ℕ → ℚ} {b : ℚ}
    (he : ∀ i < N, |∫ x in dyadicIndex j ⁻¹' {(-(5 * 2 ^ j) : ℤ) + (i : ℤ)}, G x
      ∂(gaussianReal (1 / 2) 1) - normalConst * (e i : ℚ)| ≤ normalConst * (11 / 10 ^ 10))
    (hb : |sumTo e N - b| ≤ 1 / 10 ^ 11) :
    |∫ x, G x ∂(gaussianReal (1 / 2) 1) - normalConst * b| ≤ 13 / 10 ^ 8 := by
  have hGi : Integrable G (gaussianReal (1 / 2) 1) :=
    Integrable.of_bound hGm.aestronglyMeasurable 2 (ae_of_all _ hG)
  have h1 := abs_integral_sub_setIntegral_le hGi hG (measurableSet_Ico (a := (-5 : ℝ)) (b := 6))
  have h2 : ∫ x in Set.Ico (-5 : ℝ) 6, G x ∂(gaussianReal (1 / 2) 1) =
      ∑ i ∈ range N, ∫ x in dyadicIndex j ⁻¹' {(-(5 * 2 ^ j) : ℤ) + (i : ℤ)}, G x
        ∂(gaussianReal (1 / 2) 1) := by
    rw [← iUnion_cells_eq hu hN]
    exact setIntegral_biUnion_cells hGi j (-(5 * 2 ^ j)) N
  have hN88 : (N : ℝ) ≤ 88 := by
    have h3 : N ≤ 88 := Nat.le_of_dvd (by norm_num) ⟨u, hN.symm⟩
    exact_mod_cast h3
  have hs := normalConst_bounds
  have hs0 := normalConst_pos
  have h3 : |∑ i ∈ range N, ∫ x in dyadicIndex j ⁻¹' {(-(5 * 2 ^ j) : ℤ) + (i : ℤ)}, G x
      ∂(gaussianReal (1 / 2) 1) - normalConst * (sumTo e N : ℚ)| ≤
        88 * (normalConst * (11 / 10 ^ 10)) := by
    rw [cast_sumTo, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi => he i (mem_range.1 hi)).trans ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hN88 (by positivity)
  have h4 : |normalConst * (sumTo e N : ℚ) - normalConst * b| ≤
      normalConst * (1 / 10 ^ 11) := by
    rw [← mul_sub, abs_mul, abs_of_pos hs0]
    refine mul_le_mul_of_nonneg_left ?_ hs0.le
    have h5 : ((|sumTo e N - b| : ℚ) : ℝ) ≤ ((1 / 10 ^ 11 : ℚ) : ℝ) := by exact_mod_cast hb
    push_cast at h5
    exact h5
  have h5 := measureReal_compl_range_le
  rw [h2] at h1
  have h6 := abs_le.1 h1
  have h7 := abs_le.1 h3
  have h8 := abs_le.1 h4
  rw [abs_le]
  norm_num at h5 h6 h7 h8 hs ⊢
  constructor <;> linarith [h6.1, h6.2, h7.1, h7.2, h8.1, h8.2, hs.1, hs.2]

 
theorem level_moments {j u N : ℕ} (hu : u * 2 ^ j = 8) (hN : N * u = 88) {b g x : ℚ}
    (h : levelOk u N b g x = true) :
    |∫ y, (smoothedSin j y - Real.sin y) ∂(gaussianReal (1 / 2) 1) - normalConst * b| ≤
        13 / 10 ^ 8 ∧
      |∫ y, smoothedSin j y ^ 2 ∂(gaussianReal (1 / 2) 1) - normalConst * g| ≤ 13 / 10 ^ 8 ∧
      |∫ y, smoothedSin j y * Real.sin y ∂(gaussianReal (1 / 2) 1) - normalConst * x| ≤
        13 / 10 ^ 8 := by
  rw [levelOk, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨hb, hg, hx⟩ := of_decide_eq_true h2
  have hc (i : ℕ) (hi : i < N) := cell_integrals (j := j) hu
    (List.all_eq_true.1 h1 i (List.mem_range.2 hi))
  have hm := measurable_smoothedSin j
  have hsin := Real.continuous_sin.measurable
  have hle := abs_smoothedSin_le j
  refine ⟨abs_integral_sub_sum_le hu hN (hm.sub hsin) (fun y => ?_) (fun i hi => (hc i hi).1) hb,
    abs_integral_sub_sum_le hu hN (hm.pow_const 2) (fun y => ?_) (fun i hi => (hc i hi).2.1) hg,
    abs_integral_sub_sum_le hu hN (hm.mul hsin) (fun y => ?_) (fun i hi => (hc i hi).2.2) hx⟩
  · exact (abs_sub _ _).trans ((add_le_add (hle y) (Real.abs_sin_le_one y)).trans (by norm_num))
  · rw [abs_pow]
    exact (pow_le_one₀ (abs_nonneg _) (hle y)).trans one_le_two
  · rw [Pi.mul_apply, abs_mul]
    exact (mul_le_mul (hle y) (Real.abs_sin_le_one y) (abs_nonneg _) zero_le_one).trans
      (by norm_num)

end CovarianceLoss.Intervention

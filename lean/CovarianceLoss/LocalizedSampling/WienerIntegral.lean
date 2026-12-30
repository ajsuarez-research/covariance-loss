import CovarianceLoss.LocalizedSampling.BergerLaw


















namespace CovarianceLoss.LocalizedSampling

open MeasureTheory Filter Function Set SpectralCollapse ExternalLimit
open scoped Topology RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {ν : Measure ℝ} {κ : ℝ → H} {Γ : H →L[ℝ] H} {W : ℝ → Ω → H}

section Step

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

 
noncomputable def stepFun (a : ι → H) (s : ι → Ioc (0 : ℝ) 1) (r : ℝ) : H :=
  ∑ k, (Iio (s k : ℝ)).indicator (fun _ => a k) r

 
noncomputable def stepIntegral (a : ι → H) (s : ι → Ioc (0 : ℝ) 1) (W : ℝ → Ω → H) (ω : Ω) : ℝ :=
  ∑ k, ⟪a k, W (s k) ω⟫

theorem memLp_stepIntegral (hW : BrownianMoments P Γ W) (a : ι → H) (s : ι → Ioc (0 : ℝ) 1) :
    MemLp (stepIntegral a s W) 2 P :=
  memLp_finsetSum _ fun k _ => hW.memLp _ (s k).2 _

omit [InnerProductSpace ℝ H] in
theorem memLp_stepFun (a : ι → H) (s : ι → Ioc (0 : ℝ) 1) :
    MemLp (stepFun a s) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  exact memLp_finsetSum _ fun k _ =>
    (memLp_const (a k)).indicator (measurableSet_Iio (a := (s k : ℝ))).nullMeasurableSet

 
theorem integral_sq_stepIntegral (hW : BrownianMoments P Γ W) (a : ι → H)
    (s : ι → Ioc (0 : ℝ) 1) :
    ∫ ω, stepIntegral a s W ω ^ 2 ∂P =
      ∫ r in Ioo (0 : ℝ) 1, ⟪stepFun a s r, Γ (stepFun a s r)⟫ := by
  have h1 (ω : Ω) : stepIntegral a s W ω ^ 2 =
      ∑ j, ∑ k, ⟪a j, W (s j) ω⟫ * ⟪a k, W (s k) ω⟫ := by
    rw [stepIntegral, sq, Finset.sum_mul_sum]
  have h2 (r : ℝ) : ⟪stepFun a s r, Γ (stepFun a s r)⟫ =
      ∑ j, ∑ k, if r < s j ∧ r < s k then ⟪a j, Γ (a k)⟫ else 0 := by
    rw [stepFun, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h3 : r < s j <;> by_cases h4 : r < s k <;> simp [h3, h4]
  have i1 (j k : ι) : Integrable (fun ω => ⟪a j, W (s j) ω⟫ * ⟪a k, W (s k) ω⟫) P :=
    (hW.memLp _ (s j).2 _).integrable_mul (hW.memLp _ (s k).2 _)
  have i2 (j k : ι) : Integrable (fun r : ℝ => if r < s j ∧ r < s k then ⟪a j, Γ (a k)⟫ else 0)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine ((integrable_const (⟪a j, Γ (a k)⟫ : ℝ)).indicator
      ((measurableSet_Iio (a := (s j : ℝ))).inter (measurableSet_Iio (a := (s k : ℝ))))).congr
        (.of_forall fun r => ?_)
    simp [indicator]
  simp only [h1, h2]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => i1 j k,
    integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => i2 j k]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => i1 j k, integral_finsetSum _ fun k _ => i2 j k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hW.moment _ (s j).2 _ (s k).2, integral_lt_lt (s j).2 (s k).2]

omit [InnerProductSpace ℝ H] in
theorem stepFun_sub (a : ι → H) (s : ι → Ioc (0 : ℝ) 1) (a' : ι' → H) (s' : ι' → Ioc (0 : ℝ) 1)
    (r : ℝ) : stepFun (Sum.elim a fun k => -a' k) (Sum.elim s s') r =
      stepFun a s r - stepFun a' s' r := by
  simp only [stepFun, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : r < s' k <;> simp [indicator, h]

omit [MeasurableSpace Ω] in
theorem stepIntegral_sub (a : ι → H) (s : ι → Ioc (0 : ℝ) 1) (a' : ι' → H)
    (s' : ι' → Ioc (0 : ℝ) 1) (W : ℝ → Ω → H) (ω : Ω) :
    stepIntegral (Sum.elim a fun k => -a' k) (Sum.elim s s') W ω =
      stepIntegral a s W ω - stepIntegral a' s' W ω := by
  simp only [stepIntegral, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sub_eq_add_neg,
    ← Finset.sum_neg_distrib, inner_neg_left]

 
theorem integral_sq_stepIntegral_sub_le (hW : BrownianMoments P Γ W) (a : ι → H)
    (s : ι → Ioc (0 : ℝ) 1) (a' : ι' → H) (s' : ι' → Ioc (0 : ℝ) 1) :
    ∫ ω, (stepIntegral a s W ω - stepIntegral a' s' W ω) ^ 2 ∂P ≤
      ‖Γ‖ * ∫ r in Ioo (0 : ℝ) 1, ‖stepFun a s r - stepFun a' s' r‖ ^ 2 := by
  have h := integral_sq_stepIntegral hW (Sum.elim a fun k => -a' k) (Sum.elim s s')
  simp only [stepIntegral_sub, stepFun_sub] at h
  rw [h, ← integral_const_mul]
  have hi : Integrable (fun r => ‖stepFun a s r - stepFun a' s' r‖ ^ 2)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((memLp_stepFun a s).sub (memLp_stepFun a' s')).integrable_norm_pow two_ne_zero
  have hb (x : H) : |⟪x, Γ x⟫| ≤ ‖Γ‖ * ‖x‖ ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖x‖ * ‖Γ x‖ ≤ ‖x‖ * (‖Γ‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (Γ.le_opNorm _) (norm_nonneg _)
      _ = _ := by ring
  have hm := ((memLp_stepFun a s).sub (memLp_stepFun a' s')).aestronglyMeasurable
  refine integral_mono ((hi.const_mul ‖Γ‖).mono'
    (hm.inner (Γ.continuous.comp_aestronglyMeasurable hm)) (.of_forall fun r => hb _))
    (hi.const_mul ‖Γ‖) fun r => (le_abs_self _).trans (hb _)

end Step



structure IsWienerIntegral (P : Measure Ω) (W : ℝ → Ω → H) (g : ℝ → H) (Y : Ω → ℝ) : Prop where
  memLp_weight : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1))
  memLp : MemLp Y 2 P
  approx : ∀ ε > 0, ∃ (n : ℕ) (a : Fin n → H) (s : Fin n → Ioc (0 : ℝ) 1),
    ∫ r in Ioo (0 : ℝ) 1, ‖g r - stepFun a s r‖ ^ 2 ≤ ε ∧
      ∫ ω, (Y ω - stepIntegral a s W ω) ^ 2 ∂P ≤ ε

 
theorem IsWienerIntegral.ae_eq (hW : BrownianMoments P Γ W) {g : ℝ → H} {Y Y' : Ω → ℝ}
    (h : IsWienerIntegral P W g Y) (h' : IsWienerIntegral P W g Y') : Y =ᵐ[P] Y' := by
  have hi : Integrable (fun ω => (Y ω - Y' ω) ^ 2) P := (h.memLp.sub h'.memLp).integrable_sq
  have key (ε : ℝ) (hε : 0 < ε) : ∫ ω, (Y ω - Y' ω) ^ 2 ∂P ≤ (6 + 12 * ‖Γ‖) * ε := by
    obtain ⟨n, a, s, h1, h2⟩ := h.approx ε hε
    obtain ⟨n', a', s', h1', h2'⟩ := h'.approx ε hε
    have i1 := (h.memLp.sub (memLp_stepIntegral hW a s)).integrable_sq
    have i2 := (h'.memLp.sub (memLp_stepIntegral hW a' s')).integrable_sq
    have i3 := ((memLp_stepIntegral hW a s).sub (memLp_stepIntegral hW a' s')).integrable_sq
    have j1 := (h.memLp_weight.sub (memLp_stepFun a s)).integrable_norm_pow two_ne_zero
    have j2 := (h.memLp_weight.sub (memLp_stepFun a' s')).integrable_norm_pow two_ne_zero
    have j3 := ((memLp_stepFun a s).sub (memLp_stepFun a' s')).integrable_norm_pow two_ne_zero
    have h3 : ∫ r in Ioo (0 : ℝ) 1, ‖stepFun a s r - stepFun a' s' r‖ ^ 2 ≤ 2 * ε + 2 * ε := by
      calc ∫ r in Ioo (0 : ℝ) 1, ‖stepFun a s r - stepFun a' s' r‖ ^ 2
          ≤ ∫ r in Ioo (0 : ℝ) 1, (2 * ‖g r - stepFun a s r‖ ^ 2 +
              2 * ‖g r - stepFun a' s' r‖ ^ 2) := by
            refine integral_mono j3 ((j1.const_mul 2).add (j2.const_mul 2)) fun r => ?_
            have e : stepFun a s r - stepFun a' s' r =
                (g r - stepFun a' s' r) - (g r - stepFun a s r) := by abel
            have hn := norm_sub_le (g r - stepFun a' s' r) (g r - stepFun a s r)
            rw [← e] at hn
            simp only
            nlinarith [norm_nonneg (stepFun a s r - stepFun a' s' r),
              sq_nonneg (‖g r - stepFun a' s' r‖ - ‖g r - stepFun a s r‖)]
        _ = 2 * (∫ r in Ioo (0 : ℝ) 1, ‖g r - stepFun a s r‖ ^ 2) +
              2 * ∫ r in Ioo (0 : ℝ) 1, ‖g r - stepFun a' s' r‖ ^ 2 := by
            rw [← integral_const_mul, ← integral_const_mul]
            exact integral_add (j1.const_mul 2) (j2.const_mul 2)
        _ ≤ _ := by linarith
    have h4 := (integral_sq_stepIntegral_sub_le hW a s a' s').trans
      (mul_le_mul_of_nonneg_left h3 (norm_nonneg Γ))
    calc ∫ ω, (Y ω - Y' ω) ^ 2 ∂P
        ≤ ∫ ω, (3 * (Y ω - stepIntegral a s W ω) ^ 2 + 3 * (Y' ω - stepIntegral a' s' W ω) ^ 2 +
            3 * (stepIntegral a s W ω - stepIntegral a' s' W ω) ^ 2) ∂P := by
          refine integral_mono hi (((i1.const_mul 3).add (i2.const_mul 3)).add (i3.const_mul 3))
            fun ω => ?_
          simp only
          nlinarith [sq_nonneg ((Y ω - stepIntegral a s W ω) + (Y' ω - stepIntegral a' s' W ω)),
            sq_nonneg ((Y ω - stepIntegral a s W ω) -
              (stepIntegral a s W ω - stepIntegral a' s' W ω)),
            sq_nonneg ((Y' ω - stepIntegral a' s' W ω) +
              (stepIntegral a s W ω - stepIntegral a' s' W ω))]
      _ = 3 * (∫ ω, (Y ω - stepIntegral a s W ω) ^ 2 ∂P) +
            3 * (∫ ω, (Y' ω - stepIntegral a' s' W ω) ^ 2 ∂P) +
            3 * ∫ ω, (stepIntegral a s W ω - stepIntegral a' s' W ω) ^ 2 ∂P := by
          rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
          exact (integral_add ((i1.const_mul 3).add (i2.const_mul 3)) (i3.const_mul 3)).trans
            (congrArg (· + _) (integral_add (i1.const_mul 3) (i2.const_mul 3)))
      _ ≤ 3 * ε + 3 * ε + 3 * (‖Γ‖ * (2 * ε + 2 * ε)) := by linarith
      _ = _ := by ring
  have h0 : ∫ ω, (Y ω - Y' ω) ^ 2 ∂P = 0 := by
    refine le_antisymm (le_of_not_gt fun hc => ?_) (integral_nonneg fun ω => sq_nonneg _)
    have hd : 0 < 6 + 12 * ‖Γ‖ := by positivity
    have h1 := key ((∫ ω, (Y ω - Y' ω) ^ 2 ∂P) / (2 * (6 + 12 * ‖Γ‖))) (by positivity)
    have h2 : (6 + 12 * ‖Γ‖) * ((∫ ω, (Y ω - Y' ω) ^ 2 ∂P) / (2 * (6 + 12 * ‖Γ‖))) =
        (∫ ω, (Y ω - Y' ω) ^ 2 ∂P) / 2 := by field_simp
    rw [h2] at h1
    linarith
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hi).1 h0] with ω hω
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hω)

section Isometry

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {g φ : α → F}

theorem integrable_quadratic (Γ : F →L[ℝ] F) (hg : MemLp g 2 μ) :
    Integrable (fun x => ⟪g x, Γ (g x)⟫) μ := by
  refine ((hg.integrable_norm_pow two_ne_zero).const_mul ‖Γ‖).mono'
    (hg.aestronglyMeasurable.inner (Γ.continuous.comp_aestronglyMeasurable
      hg.aestronglyMeasurable)) (.of_forall fun x => (abs_real_inner_le_norm _ _).trans ?_)
  calc ‖g x‖ * ‖Γ (g x)‖ ≤ ‖g x‖ * (‖Γ‖ * ‖g x‖) :=
        mul_le_mul_of_nonneg_left (Γ.le_opNorm _) (norm_nonneg _)
    _ = _ := by ring

 
theorem abs_integral_quadratic_sub_le (Γ : F →L[ℝ] F) (hg : MemLp g 2 μ) (hφ : MemLp φ 2 μ)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : ∫ x, ‖g x - φ x‖ ^ 2 ∂μ ≤ δ ^ 2) :
    |(∫ x, ⟪g x, Γ (g x)⟫ ∂μ) - ∫ x, ⟪φ x, Γ (φ x)⟫ ∂μ| ≤
      ‖Γ‖ * ((∫ x, ‖g x‖ ^ 2 ∂μ) + 2) * δ := by
  have i1 := hg.integrable_norm_pow two_ne_zero
  have i2 := (hg.sub hφ).integrable_norm_pow two_ne_zero
  have hp (x : α) : |⟪g x, Γ (g x)⟫ - ⟪φ x, Γ (φ x)⟫| ≤
      ‖Γ‖ * (δ * ‖g x‖ ^ 2 + (δ⁻¹ + 1) * ‖g x - φ x‖ ^ 2) := by
    have e : ⟪g x, Γ (g x)⟫ - ⟪φ x, Γ (φ x)⟫ =
        ⟪g x - φ x, Γ (g x)⟫ + ⟪φ x, Γ (g x - φ x)⟫ := by
      rw [map_sub, inner_sub_left, inner_sub_right]
      ring
    have h1 : |⟪g x - φ x, Γ (g x)⟫| ≤ ‖g x - φ x‖ * (‖Γ‖ * ‖g x‖) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (Γ.le_opNorm _) (norm_nonneg _))
    have h2 : |⟪φ x, Γ (g x - φ x)⟫| ≤ ‖φ x‖ * (‖Γ‖ * ‖g x - φ x‖) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (Γ.le_opNorm _) (norm_nonneg _))
    have h3 : ‖φ x‖ ≤ ‖g x‖ + ‖g x - φ x‖ := by
      have := norm_sub_norm_le (φ x) (g x)
      rw [norm_sub_rev] at this
      linarith
    have h4 : 2 * ‖g x‖ * ‖g x - φ x‖ ≤ δ * ‖g x‖ ^ 2 + δ⁻¹ * ‖g x - φ x‖ ^ 2 := by
      have h5 := sq_nonneg (√δ * ‖g x‖ - (√δ)⁻¹ * ‖g x - φ x‖)
      have h6 : √δ ^ 2 = δ := Real.sq_sqrt hδ.le
      have h7 : √δ * (√δ)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.2 hδ).ne'
      calc 2 * ‖g x‖ * ‖g x - φ x‖ = 2 * (√δ * (√δ)⁻¹) * ‖g x‖ * ‖g x - φ x‖ := by rw [h7]; ring
        _ ≤ √δ ^ 2 * ‖g x‖ ^ 2 + (√δ ^ 2)⁻¹ * ‖g x - φ x‖ ^ 2 := by
          rw [← inv_pow]
          nlinarith [h5]
        _ = _ := by rw [h6]
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    calc ‖g x - φ x‖ * (‖Γ‖ * ‖g x‖) + ‖φ x‖ * (‖Γ‖ * ‖g x - φ x‖)
        = ‖Γ‖ * (‖g x‖ * ‖g x - φ x‖ + ‖φ x‖ * ‖g x - φ x‖) := by ring
      _ ≤ ‖Γ‖ * (‖g x‖ * ‖g x - φ x‖ + (‖g x‖ + ‖g x - φ x‖) * ‖g x - φ x‖) := by gcongr
      _ = ‖Γ‖ * (2 * ‖g x‖ * ‖g x - φ x‖ + ‖g x - φ x‖ ^ 2) := by ring
      _ ≤ ‖Γ‖ * (δ * ‖g x‖ ^ 2 + (δ⁻¹ + 1) * ‖g x - φ x‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          linarith
  rw [← integral_sub (integrable_quadratic Γ hg) (integrable_quadratic Γ hφ)]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono ((integrable_quadratic Γ hg).sub (integrable_quadratic Γ hφ)).abs
    (((i1.const_mul δ).add (i2.const_mul (δ⁻¹ + 1))).const_mul ‖Γ‖) hp).trans ?_
  have e : ∫ x, ‖Γ‖ * (δ * ‖g x‖ ^ 2 + (δ⁻¹ + 1) * ‖g x - φ x‖ ^ 2) ∂μ =
      ‖Γ‖ * (δ * (∫ x, ‖g x‖ ^ 2 ∂μ) + (δ⁻¹ + 1) * ∫ x, ‖g x - φ x‖ ^ 2 ∂μ) := by
    rw [integral_const_mul, ← integral_const_mul δ, ← integral_const_mul (δ⁻¹ + 1)]
    exact congrArg (‖Γ‖ * ·) (integral_add (i1.const_mul δ) (i2.const_mul (δ⁻¹ + 1)))
  refine e.le.trans ?_
  have h8 : (δ⁻¹ + 1) * ∫ x, ‖g x - φ x‖ ^ 2 ∂μ ≤ 2 * δ := by
    calc (δ⁻¹ + 1) * ∫ x, ‖g x - φ x‖ ^ 2 ∂μ ≤ (δ⁻¹ + 1) * δ ^ 2 := by gcongr
      _ = δ + δ ^ 2 := by field_simp
      _ ≤ 2 * δ := by nlinarith
  calc ‖Γ‖ * (δ * (∫ x, ‖g x‖ ^ 2 ∂μ) + (δ⁻¹ + 1) * ∫ x, ‖g x - φ x‖ ^ 2 ∂μ)
      ≤ ‖Γ‖ * (δ * (∫ x, ‖g x‖ ^ 2 ∂μ) + 2 * δ) := by gcongr
    _ = _ := by ring

 
theorem IsWienerIntegral.integral_sq (hW : BrownianMoments P Γ W) {g : ℝ → H} {Y : Ω → ℝ}
    (h : IsWienerIntegral P W g Y) :
    ∫ ω, Y ω ^ 2 ∂P = ∫ r in Ioo (0 : ℝ) 1, ⟪g r, Γ (g r)⟫ := by
  set K : ℝ := ‖ContinuousLinearMap.id ℝ ℝ‖ * ((∫ ω, ‖Y ω‖ ^ 2 ∂P) + 2) +
    ‖Γ‖ * ((∫ r in Ioo (0 : ℝ) 1, ‖g r‖ ^ 2) + 2) with hK
  have hK0 : 0 ≤ K := by
    have h1 : 0 ≤ ∫ ω, ‖Y ω‖ ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
    have h2 : 0 ≤ ∫ r in Ioo (0 : ℝ) 1, ‖g r‖ ^ 2 := integral_nonneg fun ω => sq_nonneg _
    positivity
  have key (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
      |(∫ ω, Y ω ^ 2 ∂P) - ∫ r in Ioo (0 : ℝ) 1, ⟪g r, Γ (g r)⟫| ≤ K * δ := by
    obtain ⟨n, a, s, h1, h2⟩ := h.approx (δ ^ 2) (by positivity)
    have h3 := abs_integral_quadratic_sub_le Γ h.memLp_weight (memLp_stepFun a s) hδ hδ1 h1
    have h4 := abs_integral_quadratic_sub_le (ContinuousLinearMap.id ℝ ℝ) h.memLp
      (memLp_stepIntegral hW a s) hδ hδ1 (by simpa only [Real.norm_eq_abs, sq_abs] using h2)
    have e (x : ℝ) : ⟪x, ContinuousLinearMap.id ℝ ℝ x⟫ = x ^ 2 := by
      simp [sq]
    simp only [e] at h4
    rw [integral_sq_stepIntegral hW] at h4
    rw [abs_sub_comm] at h3
    have h5 := abs_sub_le (∫ ω, Y ω ^ 2 ∂P)
      (∫ r in Ioo (0 : ℝ) 1, ⟪stepFun a s r, Γ (stepFun a s r)⟫)
      (∫ r in Ioo (0 : ℝ) 1, ⟪g r, Γ (g r)⟫)
    calc _ ≤ _ := h5
      _ ≤ _ := add_le_add h4 h3
      _ = _ := by rw [hK]; ring
  by_contra hne
  have hpos := abs_pos.2 (sub_ne_zero.2 hne)
  set D := |(∫ ω, Y ω ^ 2 ∂P) - ∫ r in Ioo (0 : ℝ) 1, ⟪g r, Γ (g r)⟫| with hD
  have hd : 0 < min 1 (D / (2 * (K + 1))) := lt_min one_pos (by positivity)
  have h1 := key _ hd (min_le_left _ _)
  have h2 : K * min 1 (D / (2 * (K + 1))) ≤ K * (D / (2 * (K + 1))) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hK0
  have h3 : K * (D / (2 * (K + 1))) ≤ D / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  linarith

end Isometry

section Tail

 
noncomputable def gridIndicator (n : ℕ) (s r : ℝ) : ℝ :=
  (if ((n : ℝ) + 1)⁻¹ < s ∧ r < gridTime n s then 1 else 0) - (if r < s then 1 else 0)

theorem measurable_gridIndicator (n : ℕ) : Measurable (uncurry (gridIndicator n)) := by
  refine (Measurable.ite ?_ measurable_const measurable_const).sub
    (Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
      measurable_const)
  have h := (measurableSet_lt (measurable_const (a := ((n : ℝ) + 1)⁻¹)) measurable_fst).inter
    (measurableSet_lt measurable_snd ((measurable_gridTime n).comp (measurable_fst (β := ℝ))))
  convert h using 1
  ext z
  simp

theorem abs_gridIndicator_le (n : ℕ) (s r : ℝ) : |gridIndicator n s r| ≤ 1 := by
  unfold gridIndicator
  split_ifs <;> norm_num

 
theorem integral_sq_gridIndicator_le (n : ℕ) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    ∫ r in Ioo (0 : ℝ) 1, gridIndicator n s r ^ 2 ≤ gridGap n s := by
  by_cases h : ((n : ℝ) + 1)⁻¹ < s
  · have hg := le_gridTime n s
    have e (r : ℝ) : gridIndicator n s r ^ 2 = (Ico s (gridTime n s)).indicator (fun _ => 1) r := by
      unfold gridIndicator
      by_cases h1 : r < s
      · have h2 : r < gridTime n s := h1.trans_le hg
        simp [h, h1, h2, indicator, not_le.2 h1]
      · by_cases h2 : r < gridTime n s <;> simp [h, h1, h2, indicator, not_lt.1 h1]
    simp only [e]
    refine (setIntegral_le_integral ((integrable_indicator_iff measurableSet_Ico).2
      (integrableOn_const (by simp))) (.of_forall fun r => indicator_nonneg (by simp) r)).trans ?_
    rw [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico_of_le hg, gridGap,
      ite_eq_left h, smul_eq_mul, mul_one]
  · have e (r : ℝ) : gridIndicator n s r ^ 2 = if r < s ∧ r < s then 1 else 0 := by
      unfold gridIndicator
      by_cases h1 : r < s <;> simp [h, h1]
    simp only [e]
    rw [integral_lt_lt hs hs, min_self, mul_one, gridGap, ite_eq_right h]

variable [CompleteSpace H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem integrable_gridTail (hκ : StronglyMeasurable κ)
    (hb : Integrable (fun s => √s * ‖κ s‖) ν) (n : ℕ) (r : ℝ) :
    Integrable ({s | r < gridTime n s}.indicator ((Ioi ((n : ℝ) + 1)⁻¹).indicator κ)) ν :=
  (integrable_tail hκ hb (by positivity)).indicator
    (measurableSet_lt measurable_const (measurable_gridTime n))

 
theorem stepFun_cellWeight (hκ : StronglyMeasurable κ) (hν : ∀ᵐ s ∂ν, s ∈ Ioc (0 : ℝ) 1)
    (hb : Integrable (fun s => √s * ‖κ s‖) ν) (n : ℕ) (r : ℝ) :
    stepFun (cellWeight ν κ n) (gridPoint n) r =
      ∫ s, {s | r < gridTime n s}.indicator ((Ioi ((n : ℝ) + 1)⁻¹).indicator κ) s ∂ν := by
  refine ext_inner_right ℝ fun x => ?_
  have h := integral_gridWeighted hκ hν hb (fun t (q : ℝ) => (Iio t).indicator (fun _ => x) q) n r
  rw [real_inner_comm x (∫ s, _ ∂ν), ← integral_inner (integrable_gridTail hκ hb n r), stepFun,
    sum_inner]
  calc ∑ i, ⟪(Iio (gridPoint n i : ℝ)).indicator (fun _ => cellWeight ν κ n i) r, x⟫
      = ∑ i, ⟪cellWeight ν κ n i, (Iio (gridPoint n i : ℝ)).indicator (fun _ => x) r⟫ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h1 : r < gridPoint n i <;> simp [indicator, h1]
    _ = _ := h.symm
    _ = _ := by
        refine integral_congr_ae (.of_forall fun s => ?_)
        simp only
        by_cases h1 : r < gridTime n s
        · rw [indicator_of_mem (show r ∈ Iio (gridTime n s) from h1),
            indicator_of_mem (show s ∈ {s | r < gridTime n s} from h1), real_inner_comm]
        · rw [indicator_of_notMem (show r ∉ Iio (gridTime n s) from h1),
            indicator_of_notMem (show s ∉ {s | r < gridTime n s} from h1), inner_zero_right,
            inner_zero_right]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem integrable_gridNorm (hκ : StronglyMeasurable κ)
    (hν : ∀ᵐ s ∂ν, s ∈ Ioc (0 : ℝ) 1) (hb : Integrable (fun s => √s * ‖κ s‖) ν) (n : ℕ) :
    Integrable (fun s => √(gridGap n s) * ‖κ s‖) ν := by
  have h := stronglyMeasurable_gridBound (κ := κ) hκ 1 n
  simp only [one_mul] at h
  refine hb.mono' h.aestronglyMeasurable ?_
  filter_upwards [hν] with s hs
  simpa only [one_mul] using gridBound_le (κ := κ) 1 zero_le_one n hs.1.le

 
theorem norm_tail_sub_le (hκ : StronglyMeasurable κ) (hν : ∀ᵐ s ∂ν, s ∈ Ioc (0 : ℝ) 1)
    (hb : Integrable (fun s => √s * ‖κ s‖) ν) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ‖(∫ s, (Ioi r).indicator κ s ∂ν) - stepFun (cellWeight ν κ n) (gridPoint n) r‖ ≤
      ∫ s, |gridIndicator n s r| * ‖κ s‖ ∂ν := by
  have i1 := integrable_tail hκ hb hr
  have i2 := integrable_gridTail hκ hb n r
  rw [stepFun_cellWeight hκ hν hb, ← integral_sub i1 i2]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae ?_))
  refine .of_forall fun s => ?_
  simp only
  rw [← Real.norm_eq_abs, ← norm_smul, ← norm_neg (gridIndicator n s r • κ s), ← neg_smul]
  congr 1
  unfold gridIndicator
  by_cases h1 : r < s <;> by_cases h2 : r < gridTime n s <;> by_cases h3 : ((n : ℝ) + 1)⁻¹ < s <;>
    simp [indicator, h1, h2, h3]

 
theorem kernel_moment {φ : ℝ → ℝ} (hm : Measurable φ) (h1 : ∀ r, |φ r| ≤ 1) {g c : ℝ}
    (hg : ∫ r in Ioo (0 : ℝ) 1, φ r ^ 2 ≤ g) (hc : 0 ≤ c) :
    MemLp (fun r => φ r * c) 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      √(∫ r in Ioo (0 : ℝ) 1, (φ r * c) ^ 2) ≤ √g * c := by
  refine ⟨MemLp.of_bound (hm.mul_const c).aestronglyMeasurable c (.of_forall fun r => ?_), ?_⟩
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]
    exact mul_le_of_le_one_left hc (h1 r)
  · simp only [mul_pow]
    rw [integral_mul_const, Real.sqrt_mul (integral_nonneg fun r => sq_nonneg _), Real.sqrt_sq hc]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hg) hc

variable [SFinite ν]

 
theorem integral_sq_tail_sub_le (hκ : StronglyMeasurable κ) (hν : ∀ᵐ s ∂ν, s ∈ Ioc (0 : ℝ) 1)
    (hb : Integrable (fun s => √s * ‖κ s‖) ν) (n : ℕ) :
    ∫ r in Ioo (0 : ℝ) 1, ‖(∫ s, (Ioi r).indicator κ s ∂ν) -
        stepFun (cellWeight ν κ n) (gridPoint n) r‖ ^ 2 ≤
      (∫ s, √(gridGap n s) * ‖κ s‖ ∂ν) ^ 2 := by
  have h1 : ∀ᵐ s ∂ν, MemLp (fun r => |gridIndicator n s r| * ‖κ s‖) 2
        (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      √(∫ r in Ioo (0 : ℝ) 1, (|gridIndicator n s r| * ‖κ s‖) ^ 2) ≤
        √(gridGap n s) * ‖κ s‖ := by
    filter_upwards [hν] with s hs
    refine kernel_moment (φ := fun r => |gridIndicator n s r|)
      (continuous_abs.measurable.comp ((measurable_gridIndicator n).comp measurable_prodMk_left))
      (fun r => ?_) ?_
      (norm_nonneg _)
    · rw [abs_abs]
      exact abs_gridIndicator_le n s r
    · simpa only [sq_abs] using integral_sq_gridIndicator_le n hs
  have hm : StronglyMeasurable (uncurry fun s r => |gridIndicator n s r| * ‖κ s‖) :=
    (continuous_abs.measurable.comp (measurable_gridIndicator n)).stronglyMeasurable.mul
      (hκ.norm.comp_measurable measurable_fst)
  have hi := integrable_gridNorm hκ hν hb n
  refine le_trans ?_ (integral_sq_integral_le hm hi h1)
  refine integral_mono_of_nonneg (.of_forall fun r => by positivity)
    (memLp_integral hm hi h1).integrable_sq ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_tail_sub_le hκ hν hb n hr.1) 2

omit [CompleteSpace H] in
 
theorem memLp_tail (hκ : StronglyMeasurable κ) (hν : ∀ᵐ s ∂ν, s ∈ Ioc (0 : ℝ) 1)
    (hb : Integrable (fun s => √s * ‖κ s‖) ν) :
    MemLp (fun r => ∫ s, (Ioi r).indicator κ s ∂ν) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hm : StronglyMeasurable fun r => ∫ s, (Ioi r).indicator κ s ∂ν := by
    have h1 : StronglyMeasurable (uncurry fun (r s : ℝ) => (Ioi r).indicator κ s) := by
      have e : (uncurry fun (r s : ℝ) => (Ioi r).indicator κ s) =
          {z : ℝ × ℝ | z.1 < z.2}.indicator fun z => κ z.2 := by
        funext z
        simp [indicator, uncurry]
      rw [e]
      exact (hκ.comp_measurable measurable_snd).indicator
        (measurableSet_lt measurable_fst measurable_snd)
    exact h1.integral_prod_right'
  have h2 : MemLp (fun r => ∫ s, (if r < s then 1 else 0) * ‖κ s‖ ∂ν) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine memLp_integral (f := fun s r => (if r < s then 1 else 0) * ‖κ s‖)
      (b := fun s => √s * ‖κ s‖) ?_ hb ?_
    · exact (Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
        measurable_const).stronglyMeasurable.mul (hκ.norm.comp_measurable measurable_fst)
    · filter_upwards [hν] with s hs
      refine kernel_moment (φ := fun r => if r < s then 1 else 0)
        (Measurable.ite measurableSet_Iio measurable_const measurable_const) (fun r => ?_) ?_
        (norm_nonneg _)
      · split_ifs <;> norm_num
      · refine le_of_eq ((integral_congr_ae (.of_forall fun r => ?_)).trans
          ((integral_lt_lt hs hs 1).trans (by rw [min_self, mul_one])))
        by_cases h : r < s <;> simp [h]
  refine h2.mono' hm.aestronglyMeasurable (.of_forall fun r => ?_)
  refine (norm_integral_le_integral_norm _).trans
    (le_of_eq (integral_congr_ae (.of_forall fun s => ?_)))
  by_cases h : r < s <;> simp [indicator, h]

variable [IsProbabilityMeasure P]



theorem isWienerIntegral_weighted (hW : BrownianMoments P Γ W) (hκ : StronglyMeasurable κ)
    (hν : ∀ᵐ s ∂ν, s ∈ Ioc (0 : ℝ) 1) (hb : Integrable (fun s => √s * ‖κ s‖) ν) :
    IsWienerIntegral P W (fun r => ∫ s, (Ioi r).indicator κ s ∂ν)
      fun ω => ∫ s, ⟪κ s, W s ω⟫ ∂ν where
  memLp_weight := memLp_tail hκ hν hb
  memLp := memLp_weighted hW hκ hν hb
  approx ε hε := by
    have h1 : Tendsto (fun n => (∫ s, √(gridGap n s) * ‖κ s‖ ∂ν) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_integral_gridBound hκ hν hb zero_le_one).pow 2
    have h2 : Tendsto (fun n => (∫ s, √‖Γ‖ * (√(gridGap n s) * ‖κ s‖) ∂ν) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_integral_gridBound hκ hν hb (Real.sqrt_nonneg ‖Γ‖)).pow 2
    obtain ⟨n, hn1, hn2⟩ :=
      ((h1.eventually_le_const hε).and (h2.eventually_le_const hε)).exists
    refine ⟨n + 1, cellWeight ν κ n, gridPoint n,
      (integral_sq_tail_sub_le hκ hν hb n).trans hn1, ?_⟩
    refine le_trans (le_of_eq ?_) ((integral_sq_grid_sub_le hW hκ hν hb n).trans hn2)
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [stepIntegral]
    ring

end Tail

theorem IsWienerIntegral.congr {g g' : ℝ → H} {Y Y' : Ω → ℝ} (h : IsWienerIntegral P W g Y)
    (hg : ∀ r ∈ Ioo (0 : ℝ) 1, g r = g' r) (hY : Y =ᵐ[P] Y') : IsWienerIntegral P W g' Y' where
  memLp_weight := h.memLp_weight.ae_eq (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using hg r hr)
  memLp := h.memLp.ae_eq hY
  approx ε hε := by
    obtain ⟨n, a, s, h1, h2⟩ := h.approx ε hε
    refine ⟨n, a, s, le_trans (le_of_eq ?_) h1, le_trans (le_of_eq ?_) h2⟩
    · exact setIntegral_congr_fun measurableSet_Ioo fun r hr => by simp only [hg r hr]
    · refine integral_congr_ae ?_
      filter_upwards [hY] with ω hω
      rw [hω]

section Berger

variable [CompleteSpace H] [IsProbabilityMeasure P] {A : H →L[ℝ] H} {C ρ : ℝ}




theorem isWienerIntegral_bergerLimit [FiniteDimensional ℝ H] (hW : BrownianMoments P Γ W)
    (hρ : 1 / 2 < ρ) (hA : ∀ s ∈ Ioc (0 : ℝ) 1, ‖algPow A s‖ ≤ C * s ^ ρ) (u : H) :
    IsWienerIntegral P W (fun r => star (algPow (A - 1) r) u) fun ω => ⟪u, bergerLimit A W ω⟫ :=
  (isWienerIntegral_weighted hW (stronglyMeasurable_endpointWeight A u) ae_endpointMeasure
    (integrable_endpointWeight hρ hA u)).congr
      (fun _ hr => integral_tail_endpointWeight hρ hA u hr)
      ((ae_inner_bergerLimit hW hρ hA u).mono fun _ h => h.symm)

end Berger

section Matrix

open Matrix CovarianceOrder

variable {m : Type*} [Fintype m] [DecidableEq m] [IsProbabilityMeasure P]



theorem isWienerIntegral_bergerLimit_of_spectrum {A Γ : Matrix m m ℝ}
    {W : ℝ → Ω → EuclideanSpace ℝ m}
    (hW : BrownianMoments P (toEuclideanCLM (n := m) (𝕜 := ℝ) Γ) W)
    (hs : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re) (u : EuclideanSpace ℝ m) :
    IsWienerIntegral P W
      (fun s => star (algPow (toEuclideanCLM (n := m) (𝕜 := ℝ) A - 1) s) u)
      fun ω => ⟪u, bergerLimit (toEuclideanCLM (n := m) (𝕜 := ℝ) A) W ω⟫ := by
  obtain ⟨ρ', hρ', hAρ⟩ := exists_half_lt_re hs
  obtain ⟨C, hC⟩ := exists_norm_algPow_le hAρ
  exact isWienerIntegral_bergerLimit hW hρ' hC u

end Matrix

end CovarianceLoss.LocalizedSampling

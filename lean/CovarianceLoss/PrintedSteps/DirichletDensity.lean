import CovarianceLoss.GaussianInterval.DirichletConjugacy
import CovarianceLoss.GaussianInterval.ExponentialScaling
import CovarianceLoss.Intervention.DensityTools

















namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Set Filter Topology
open CovarianceLoss.Dirichlet CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal

section Gamma

theorem measurable_gammaRatio (k d : ℝ) :
    Measurable fun x : ℝ => ENNReal.ofReal (k * x ^ d) :=
  (measurable_const.mul (measurable_id.pow_const d)).ennreal_ofReal

 
theorem gammaMeasure0_eq_withDensity {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    gammaMeasure0 b 1 = (gammaMeasure0 c 1).withDensity
      fun x => ENNReal.ofReal (Real.Gamma c / Real.Gamma b * x ^ (b - c)) := by
  have hp (r : ℝ) : Measurable (gammaPDF r 1) := (measurable_gammaPDFReal r 1).ennreal_ofReal
  rw [gammaMeasure0, ite_eq_right hb.ne', gammaMeasure0, ite_eq_right hc.ne', gammaMeasure,
    gammaMeasure, ← withDensity_mul _ (hp c) (measurable_gammaRatio _ _)]
  refine withDensity_congr_ae ?_
  have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  filter_upwards [h0] with x hx
  rcases lt_or_gt_of_ne hx with h | h
  · rw [Pi.mul_apply, gammaPDF_of_neg h, gammaPDF_of_neg h, zero_mul]
  · have hΓ := Real.Gamma_pos_of_pos hc
    have h1 : x ^ (b - 1) = x ^ (c - 1) * x ^ (b - c) := by
      rw [← Real.rpow_add h]
      congr 1
      ring
    rw [Pi.mul_apply, gammaPDF_of_nonneg h.le, gammaPDF_of_nonneg h.le,
      ← ENNReal.ofReal_mul (by positivity), h1, Real.one_rpow, Real.one_rpow]
    congr 1
    field_simp

end Gamma

variable {J : Type*} [Fintype J] {b c d : J → ℝ}

 
noncomputable def powerProduct (d u : J → ℝ) : ℝ := ∏ j, u j ^ d j

theorem measurable_powerProduct (d : J → ℝ) : Measurable (powerProduct d) :=
  Finset.measurable_fun_prod _ fun j _ => (measurable_pi_apply j).pow_const (d j)

theorem powerProduct_pos {u : J → ℝ} (hu : ∀ j, 0 < u j) : 0 < powerProduct d u :=
  Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (hu j) _

theorem powerProduct_le_one {u : J → ℝ} (hd : ∀ j, 0 ≤ d j) (hu : ∀ j, 0 < u j)
    (hu1 : ∀ j, u j ≤ 1) : powerProduct d u ≤ 1 :=
  Finset.prod_le_one₀ (fun j _ => (Real.rpow_pos_of_pos (hu j) _).le)
    fun j _ => Real.rpow_le_one (hu j).le (hu1 j) (hd j)

theorem powerProduct_anti {e u : J → ℝ} (hde : ∀ j, d j ≤ e j) (hu : ∀ j, 0 < u j)
    (hu1 : ∀ j, u j ≤ 1) : powerProduct e u ≤ powerProduct d u :=
  Finset.prod_le_prod₀ (fun j _ => (Real.rpow_pos_of_pos (hu j) _).le)
    fun j _ => Real.rpow_le_rpow_of_exponent_ge (hu j) (hu1 j) (hde j)

 
theorem gammaVectorMeasure_eq_withDensity (hc : ∀ j, 0 < c j) (hb : ∀ j, 0 < b j) :
    gammaVectorMeasure b = (gammaVectorMeasure c).withDensity
      fun x => ∏ j, ENNReal.ofReal (Real.Gamma (c j) / Real.Gamma (b j) * x j ^ (b j - c j)) := by
  have hq (j : J) : IsProbabilityMeasure (gammaMeasure0 (c j) 1) :=
    isProbabilityMeasure_gammaMeasure0 (hc j).le one_pos
  have hq' (j : J) : SigmaFinite ((gammaMeasure0 (c j) 1).withDensity
      fun x => ENNReal.ofReal (Real.Gamma (c j) / Real.Gamma (b j) * x ^ (b j - c j))) := by
    rw [← gammaMeasure0_eq_withDensity (hc j) (hb j)]
    have := isProbabilityMeasure_gammaMeasure0 (hb j).le one_pos
    infer_instance
  have h := Measure.pi_withDensity (ν := fun j => gammaMeasure0 (c j) 1)
    (f := fun j x => ENNReal.ofReal (Real.Gamma (c j) / Real.Gamma (b j) * x ^ (b j - c j)))
    (fun j => (measurable_gammaRatio _ _).aemeasurable)
  have he : (fun j => gammaMeasure0 (b j) 1) = fun j => (gammaMeasure0 (c j) 1).withDensity
      fun x => ENNReal.ofReal (Real.Gamma (c j) / Real.Gamma (b j) * x ^ (b j - c j)) :=
    funext fun j => gammaMeasure0_eq_withDensity (hc j) (hb j)
  rw [gammaVectorMeasure, gammaVectorMeasure, he]
  exact h

 
theorem ae_pos_dirichlet (hc : ∀ j, 0 < c j) : ∀ᵐ u ∂gammaNormalizedLaw c, ∀ j, 0 < u j := by
  refine ae_all_iff.2 fun j => ?_
  have hm : MeasurableSet {u : J → ℝ | 0 < u j} :=
    measurableSet_lt measurable_const (measurable_pi_apply j)
  rw [gammaNormalizedLaw, ae_map_iff measurable_gammaNormalized.aemeasurable hm]
  have hall : ∀ᵐ x ∂gammaVectorMeasure c, ∀ i, 0 < x i :=
    ae_all_iff.2 fun i => ae_gammaVector_pos (fun i => (hc i).le) (hc i)
  filter_upwards [hall] with x hx
  exact div_pos (hx j) (Finset.sum_pos (fun i _ => hx i) ⟨j, Finset.mem_univ j⟩)

theorem ae_le_one_dirichlet (hc : ∀ j, 0 < c j) : ∀ᵐ u ∂gammaNormalizedLaw c, ∀ j, u j ≤ 1 :=
  (ae_abs_gammaNormalizedLaw_le fun j => (hc j).le).mono fun _ h j => (le_abs_self _).trans (h j)



theorem prod_gammaRatio_eq [Nonempty J] (k : J → ℝ) (hk : ∀ j, 0 ≤ k j) {x : J → ℝ}
    (hx : ∀ j, 0 < x j) : ∏ j, ENNReal.ofReal (k j * x j ^ d j) =
      ENNReal.ofReal (gammaTotal x ^ ∑ j, d j) *
        ((∏ j, ENNReal.ofReal (k j)) * ENNReal.ofReal (powerProduct d (gammaNormalized x))) := by
  have hT : 0 < gammaTotal x := Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
  have h1 (j : J) : x j ^ d j = gammaTotal x ^ d j * gammaNormalized x j ^ d j := by
    change x j ^ d j = gammaTotal x ^ d j * (x j / gammaTotal x) ^ d j
    rw [← Real.mul_rpow hT.le (div_pos (hx j) hT).le, mul_div_cancel₀ _ hT.ne']
  have h2 : ∏ j, x j ^ d j = gammaTotal x ^ (∑ j, d j) * powerProduct d (gammaNormalized x) := by
    simp_rw [h1]
    rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hT, powerProduct]
  have h3 (j : J) : ENNReal.ofReal (k j * x j ^ d j) =
      ENNReal.ofReal (k j) * ENNReal.ofReal (x j ^ d j) := ENNReal.ofReal_mul (hk j)
  simp_rw [h3]
  rw [Finset.prod_mul_distrib,
    ← ENNReal.ofReal_prod_of_nonneg fun j _ => (Real.rpow_pos_of_pos (hx j) _).le, h2,
    ENNReal.ofReal_mul (Real.rpow_pos_of_pos hT _).le]
  ring

 
theorem exists_dirichlet_density [Nonempty J] (hc : ∀ j, 0 < c j) (hb : ∀ j, 0 < b j) :
    ∃ κ : ℝ≥0∞, ∀ A : Set (J → ℝ), MeasurableSet A → gammaNormalizedLaw b A =
      κ * ∫⁻ u in A, ENNReal.ofReal (powerProduct (b - c) u) ∂gammaNormalizedLaw c := by
  have hk (j : J) : 0 ≤ Real.Gamma (c j) / Real.Gamma (b j) :=
    (div_pos (Real.Gamma_pos_of_pos (hc j)) (Real.Gamma_pos_of_pos (hb j))).le
  set k : ℝ≥0∞ := ∏ j, ENNReal.ofReal (Real.Gamma (c j) / Real.Gamma (b j)) with hkdef
  have hS : 0 < gammaTotal c := Finset.sum_pos (fun i _ => hc i) Finset.univ_nonempty
  have := isProbabilityMeasure_gammaMeasure0 hS.le one_pos
  have := isProbabilityMeasure_gammaNormalizedLaw fun j => (hc j).le
  have hw : Measurable fun u : J → ℝ => ENNReal.ofReal (powerProduct (b - c) u) :=
    (measurable_powerProduct _).ennreal_ofReal
  have hs : Measurable fun s : ℝ => ENNReal.ofReal (s ^ ∑ j, (b - c) j) :=
    (measurable_id.pow_const _).ennreal_ofReal
  refine ⟨(∫⁻ s, ENNReal.ofReal (s ^ ∑ j, (b - c) j) ∂gammaMeasure0 (gammaTotal c) 1) * k,
    fun A hA => ?_⟩
  have hG : Measurable fun u : J → ℝ =>
      k * A.indicator (fun u => ENNReal.ofReal (powerProduct (b - c) u)) u :=
    measurable_const.mul (hw.indicator hA)
  have hall : ∀ᵐ x ∂gammaVectorMeasure c, ∀ i, 0 < x i :=
    ae_all_iff.2 fun i => ae_gammaVector_pos (fun i => (hc i).le) (hc i)
  have hagg : (gammaVectorMeasure c).map gammaJoint =
      (gammaMeasure0 (gammaTotal c) 1).prod (gammaNormalizedLaw c) :=
    gammaAggregation fun j => (hc j).le
  calc gammaNormalizedLaw b A
      = ∫⁻ x in gammaNormalized ⁻¹' A, ∏ j, ENNReal.ofReal (Real.Gamma (c j) / Real.Gamma (b j) *
          x j ^ (b j - c j)) ∂gammaVectorMeasure c := by
        rw [gammaNormalizedLaw, Measure.map_apply measurable_gammaNormalized hA,
          gammaVectorMeasure_eq_withDensity hc hb,
          withDensity_apply _ (measurable_gammaNormalized hA)]
    _ = ∫⁻ x, (fun p : ℝ × (J → ℝ) => ENNReal.ofReal (p.1 ^ ∑ j, (b - c) j) *
          (k * A.indicator (fun u => ENNReal.ofReal (powerProduct (b - c) u)) p.2))
            (gammaJoint x) ∂gammaVectorMeasure c := by
        rw [← lintegral_indicator (measurable_gammaNormalized hA)]
        refine lintegral_congr_ae (hall.mono fun x hx => ?_)
        by_cases hxA : gammaNormalized x ∈ A
        · have h := prod_gammaRatio_eq (d := b - c) _ hk hx
          simp only [gammaJoint, indicator_of_mem hxA,
            indicator_of_mem (show x ∈ gammaNormalized ⁻¹' A from hxA)]
          exact h
        · simp only [gammaJoint, indicator_of_notMem hxA,
            indicator_of_notMem (show x ∉ gammaNormalized ⁻¹' A from hxA), mul_zero]
    _ = ∫⁻ p, ENNReal.ofReal (p.1 ^ ∑ j, (b - c) j) *
          (k * A.indicator (fun u => ENNReal.ofReal (powerProduct (b - c) u)) p.2)
            ∂(gammaMeasure0 (gammaTotal c) 1).prod (gammaNormalizedLaw c) := by
        rw [← hagg]
        exact (lintegral_map (f := fun p : ℝ × (J → ℝ) => ENNReal.ofReal (p.1 ^ ∑ j, (b - c) j) *
          (k * A.indicator (fun u => ENNReal.ofReal (powerProduct (b - c) u)) p.2))
          ((hs.comp measurable_fst).mul (hG.comp measurable_snd)) measurable_gammaJoint).symm
    _ = _ := by
        rw [lintegral_prod_mul hs.aemeasurable hG.aemeasurable,
          lintegral_const_mul _ (hw.indicator hA), lintegral_indicator hA, mul_assoc]

 
noncomputable def powerMean (c d : J → ℝ) : ℝ := ∫ u, powerProduct d u ∂gammaNormalizedLaw c

theorem ae_powerProduct_mem (hc : ∀ j, 0 < c j) (hd : ∀ j, 0 ≤ d j) :
    ∀ᵐ u ∂gammaNormalizedLaw c, 0 < powerProduct d u ∧ powerProduct d u ≤ 1 := by
  filter_upwards [ae_pos_dirichlet hc, ae_le_one_dirichlet hc] with u hu hu1
  exact ⟨powerProduct_pos hu, powerProduct_le_one hd hu hu1⟩

theorem integrable_powerProduct (hc : ∀ j, 0 < c j) (hd : ∀ j, 0 ≤ d j) :
    Integrable (powerProduct d) (gammaNormalizedLaw c) := by
  have := isProbabilityMeasure_gammaNormalizedLaw fun j => (hc j).le
  refine Integrable.of_bound (measurable_powerProduct d).aestronglyMeasurable 1
    ((ae_powerProduct_mem hc hd).mono fun u hu => ?_)
  rw [Real.norm_eq_abs, abs_of_pos hu.1]
  exact hu.2

theorem powerMean_pos (hc : ∀ j, 0 < c j) (hd : ∀ j, 0 ≤ d j) : 0 < powerMean c d := by
  have := isProbabilityMeasure_gammaNormalizedLaw fun j => (hc j).le
  have h := ae_powerProduct_mem hc hd
  have h1 : gammaNormalizedLaw c (Function.support (powerProduct d)) = 1 :=
    (mem_ae_iff_prob_eq_one (measurableSet_support (measurable_powerProduct d))).1
      (h.mono fun u hu => hu.1.ne')
  rw [powerMean, integral_pos_iff_support_of_nonneg_ae (h.mono fun u hu => hu.1.le)
    (integrable_powerProduct hc hd), h1]
  exact one_pos

theorem powerMean_anti {e : J → ℝ} (hc : ∀ j, 0 < c j) (hd : ∀ j, 0 ≤ d j)
    (hde : ∀ j, d j ≤ e j) : powerMean c e ≤ powerMean c d := by
  refine integral_mono_ae (integrable_powerProduct hc fun j => (hd j).trans (hde j))
    (integrable_powerProduct hc hd) ?_
  filter_upwards [ae_pos_dirichlet hc, ae_le_one_dirichlet hc] with u hu hu1
  exact powerProduct_anti hde hu hu1



theorem dirichlet_eq_withDensity [Nonempty J] (hc : ∀ j, 0 < c j) (hcb : ∀ j, c j ≤ b j) :
    gammaNormalizedLaw b = (gammaNormalizedLaw c).withDensity fun u =>
      ENNReal.ofReal (powerProduct (b - c) u / powerMean c (b - c)) := by
  have hb (j : J) : 0 < b j := (hc j).trans_le (hcb j)
  have hd (j : J) : 0 ≤ (b - c) j := sub_nonneg.2 (hcb j)
  obtain ⟨κ, hκ⟩ := exists_dirichlet_density hc hb
  have hZ := powerMean_pos hc hd
  have := isProbabilityMeasure_gammaNormalizedLaw fun j => (hb j).le
  have h1 : κ * ENNReal.ofReal (powerMean c (b - c)) = 1 := by
    have h := hκ univ MeasurableSet.univ
    rw [measure_univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_powerProduct hc hd) ((ae_powerProduct_mem hc hd).mono fun u hu => hu.1.le)] at h
    exact h.symm
  refine Measure.ext fun A hA => ?_
  rw [hκ A hA, withDensity_apply _ hA]
  simp_rw [ENNReal.ofReal_div_of_pos hZ, div_eq_mul_inv]
  rw [lintegral_mul_const _ (measurable_powerProduct _).ennreal_ofReal,
    ← ENNReal.eq_inv_of_mul_eq_one_left h1, mul_comm]

 
theorem ae_density_le {C : J → ℝ} (hc : ∀ j, 0 < c j) (hcb : ∀ j, c j ≤ b j)
    (hbC : ∀ j, b j ≤ C j) : ∀ᵐ u ∂gammaNormalizedLaw c,
      0 ≤ powerProduct (b - c) u / powerMean c (b - c) ∧
        powerProduct (b - c) u / powerMean c (b - c) ≤ (powerMean c (C - c))⁻¹ := by
  have hd (j : J) : 0 ≤ (b - c) j := sub_nonneg.2 (hcb j)
  have hde (j : J) : (b - c) j ≤ (C - c) j := sub_le_sub_right (hbC j) _
  have hZ := powerMean_pos hc hd
  have hZ' := powerMean_pos hc fun j => (hd j).trans (hde j)
  filter_upwards [ae_powerProduct_mem hc hd] with u hu
  refine ⟨(div_pos hu.1 hZ).le, ?_⟩
  rw [div_eq_mul_inv, ← one_mul (powerMean c (C - c))⁻¹]
  exact mul_le_mul hu.2 (inv_anti₀ hZ' (powerMean_anti hc hd hde)) (inv_pos.2 hZ).le zero_le_one



theorem dirichlet_le_smul [Nonempty J] {C : J → ℝ} (hc : ∀ j, 0 < c j) (hcb : ∀ j, c j ≤ b j)
    (hbC : ∀ j, b j ≤ C j) :
    gammaNormalizedLaw b ≤ ENNReal.ofReal (powerMean c (C - c))⁻¹ • gammaNormalizedLaw c := by
  rw [dirichlet_eq_withDensity hc hcb, ← withDensity_const]
  exact withDensity_mono ((ae_density_le hc hcb hbC).mono fun u hu => ENNReal.ofReal_le_ofReal hu.2)



theorem half_tvDist_le_integral_abs {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {f g : Ω → ℝ}
    (hfm : Measurable f) (hf : Integrable f ν) (hg : Integrable g ν) (hf0 : 0 ≤ᵐ[ν] f)
    [IsProbabilityMeasure (ν.withDensity fun y => ENNReal.ofReal (f y))]
    [IsProbabilityMeasure (ν.withDensity fun y => ENNReal.ofReal (g y))] :
    tvDist (ν.withDensity fun y => ENNReal.ofReal (f y))
      (ν.withDensity fun y => ENNReal.ofReal (g y)) / 2 ≤ ∫ y, |f y - g y| ∂ν := by
  refine (Intervention.half_tvDist_withDensity_le hfm.ennreal_ofReal).trans ?_
  have hi : Integrable (fun y => |f y - g y|) ν := (hf.sub hg).abs
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => abs_nonneg _)
    hi.aestronglyMeasurable]
  refine ENNReal.toReal_mono hi.lintegral_lt_top.ne (lintegral_mono_ae (hf0.mono fun y hy => ?_))
  rw [← ENNReal.ofReal_sub _ hy, abs_sub_comm]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {β : ι → J → ℝ}

omit [l.IsCountablyGenerated] in
theorem ae_tendsto_powerProduct (hc : ∀ j, 0 < c j) (h : Tendsto β l (𝓝 b)) :
    ∀ᵐ u ∂gammaNormalizedLaw c,
      Tendsto (fun i => powerProduct (β i - c) u) l (𝓝 (powerProduct (b - c) u)) := by
  filter_upwards [ae_pos_dirichlet hc] with u hu
  refine tendsto_finsetProd _ fun j _ => ?_
  exact (Real.continuous_const_rpow (hu j).ne').tendsto _ |>.comp
    (((tendsto_pi_nhds.1 h) j).sub_const (c j))

 
theorem tendsto_powerMean (hc : ∀ j, 0 < c j) (hcβ : ∀ᶠ i in l, ∀ j, c j ≤ β i j)
    (h : Tendsto β l (𝓝 b)) :
    Tendsto (fun i => powerMean c (β i - c)) l (𝓝 (powerMean c (b - c))) := by
  have := isProbabilityMeasure_gammaNormalizedLaw fun j => (hc j).le
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (.of_forall fun i => (measurable_powerProduct _).aestronglyMeasurable) ?_
    (integrable_const _) (ae_tendsto_powerProduct hc h)
  filter_upwards [hcβ] with i hi
  refine (ae_powerProduct_mem (d := β i - c) hc fun j => sub_nonneg.2 (hi j)).mono
    fun u hu => ?_
  rw [Real.norm_eq_abs, abs_of_pos hu.1]
  exact hu.2




theorem tendsto_tvDist_dirichlet [Nonempty J] (hb : ∀ j, 0 < b j) (h : Tendsto β l (𝓝 b)) :
    Tendsto (fun i => tvDist (gammaNormalizedLaw (β i)) (gammaNormalizedLaw b)) l (𝓝 0) := by
  set c : J → ℝ := fun j => b j / 2 with hcdef
  set C : J → ℝ := fun j => 2 * b j with hCdef
  have hc (j : J) : 0 < c j := half_pos (hb j)
  have hcb (j : J) : c j ≤ b j := by simp only [hcdef]; linarith [hb j]
  have hbC (j : J) : b j ≤ C j := by simp only [hCdef]; linarith [hb j]
  have hj := tendsto_pi_nhds.1 h
  have hcβ : ∀ᶠ i in l, ∀ j, c j ≤ β i j := eventually_all.2 fun j =>
    ((hj j).eventually (lt_mem_nhds (half_lt_self (hb j)))).mono fun i hi => hi.le
  have hβC : ∀ᶠ i in l, ∀ j, β i j ≤ C j := eventually_all.2 fun j =>
    ((hj j).eventually (gt_mem_nhds (by simp only [hCdef]; linarith [hb j]))).mono
      fun i hi => hi.le
  have := isProbabilityMeasure_gammaNormalizedLaw fun j => (hc j).le
  have hlim : Tendsto (fun i => ∫ u, |powerProduct (β i - c) u / powerMean c (β i - c) -
      powerProduct (b - c) u / powerMean c (b - c)| ∂gammaNormalizedLaw c) l (𝓝 0) := by
    have h0 : ∫ _, (0 : ℝ) ∂gammaNormalizedLaw c = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (powerMean c (C - c))⁻¹)
      (.of_forall fun i => (continuous_abs.measurable.comp
        (((measurable_powerProduct _).div_const _).sub
          ((measurable_powerProduct _).div_const _))).aestronglyMeasurable) ?_
      (integrable_const _) ?_
    · filter_upwards [hcβ, hβC] with i hi hi'
      filter_upwards [ae_density_le hc hi hi', ae_density_le hc hcb hbC] with u hu hu'
      rw [Real.norm_eq_abs, abs_abs]
      exact abs_sub_le_of_nonneg_of_le hu.1 hu.2 hu'.1 hu'.2
    · filter_upwards [ae_tendsto_powerProduct hc h] with u hu
      have h2 := (hu.div (tendsto_powerMean hc hcβ h)
        (powerMean_pos hc fun j => sub_nonneg.2 (hcb j)).ne').sub_const
          (powerProduct (b - c) u / powerMean c (b - c))
      rw [sub_self] at h2
      simpa only [abs_zero, Pi.div_apply] using h2.abs
  have hlim2 := hlim.const_mul 2
  rw [mul_zero] at hlim2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim2
    (.of_forall fun i => tvDist_nonneg) ?_
  filter_upwards [hcβ] with i hi
  have hd (j : J) : 0 ≤ (β i - c) j := sub_nonneg.2 (hi j)
  have hd' (j : J) : 0 ≤ (b - c) j := sub_nonneg.2 (hcb j)
  have e1 := dirichlet_eq_withDensity hc hi
  have e2 := dirichlet_eq_withDensity hc hcb
  have : IsProbabilityMeasure ((gammaNormalizedLaw c).withDensity fun u =>
      ENNReal.ofReal (powerProduct (β i - c) u / powerMean c (β i - c))) := by
    rw [← e1]
    exact isProbabilityMeasure_gammaNormalizedLaw fun j => ((hc j).trans_le (hi j)).le
  have : IsProbabilityMeasure ((gammaNormalizedLaw c).withDensity fun u =>
      ENNReal.ofReal (powerProduct (b - c) u / powerMean c (b - c))) := by
    rw [← e2]
    exact isProbabilityMeasure_gammaNormalizedLaw fun j => (hb j).le
  have h3 := half_tvDist_le_integral_abs ((measurable_powerProduct _).div_const _)
    ((integrable_powerProduct hc hd).div_const (powerMean c (β i - c)))
    ((integrable_powerProduct hc hd').div_const (powerMean c (b - c)))
    ((ae_density_le hc hi fun j => le_rfl).mono fun u hu => hu.1)
  rw [e1, e2]
  linarith

end CovarianceLoss.PrintedSteps

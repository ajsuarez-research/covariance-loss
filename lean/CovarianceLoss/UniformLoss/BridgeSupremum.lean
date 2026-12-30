import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import CovarianceLoss.UniformLoss.Supremum















namespace CovarianceLoss.UniformLoss

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.DistributionLimit CovarianceLoss.GaussianInterval CovarianceLoss.Intervention

open scoped ENNReal Topology unitInterval

section Line

variable {g : ℝ → I} {y : I → ℝ}

theorem bddAbove_range_abs_comp (hy : Continuous y) (g : ℝ → I) :
    BddAbove (Set.range fun r : ℚ => |y (g r)|) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hy.continuousOn
  exact ⟨C, by rintro _ ⟨r, rfl⟩; exact hC _ (Set.mem_univ _)⟩

 
theorem abs_le_pathSup_comp (hy : Continuous y) {u : I}
    (hu : u ∈ closure (Set.range fun r : ℚ => g r)) : |y u| ≤ pathSup fun t => y (g t) := by
  have h1 : (Set.range fun r : ℚ => g r) ⊆ {u | |y u| ≤ pathSup fun t => y (g t)} := by
    rintro _ ⟨r, rfl⟩
    exact le_ciSup (f := fun r : ℚ => |y (g r)|) (bddAbove_range_abs_comp hy g) r
  exact closure_minimal h1 (isClosed_le hy.abs continuous_const) hu

 
theorem exists_abs_eq_pathSup_comp (hy : Continuous y) (g : ℝ → I) :
    ∃ u ∈ closure (Set.range fun r : ℚ => g r), |y u| = pathSup fun t => y (g t) := by
  obtain ⟨u, hu, h1⟩ := isClosed_closure.isCompact.exists_isMaxOn
    (s := closure (Set.range fun r : ℚ => g r)) ⟨g (0 : ℚ), subset_closure ⟨0, rfl⟩⟩
    hy.abs.continuousOn
  exact ⟨u, hu, le_antisymm (abs_le_pathSup_comp hy hu)
    (ciSup_le fun r => h1 (subset_closure ⟨r, rfl⟩))⟩



theorem finite_pathSup_line {x h : I → ℝ} (hx : Continuous x) (hh : Continuous h)
    (h0 : ∀ u, 0 ≤ h u) (hz : ∀ u, h u = 0 → x u = 0) (g : ℝ → I) {c : ℝ} (hc : 0 < c) :
    {z : ℝ | pathSup (fun t => x (g t) + h (g t) * z) = c}.Finite := by
  set A := {z : ℝ | pathSup (fun t => x (g t) + h (g t) * z) = c} with hA
  have hy (z : ℝ) : Continuous fun u => x u + h u * z := hx.add (hh.mul continuous_const)
  have key : ∀ z ∈ A, (∀ w, z < w → w ∉ A) ∨ ∀ w, w < z → w ∉ A := by
    intro z hzA
    obtain ⟨u, hu, h1⟩ := exists_abs_eq_pathSup_comp (hy z) g
    have h2 : |x u + h u * z| = c := h1.trans hzA
    have h3 : 0 < h u := (h0 u).lt_of_ne fun h3 => by
      rw [← h3, hz u h3.symm, zero_mul, add_zero, abs_zero] at h2
      exact hc.ne h2
    have h4 (w : ℝ) (hw : w ∈ A) : |x u + h u * w| ≤ c :=
      (abs_le_pathSup_comp (hy w) hu).trans_eq hw
    rcases abs_eq hc.le |>.1 h2 with h5 | h5
    · refine Or.inl fun w hw hwA => ?_
      have h6 := (abs_le.1 (h4 w hwA)).2
      nlinarith [mul_lt_mul_of_pos_left hw h3]
    · refine Or.inr fun w hw hwA => ?_
      have h6 := (abs_le.1 (h4 w hwA)).1
      nlinarith [mul_lt_mul_of_pos_left hw h3]
  have h1 : {z ∈ A | ∀ w, z < w → w ∉ A}.Subsingleton := fun z hz w hw =>
    le_antisymm (not_lt.1 fun h => hw.2 z h hz.1) (not_lt.1 fun h => hz.2 w h hw.1)
  have h2 : {z ∈ A | ∀ w, w < z → w ∉ A}.Subsingleton := fun z hz w hw =>
    le_antisymm (not_lt.1 fun h => hz.2 w h hw.1) (not_lt.1 fun h => hw.2 z h hz.1)
  refine (h1.finite.union h2.finite).subset fun z hz => ?_
  exact (key z hz).imp (fun h => ⟨hz, h⟩) fun h => ⟨hz, h⟩

end Line

section Bridge

variable {Ω : Type*} [MeasurableSpace Ω] {Pβ : Measure Ω} {β : I → Ω → ℝ}

 
noncomputable def midpoint : I := ⟨1 / 2, by norm_num, by norm_num⟩

 
noncomputable def tent (u : I) : ℝ := 2 * min (u : ℝ) (1 - u)

theorem continuous_tent : Continuous tent :=
  (continuous_subtypeVal.min (continuous_const.sub continuous_subtypeVal)).const_mul 2

theorem tent_nonneg (u : I) : 0 ≤ tent u :=
  mul_nonneg zero_le_two (le_min u.2.1 (sub_nonneg.2 u.2.2))

theorem eq_zero_or_one_of_tent (u : I) (h : tent u = 0) : u = 0 ∨ u = 1 := by
  rw [tent, mul_eq_zero, or_iff_right (two_ne_zero' ℝ)] at h
  rcases min_choice (u : ℝ) (1 - u) with h1 | h1
  · exact Or.inl (Subtype.ext (h1.symm.trans h))
  · exact Or.inr (Subtype.ext (by
      have h2 := h1.symm.trans h
      change (u : ℝ) = 1
      linarith))

 
noncomputable def offMidpoint (β : I → Ω → ℝ) (u : I) (ω : Ω) : ℝ :=
  β u ω - tent u * β midpoint ω

theorem indepFun_offMidpoint (hβ : IsBridge β Pβ) :
    IndepFun (fun ω u => offMidpoint β u ω) (fun ω (_ : Unit) => β midpoint ω) Pβ := by
  have := hβ.isProbabilityMeasure
  have hL (u : I) : MemLp (β u) 2 Pβ := hβ.memLp_two u
  refine IsGaussianProcess.indepFun_of_covariance_eq_zero (X := offMidpoint β)
    (Y := fun _ => β midpoint) ?_
    (fun u => ((hβ.measurable u).sub ((hβ.measurable _).const_mul _)).aemeasurable)
    (fun _ => (hβ.measurable _).aemeasurable) fun u _ => ?_
  · classical
    refine hβ.isGaussianProcess.of_isGaussianProcess fun t => ?_
    rcases t with u | v
    · exact ⟨{u, midpoint},
        { toFun := fun x => x ⟨u, by simp⟩ - tent u * x ⟨midpoint, by simp⟩
          map_add' := fun x y => by
            simp only [Pi.add_apply]
            ring
          map_smul' := fun c x => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            ring }, fun ω => rfl⟩
    · exact ⟨{midpoint},
        { toFun := fun x => x ⟨midpoint, by simp⟩
          map_add' := fun x y => rfl
          map_smul' := fun c x => rfl }, fun ω => rfl⟩
  · have h1 := covariance_fun_sub_left (hL u) ((hL midpoint).const_mul (tent u)) (hL midpoint)
    refine h1.trans ?_
    rw [covariance_const_mul_left]
    have h2 : cov[fun ω => β u ω, fun ω => β midpoint ω; Pβ] =
        min (u : ℝ) (midpoint : ℝ) - u * midpoint := hβ.covariance_eq u midpoint
    have h3 : cov[fun ω => β midpoint ω, fun ω => β midpoint ω; Pβ] =
        min (midpoint : ℝ) (midpoint : ℝ) - midpoint * midpoint :=
      hβ.covariance_eq midpoint midpoint
    rw [h2, h3, min_self, tent]
    have h4 : (midpoint : ℝ) = 1 / 2 := rfl
    rw [h4]
    rcases le_total (u : ℝ) (1 / 2) with h5 | h5
    · rw [min_eq_left h5, min_eq_left (by linarith)]
      ring
    · rw [min_eq_right h5, min_eq_right (by linarith)]
      ring

 
theorem ae_bridge_endpoints (hβ : IsBridge β Pβ) : ∀ᵐ ω ∂Pβ, β 0 ω = 0 ∧ β 1 ω = 0 := by
  have key {u : I} (hu : (u : ℝ) * (1 - u) = 0) : ∀ᵐ ω ∂Pβ, β u ω = 0 := by
    have h1 := HarmonicRule.map_bridge_eval hβ u
    rw [hu, Real.toNNReal_zero, gaussianReal_zero_var] at h1
    refine ae_of_ae_map (p := fun x : ℝ => x = 0) (hβ.measurable u).aemeasurable ?_
    rw [h1, ae_dirac_eq]
    exact rfl
  exact (key (u := 0) (by simp)).and (key (u := 1) (by simp))

 
theorem nullSingletonClass_map_bridge (hβ : IsBridge β Pβ) {u : I} (h0 : 0 < (u : ℝ))
    (h1 : (u : ℝ) < 1) : NullSingletonClass (Pβ.map (β u)) := by
  rw [HarmonicRule.map_bridge_eval hβ u]
  exact nullSingletonClass_gaussianReal
    (Real.toNNReal_pos.2 (mul_pos h0 (sub_pos.2 h1))).ne'



theorem measure_pathSup_bridge_eq (hβ : IsBridge β Pβ) (g : ℝ → I) {r₀ : ℚ}
    (h0 : 0 < (g r₀ : ℝ)) (h1 : (g r₀ : ℝ) < 1) (c : ℝ) :
    Pβ {ω | pathSup (fun t => β (g t) ω) = c} = 0 := by
  have := hβ.isProbabilityMeasure
  rcases lt_trichotomy c 0 with hc | hc | hc
  · have h2 : {ω | pathSup (fun t => β (g t) ω) = c} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
      have h3 : 0 ≤ pathSup (fun t => β (g t) ω) := Real.iSup_nonneg fun r => abs_nonneg _
      rw [Set.mem_ofPred_eq] at hω
      linarith
    rw [h2, measure_empty]
  · have := nullSingletonClass_map_bridge hβ h0 h1
    have h2 : Pβ (β (g r₀) ⁻¹' {0}) = 0 := by
      rw [← Measure.map_apply (hβ.measurable _) (measurableSet_singleton _)]
      exact measure_singleton _
    refine measure_mono_null (fun ω hω => ?_) h2
    have h3 : |β (g r₀) ω| ≤ pathSup fun t => β (g t) ω :=
      le_ciSup (f := fun r : ℚ => |β (g r) ω|)
        (bddAbove_range_abs_comp (hβ.continuous ω) g) r₀
    rw [Set.mem_ofPred_eq] at hω
    rw [hω, hc] at h3
    exact abs_eq_zero.1 (le_antisymm h3 (abs_nonneg _))
  · have hm1 : Measurable fun ω u => offMidpoint β u ω := Measurable.of_eval fun u =>
      (hβ.measurable u).sub ((hβ.measurable _).const_mul _)
    have hm2 : Measurable fun ω (_ : Unit) => β midpoint ω :=
      Measurable.of_eval fun _ => hβ.measurable _
    let A : Set ((I → ℝ) × (Unit → ℝ)) :=
      {p | pathSup (fun t => p.1 (g t) + tent (g t) * p.2 ()) = c}
    have hA : MeasurableSet A := by
      refine measurableSet_eq_fun (measurable_pathSup.comp (Measurable.of_eval fun t => ?_))
        measurable_const
      exact ((measurable_pi_apply (g t)).comp measurable_fst).add
        (((measurable_pi_apply ()).comp measurable_snd).const_mul _)
    have h2 := (indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable).1
      (indepFun_offMidpoint hβ)
    have h3 : {ω | pathSup (fun t => β (g t) ω) = c} =
        (fun ω => ((fun u => offMidpoint β u ω), fun _ : Unit => β midpoint ω)) ⁻¹' A := by
      ext ω
      change _ ↔ pathSup (fun t => offMidpoint β (g t) ω + tent (g t) * β midpoint ω) = c
      simp only [offMidpoint, sub_add_cancel]
      rfl
    rw [h3, ← Measure.map_apply (hm1.prodMk hm2) hA, h2, Measure.map_prod_map _ _ hm1 hm2,
      Measure.map_apply (hm1.prodMap hm2) hA,
      Measure.measure_prod_null ((hm1.prodMap hm2) hA)]
    have := nullSingletonClass_map_bridge hβ (u := midpoint) (by norm_num [midpoint])
      (by norm_num [midpoint])
    filter_upwards [ae_bridge_endpoints hβ] with ω hω
    have hx : Continuous fun u => offMidpoint β u ω :=
      (hβ.continuous ω).sub (continuous_tent.mul continuous_const)
    have h4 := finite_pathSup_line hx continuous_tent tent_nonneg (fun u hu => by
      rcases eq_zero_or_one_of_tent u hu with rfl | rfl
      · rw [offMidpoint, hu, hω.1, zero_mul, sub_zero]
      · rw [offMidpoint, hu, hω.2, zero_mul, sub_zero]) g hc
    have h5 := h4.measure_zero (Pβ.map (β midpoint))
    rw [Measure.map_apply (hβ.measurable _) h4.measurableSet] at h5
    exact h5

variable {E : Type*} [MeasurableSpace E] {f : E → ℝ}



theorem measure_iSup_bridge_eq (hβ : IsBridge β Pβ) (hf : Measurable f) (P : Measure E)
    [IsProbabilityMeasure P] {t₀ : ℝ} (h0 : 0 < P.real {x | f x ≤ t₀})
    (h1 : P.real {x | f x ≤ t₀} < 1) (c : ℝ) :
    Pβ {ω | ⨆ t : ℝ, |β (featureLevel P f t) ω| = c} = 0 := by
  obtain ⟨u, hu, h2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset (a := t₀)).1
    ((tendsto_real_le_nhdsGT hf P t₀).eventually_lt_const h1)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (Set.mem_Ioi.1 hu)
  have h3 : P.real {x | f x ≤ t₀} ≤ P.real {x | f x ≤ (r : ℝ)} :=
    measureReal_mono fun x (hx : f x ≤ t₀) => hx.trans hr1.le
  have h4 := measure_pathSup_bridge_eq hβ (featureLevel P f) (r₀ := r) (h0.trans_le h3)
    (h2 ⟨hr1, hr2⟩) c
  simpa only [pathSup_bridge hβ hf] using h4

 
theorem continuous_cdf_iSup_bridge (hβ : IsBridge β Pβ) (hf : Measurable f) (P : Measure E)
    [IsProbabilityMeasure P] {t₀ : ℝ} (h0 : 0 < P.real {x | f x ≤ t₀})
    (h1 : P.real {x | f x ≤ t₀} < 1) :
    Continuous (cdf (Pβ.map fun ω => ⨆ t : ℝ, |β (featureLevel P f t) ω|)) := by
  have := hβ.isProbabilityMeasure
  have hm : Measurable fun ω => ⨆ t : ℝ, |β (featureLevel P f t) ω| := by
    have h2 : Measurable fun ω => pathSup fun t => β (featureLevel P f t) ω :=
      measurable_pathSup.comp (Measurable.of_eval fun t => hβ.measurable _)
    simpa only [pathSup_bridge hβ hf] using h2
  have : IsProbabilityMeasure (Pβ.map fun ω => ⨆ t : ℝ, |β (featureLevel P f t) ω|) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have : NullSingletonClass (Pβ.map fun ω => ⨆ t : ℝ, |β (featureLevel P f t) ω|) := ⟨fun c => by
    rw [Measure.map_apply hm (measurableSet_singleton c)]
    exact measure_iSup_bridge_eq hβ hf P h0 h1 c⟩
  exact SpectralCollapse.continuous_cdf_of_nullSingletonClass _

end Bridge

end CovarianceLoss.UniformLoss

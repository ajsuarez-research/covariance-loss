import CovarianceLoss.DistributionLimit.LevelCoupling
import CovarianceLoss.DistributionLimit.PosteriorPath
import CovarianceLoss.UniformLoss.PathCoupling
import CovarianceLoss.UniformLoss.PointwiseLoss
















namespace CovarianceLoss.GaussianInterval.HarmonicRule

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.DistributionLimit CovarianceLoss.UniformLoss CovarianceLoss.Intervention

open scoped ENNReal Topology unitInterval

universe u v

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

section StandardBorel

variable {H E : Type u} [MeasurableSpace H] [MeasurableSpace E]

theorem standardBorel_label [hH : StandardBorelSpace H] [hE : StandardBorelSpace E] (i : ℕ) :
    StandardBorelSpace (Label H E i) := by
  cases i with
  | zero => exact hH
  | succ i => exact hE

theorem standardBorel_coupledPath [StandardBorelSpace H] [StandardBorelSpace E] [Nonempty E] :
    StandardBorelSpace (CoupledPath H E) := by
  have h : ∀ i, StandardBorelSpace (State H E (ProbabilityMeasure E) i) := fun i => by
    have := standardBorel_label (H := H) (E := E) i
    exact StandardBorelSpace.prod
  exact StandardBorelSpace.pi_countable

end StandardBorel

section Path

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a) {f : E → ℝ}

 
noncomputable def limitPath (n : ℕ) (x : Fin n → E) (f : E → ℝ) (y : ℕ → E) (t : ℝ) : ℝ :=
  √n * ((R.posteriorMean ha n x y).real {z | f z ≤ t} - (R.opinion n x).real {z | f z ≤ t})

theorem measurable_limitPath (n : ℕ) (x : Fin n → E) (hf : Measurable f) :
    Measurable (R.limitPath ha n x f) :=
  Measurable.of_eval fun _ => (((R.posteriorMean ha n x).measurable_coe
    (measurableSet_le hf measurable_const)).ennreal_toReal.sub_const _).const_mul _

theorem tendsto_limitPath_nhdsGT (n : ℕ) (x : Fin n → E) (hf : Measurable f) (y : ℕ → E) (t : ℝ) :
    Tendsto (R.limitPath ha n x f y) (𝓝[>] t) (𝓝 (R.limitPath ha n x f y t)) :=
  ((tendsto_real_le_nhdsGT hf _ t).sub (tendsto_real_le_nhdsGT hf _ t)).const_mul _

 
theorem measure_lt_limitDist_le (n : ℕ) (x : Fin n → E) (hf : Measurable f) {ε : ℝ} (hε : 0 < ε) :
    R.jointLaw ha n x {ω | ε < √n * thresholdDist f (R.limitLaw ha n x ω)
        (initialMeasure (Fin n → E) E ω)} ≤
      ENNReal.ofReal ((∫ ω, n * thresholdDist f (R.limitLaw ha n x ω)
        (initialMeasure (Fin n → E) E ω) ^ 2 ∂R.jointLaw ha n x) / ε ^ 2) := by
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := R.jointLaw ha n x)
    (ae_of_all _ fun ω => show 0 ≤ n * thresholdDist f (R.limitLaw ha n x ω)
      (initialMeasure (Fin n → E) E ω) ^ 2 by positivity)
    (R.integrable_sq_limitDist ha n x hf) (ε ^ 2)
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω => ?_) (sq_nonneg ε)) h1
  have h3 : ε < √n * thresholdDist f (R.limitLaw ha n x ω)
    (initialMeasure (Fin n → E) E ω) := hω
  have h2 := pow_le_pow_left₀ hε.le h3.le 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at h2
  exact h2

end Path

section Coupling

variable {Ω : Type v} [MeasurableSpace Ω] {Pβ : Measure Ω} {β : I → Ω → ℝ}







theorem exists_limitPath_within (hβ : IsBridge β Pβ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ δ w : ℝ, 0 < s₀ ∧ 0 < δ ∧ 0 < w ∧
      ∀ {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
        (R : HarmonicRule E a) (ha : 0 < a) (n : ℕ) (x : Fin n → E) (f : E → ℝ) (P : Measure E)
        [IsProbabilityMeasure P], Measurable f → s₀ ≤ a + n → 1 - δ ≤ √(n / (a + n)) →
          thresholdDist f (R.opinion n x) P ≤ δ →
          (∀ t, R.featureLoss (thresholdFeature f t) n x ≤ w) →
            PathsWithin Pβ (fun ω t => β (featureLevel P f t) ω) (continuation (R.future n) x)
              (R.limitPath ha n x f) ε := by
  have := hβ.isProbabilityMeasure
  obtain ⟨s₀, δ, hs₀, hδ, h⟩ := exists_level_coupling_of_close.{u, v} hβ (half_pos hε)
  refine ⟨max s₀ ((230400 / ε ^ 3) ^ 2), δ, (ε ^ 3 / 230496) ^ 3, lt_max_of_lt_left hs₀, hδ,
    by positivity, fun {E} _ _ _ {a} R ha n x f P _ hf hs hcδ hP hw => ?_⟩
  have hs1 : 0 < a + n := by positivity
  obtain ⟨π₁, hπ₁, h1, h2, h3⟩ := h (a + n) hs1 ((le_max_left _ _).trans hs) (R.opinion n x) f hf
  have h4 := h3 (featureLevel P f) (fun t => (le_thresholdDist f _ _ t).trans hP)
    (√(n / (a + n))) (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 (by
      rw [div_le_one hs1]
      linarith)) hcδ (fun _ => 0) (fun t => by rw [abs_zero]; exact hδ.le)
  have := standardBorel_coupledPath (H := Fin n → E) (E := E)
  have : Nonempty (CoupledPath (Fin n → E) E) := (R.jointLaw ha n x).nonempty_of_neZero
  obtain ⟨π₂, hπ₂, h5, h6, h7⟩ := exists_coupling_eq π₁ (R.jointLaw ha n x) measurable_snd
    (measurable_latent 0) (h2.trans (R.map_latent_zero ha n x).symm)
  let g : (Ω × ProbabilityMeasure E) × CoupledPath (Fin n → E) E → Ω × (ℕ → E) := fun z =>
    (z.1.1, observations z.2)
  have hg : Measurable g :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_observations.comp measurable_snd)
  let S : Set (Ω × (ℕ → E)) :=
    {z | ∃ t, ε < |R.limitPath ha n x f z.2 t - β (featureLevel P f t) z.1|}
  have hS : MeasurableSet S := by
    refine measurableSet_exists_lt (h := fun (z : Ω × (ℕ → E)) t =>
      |R.limitPath ha n x f z.2 t - β (featureLevel P f t) z.1|) (fun t => ?_) (fun z t => ?_) ε
    · exact (((measurable_pi_iff.1 (R.measurable_limitPath ha n x hf) t).comp measurable_snd).sub
        ((hβ.measurable _).comp measurable_fst)).norm
    · exact ((R.tendsto_limitPath_nhdsGT ha n x hf z.2 t).sub
        (((hβ.continuous z.1).tendsto _).comp (tendsto_featureLevel_nhdsGT hf P t))).abs
  let S₁ : Set (Ω × ProbabilityMeasure E) := {z | ∃ t, ε / 2 < |√(n / (a + n)) *
    levelPath (a + n) (R.opinion n x) f z.2 t + 0 - β (featureLevel P f t) z.1|}
  let S₂ : Set (CoupledPath (Fin n → E) E) := {ω | ε / 2 < √n *
    thresholdDist f (R.limitLaw ha n x ω) (initialMeasure (Fin n → E) E ω)}
  have hsub : g ⁻¹' S ⊆ (Prod.fst ⁻¹' S₁ ∪ Prod.snd ⁻¹' S₂) ∪
      {z : (Ω × ProbabilityMeasure E) × CoupledPath (Fin n → E) E | ¬ z.1.2 = latent 0 z.2} := by
    rintro z ⟨t, ht⟩
    by_contra hz
    simp only [Set.mem_union, not_or] at hz
    obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
    have h8 : z.1.2 = latent 0 z.2 := not_not.1 hz3
    have h9 : |√(n / (a + n)) * levelPath (a + n) (R.opinion n x) f z.1.2 t + 0 -
        β (featureLevel P f t) z.1.1| ≤ ε / 2 := not_lt.1 fun h => hz1 ⟨t, h⟩
    have h10 : √n * thresholdDist f (R.limitLaw ha n x z.2) (initialMeasure (Fin n → E) E z.2) ≤
        ε / 2 := not_lt.1 hz2
    have h11 := sqrt_div_mul_levelPath hs1 (Nat.cast_nonneg n) (R.opinion n x) f z.1.2
      ((R.opinion n x).real {y | f y ≤ t}) t
    rw [sub_self, mul_zero] at h11
    rw [h11, h8] at h9
    have h12 := (mul_le_mul_of_nonneg_left (le_thresholdDist f (R.limitLaw ha n x z.2)
      (initialMeasure (Fin n → E) E z.2) t) (Real.sqrt_nonneg n)).trans h10
    rw [← abs_of_nonneg (Real.sqrt_nonneg (n : ℝ)), ← abs_mul] at h12
    have h13 := (abs_add_le _ _).trans (add_le_add h9 h12)
    rw [add_halves] at h13
    refine absurd ht (not_lt.2 (le_trans (le_of_eq (congrArg _ ?_)) h13))
    change √n * ((R.limitLaw ha n x z.2).real {y | f y ≤ t} - (R.opinion n x).real {y | f y ≤ t}) -
      β (featureLevel P f t) z.1.1 = _
    change _ = √n * ((initialMeasure (Fin n → E) E z.2).real {y | f y ≤ t} -
      (R.opinion n x).real {y | f y ≤ t}) - β (featureLevel P f t) z.1.1 + _
    ring
  have h8 : π₂ {z : (Ω × ProbabilityMeasure E) × CoupledPath (Fin n → E) E |
      ¬ z.1.2 = latent 0 z.2} = 0 := h7
  have h9 : ∫ ω, n * thresholdDist f (R.limitLaw ha n x ω) (initialMeasure (Fin n → E) E ω) ^ 2
      ∂R.jointLaw ha n x ≤ ε ^ 3 / 8 := by
    refine (R.integral_thresholdDist_le ha n x hf hw).trans ?_
    have h10 : ((ε ^ 3 / 230496) ^ 3) ^ (1 / 3 : ℝ) = ε ^ 3 / 230496 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have h11 : 230400 / ε ^ 3 ≤ √(a + n) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 230400 / ε ^ 3)]
      exact Real.sqrt_le_sqrt ((le_max_right _ _).trans hs)
    have h12 : 14400 / √(a + n) ≤ ε ^ 3 / 16 := by
      rw [div_le_iff₀ (Real.sqrt_pos.2 hs1)]
      rw [div_le_iff₀ (by positivity)] at h11
      nlinarith
    rw [h10]
    linarith
  refine ⟨π₂.map g, (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance,
    ?_, ?_, ?_⟩
  · rw [← h1, ← h5, Measure.fst, Measure.fst, Measure.fst, Measure.map_map measurable_fst hg,
      Measure.map_map measurable_fst measurable_fst]
    rfl
  · rw [← R.jointLaw_observations ha n x, ← h6, Measure.snd, Measure.snd,
      Measure.map_map measurable_snd hg, Measure.map_map measurable_observations measurable_snd]
    rfl
  · change π₂.map g S ≤ _
    rw [Measure.map_apply hg hS]
    calc π₂ (g ⁻¹' S) ≤ (π₂ (Prod.fst ⁻¹' S₁) + π₂ (Prod.snd ⁻¹' S₂)) + 0 := by
          rw [← h8]
          exact (measure_mono hsub).trans ((measure_union_le _ _).trans
            (add_le_add (measure_union_le _ _) le_rfl))
      _ ≤ (ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2)) + 0 := by
          refine add_le_add (add_le_add ((measure_preimage_fst_le h5 S₁).trans h4)
            ((measure_preimage_snd_le h6 S₂).trans
              ((R.measure_lt_limitDist_le ha n x hf (half_pos hε)).trans
                (ENNReal.ofReal_le_ofReal ?_)))) le_rfl
          rw [div_le_iff₀ (by positivity)]
          refine h9.trans (le_of_eq ?_)
          ring
      _ = ENNReal.ofReal ε := by
          rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end Coupling

end CovarianceLoss.GaussianInterval.HarmonicRule

import CovarianceLoss.GaussianInterval.LocalCoverage
import CovarianceLoss.GaussianInterval.TiltedLimit













namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter AsymptoticStatistics
open scoped ENNReal NNReal Topology

section Likelihood

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {g : E → ℝ}
  {B : ℝ}

omit [IsProbabilityMeasure P] in
theorem IsBoundedScore.likelihood_pos (hg : IsBoundedScore P g B) {n : ℕ} {h : ℝ}
    (hn : 4 * (h ^ 2 * B ^ 2) ≤ n) (x : Fin n → E) : 0 < likelihood g (h * (√n)⁻¹) n x := by
  have h1 : |2 * h * (√(n : ℝ))⁻¹| * B ≤ 1 := local_scale_le (by linarith)
  refine Finset.prod_pos fun i _ => ?_
  have h2 : |h * (√(n : ℝ))⁻¹ * g (x i)| ≤ |h * (√(n : ℝ))⁻¹| * B := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hg.bound _) (abs_nonneg _)
  have h3 : |2 * h * (√(n : ℝ))⁻¹| = 2 * |h * (√(n : ℝ))⁻¹| := by
    rw [mul_assoc, abs_mul, abs_two]
  rw [h3] at h1
  linarith [(abs_le.mp h2).1]

private theorem scale_bound {n : ℕ} {h : ℝ} (hn : 4 * (h ^ 2 * B ^ 2) ≤ n) : h ^ 2 * B ^ 2 ≤ n := by
  have : 0 ≤ h ^ 2 * B ^ 2 := by positivity
  linarith

 
theorem IsBoundedScore.pi_localTilt_eq_exp_log (hg : IsBoundedScore P g B) {n : ℕ} {h : ℝ}
    (hn : 4 * (h ^ 2 * B ^ 2) ≤ n) :
    (Measure.pi fun _ : Fin n => localTilt P g n h) =
      (Measure.pi fun _ : Fin n => P).withDensity fun x =>
        ENNReal.ofReal (Real.exp (Real.log (likelihood g (h * (√n)⁻¹) n x))) := by
  simp only [localTilt]
  rw [hg.pi_scoreTilt (local_scale_le (scale_bound hn)) n]
  congr 1
  funext x
  rw [Real.exp_log (hg.likelihood_pos hn x)]

 
theorem IsBoundedScore.lintegral_exp_log_sq_le (hg : IsBoundedScore P g B) {n : ℕ} {h : ℝ}
    (hn : 4 * (h ^ 2 * B ^ 2) ≤ n) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (Real.log (likelihood g (h * (√n)⁻¹) n x)) ^ 2)
      ∂(Measure.pi fun _ : Fin n => P) ≤ ENNReal.ofReal (Real.exp (h ^ 2)) := by
  have h1 := hg.lintegral_likelihood_sq (local_scale_le (scale_bound hn)) n
  refine (le_of_eq ?_).trans (h1.le.trans (ENNReal.ofReal_le_ofReal (one_add_sq_pow_le_exp h n)))
  refine lintegral_congr fun x => ?_
  rw [Real.exp_log (hg.likelihood_pos hn x), ENNReal.rpow_two,
    ← ENNReal.ofReal_pow (hg.likelihood_pos hn x).le]

end Likelihood

section Model

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {g : E → ℝ}
  {B : ℝ} {K : ℝ≥0} {Y : ∀ n, (Fin n → E) → ℝ} {μ : ∀ n, (Fin n → E) → fourthMomentBall K}
  {ns : ℕ → ℕ} {ρ : ProbabilityMeasure (ℝ × ℝ × fourthMomentBall K)}

 
theorem IsBoundedScore.map_fst_joint_limit (hg : IsBoundedScore P g B)
    (hY : ∀ n, Measurable (Y n)) (hμ : ∀ n, Measurable (μ n)) (hns : Tendsto ns atTop atTop)
    (hlim : Tendsto (fun k => ((Measure.pi fun _ : Fin (ns k) => P).map fun x =>
      (scoreSum g (ns k) x, Y (ns k) x, μ (ns k) x)).toProbabilityMeasure) atTop (𝓝 ρ)) :
    (ρ : Measure (ℝ × ℝ × fourthMomentBall K)).map Prod.fst = gaussianReal 0 1 :=
  map_fst_limit (P := fun k => Measure.pi fun _ : Fin (ns k) => P)
    (T := fun k => scoreSum g (ns k)) (Y := fun k => Y (ns k)) (μ := fun k => μ (ns k))
    (fun _ => measurable_scoreSum hg.measurable _) (fun _ => hY _) (fun _ => hμ _) hlim
    (hg.tendsto_scoreSum.comp hns)




theorem IsBoundedScore.weakConverges_joint_localTilt (hg : IsBoundedScore P g B)
    (hY : ∀ n, Measurable (Y n)) (hμ : ∀ n, Measurable (μ n)) (hns : Tendsto ns atTop atTop)
    (hlim : Tendsto (fun k => ((Measure.pi fun _ : Fin (ns k) => P).map fun x =>
      (scoreSum g (ns k) x, Y (ns k) x, μ (ns k) x)).toProbabilityMeasure) atTop (𝓝 ρ)) (h : ℝ) :
    WeakConverges (fun k => (Measure.pi fun _ : Fin (ns k) => localTilt P g (ns k) h).map fun x =>
      (scoreSum g (ns k) x, Y (ns k) x, μ (ns k) x))
      (shiftLaw (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) Prod.fst h) := by
  have hprob := isProbabilityMeasure_shiftLaw measurable_fst
    (hg.map_fst_joint_limit hY hμ hns hlim) h
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hns.eventually
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (4 * (h ^ 2 * B ^ 2))))
  have hn : ∀ k, 4 * (h ^ 2 * B ^ 2) ≤ (ns (k + k₀) : ℝ) := fun k => hk₀ _ (Nat.le_add_left _ _)
  have : ∀ k, IsProbabilityMeasure (localTilt P g (ns (k + k₀)) h) := fun k =>
    hg.isProbabilityMeasure_localTilt (scale_bound (hn k))
  have hsub : Tendsto (fun k => ns (k + k₀)) atTop atTop := hns.comp (tendsto_add_atTop_nat k₀)
  have h1 := weakConverges_tilted (P := fun k => Measure.pi fun _ : Fin (ns (k + k₀)) => P)
    (Q := fun k => Measure.pi fun _ : Fin (ns (k + k₀)) => localTilt P g (ns (k + k₀)) h)
    (X := fun k x => (scoreSum g (ns (k + k₀)) x, Y (ns (k + k₀)) x, μ (ns (k + k₀)) x))
    (ℓ := fun k x => Real.log (likelihood g (h * (√(ns (k + k₀) : ℝ))⁻¹) (ns (k + k₀)) x))
    (φ := fun z => h * z.1 - h ^ 2 / 2) (ρ := ρ) (C := Real.exp (h ^ 2))
    (fun k => (measurable_scoreSum hg.measurable _).prodMk ((hY _).prodMk (hμ _)))
    (fun k => Real.measurable_log.comp (measurable_likelihood hg.measurable _ _)) (by fun_prop)
    ((tendsto_add_atTop_iff_nat k₀).2 hlim)
    (fun δ hδ => (hg.tendsto_measure_log_likelihood h hδ).comp hsub)
    (fun k => hg.pi_localTilt_eq_exp_log (hn k)) (Real.exp_pos _).le
    (fun k => hg.lintegral_exp_log_sq_le (hn k)) (by
      have h2 := hprob.measure_univ
      rwa [shiftLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h2)
  exact fun F => (tendsto_add_atTop_iff_nat k₀).1 (h1 F)

omit [IsProbabilityMeasure P] in
private theorem measurable_joint (hg : IsBoundedScore P g B) (hY : ∀ n, Measurable (Y n))
    (hμ : ∀ n, Measurable (μ n)) (n : ℕ) :
    Measurable fun x : Fin n → E => (scoreSum g n x, Y n x, μ n x) :=
  (measurable_scoreSum hg.measurable n).prodMk ((hY n).prodMk (hμ n))

private theorem eventually_isProbabilityMeasure_joint (hg : IsBoundedScore P g B)
    (hns : Tendsto ns atTop atTop) (h : ℝ) :
    ∀ᶠ k in atTop, IsProbabilityMeasure
      ((Measure.pi fun _ : Fin (ns k) => localTilt P g (ns k) h).map fun x =>
        (scoreSum g (ns k) x, Y (ns k) x, μ (ns k) x)) := by
  filter_upwards [hns.eventually ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (h ^ 2 * B ^ 2))] with k hk
  have := hg.isProbabilityMeasure_localTilt hk
  infer_instance




theorem ae_ae_shiftLaw_continuousAt_lawQuantile
    (ρ : ProbabilityMeasure (ℝ × ℝ × fourthMomentBall K)) :
    ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), ∀ h : ℝ,
      ∀ᵐ z ∂(shiftLaw (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) Prod.fst h),
        ContinuousAt (lawQuantile ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ)) ((1 + u) / 2) ∧
          ContinuousAt (lawQuantile ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ))
            ((1 - u) / 2) := by
  have hμlim : Measurable fun z : ℝ × ℝ × fourthMomentBall K =>
      (z.2.2 : ProbabilityMeasure ℝ) :=
    measurable_subtypeVal.comp (measurable_snd.comp measurable_snd)
  filter_upwards [ae_ae_continuousAt_lawQuantile
    (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) hμlim] with u hu h
  have hac : shiftLaw (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) Prod.fst h ≪
      (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) := withDensity_absolutelyContinuous _ _
  exact hac.ae_le hu




theorem IsBoundedScore.ae_weakConverges_intervalPair (hg : IsBoundedScore P g B)
    (hY : ∀ n, Measurable (Y n)) (hμ : ∀ n, Measurable (μ n)) (hns : Tendsto ns atTop atTop)
    (hlim : Tendsto (fun k => ((Measure.pi fun _ : Fin (ns k) => P).map fun x =>
      (scoreSum g (ns k) x, Y (ns k) x, μ (ns k) x)).toProbabilityMeasure) atTop (𝓝 ρ)) :
    ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), ∀ h : ℝ, WeakConverges
      (fun k => (Measure.pi fun _ : Fin (ns k) => localTilt P g (ns k) h).map fun x =>
        (Y (ns k) x + lawMidpoint ((μ (ns k) x : ProbabilityMeasure ℝ) : Measure ℝ) u - h,
          lawHalfWidth ((μ (ns k) x : ProbabilityMeasure ℝ) : Measure ℝ) u))
      ((shiftLaw (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) Prod.fst h).map
        (intervalPair K h u)) := by
  filter_upwards [ae_ae_shiftLaw_continuousAt_lawQuantile ρ, ae_restrict_mem measurableSet_Ioo]
    with u hu hu01 h
  have hprob := isProbabilityMeasure_shiftLaw measurable_fst
    (hg.map_fst_joint_limit hY hμ hns hlim) h
  have h1 := weakConverges_intervalPair (eventually_isProbabilityMeasure_joint hg hns h)
    (hg.weakConverges_joint_localTilt hY hμ hns hlim h) hu01 (hu h) h
  intro F
  refine (h1 F).congr fun k => ?_
  exact congrArg (fun m : Measure (ℝ × ℝ) => ∫ x, F x ∂m)
    (Measure.map_map (measurable_intervalPair h u) (measurable_joint hg hY hμ (ns k)))

theorem measurableSet_coverEvent (h u : ℝ) : MeasurableSet (coverEvent K h u) :=
  measurable_intervalPair h u isClosed_abs_le.measurableSet




theorem IsBoundedScore.ae_limsup_coverage_le (hg : IsBoundedScore P g B)
    (hY : ∀ n, Measurable (Y n)) (hμ : ∀ n, Measurable (μ n)) (hns : Tendsto ns atTop atTop)
    (hlim : Tendsto (fun k => ((Measure.pi fun _ : Fin (ns k) => P).map fun x =>
      (scoreSum g (ns k) x, Y (ns k) x, μ (ns k) x)).toProbabilityMeasure) atTop (𝓝 ρ)) :
    ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), ∀ h : ℝ,
      limsup (fun k => (Measure.pi fun _ : Fin (ns k) => localTilt P g (ns k) h) {x |
        |Y (ns k) x + lawMidpoint ((μ (ns k) x : ProbabilityMeasure ℝ) : Measure ℝ) u - h| ≤
          lawHalfWidth ((μ (ns k) x : ProbabilityMeasure ℝ) : Measure ℝ) u}) atTop ≤
      shiftLaw (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) Prod.fst h (coverEvent K h u) := by
  filter_upwards [ae_ae_shiftLaw_continuousAt_lawQuantile ρ, ae_restrict_mem measurableSet_Ioo]
    with u hu hu01 h
  have hprob := isProbabilityMeasure_shiftLaw measurable_fst
    (hg.map_fst_joint_limit hY hμ hns hlim) h
  have h1 := limsup_coverEvent_le (eventually_isProbabilityMeasure_joint hg hns h)
    (hg.weakConverges_joint_localTilt hY hμ hns hlim h) hu01 (hu h) h
  refine (le_of_eq ?_).trans h1
  refine congrArg (fun f : ℕ → ℝ≥0∞ => limsup f atTop) (funext fun k => ?_)
  exact (Measure.map_apply (measurable_joint hg hY hμ (ns k)) (measurableSet_coverEvent h u)).symm




theorem IsBoundedScore.limit_identification_localTilt (hg : IsBoundedScore P g B)
    (hY : ∀ n, Measurable (Y n)) (hμ : ∀ n, Measurable (μ n)) (hns : Tendsto ns atTop atTop)
    (hlim : Tendsto (fun k => ((Measure.pi fun _ : Fin (ns k) => P).map fun x =>
      (scoreSum g (ns k) x, Y (ns k) x, μ (ns k) x)).toProbabilityMeasure) atTop (𝓝 ρ))
    (hmean : ∀ n x, ∫ y, y ∂((μ n x : ProbabilityMeasure ℝ) : Measure ℝ) = 0)
    (hcov : ∀ h, ∀ u ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal u ≤
      liminf (fun n => (Measure.pi fun _ : Fin n => localTilt P g n h) {x |
        |Y n x + lawMidpoint ((μ n x : ProbabilityMeasure ℝ) : Measure ℝ) u - h| ≤
          lawHalfWidth ((μ n x : ProbabilityMeasure ℝ) : Measure ℝ) u}) atTop)
    (hwidth : ∀ ε : ℝ≥0, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {x |
      1 + (ε : ℝ≥0∞) ≤ halfWidthSq ((μ n x : ProbabilityMeasure ℝ) : Measure ℝ)}) atTop (𝓝 0)) :
    ∀ᵐ z ∂(ρ : Measure (ℝ × ℝ × fourthMomentBall K)),
      z.2.1 = z.1 ∧ ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ) = gaussianReal 0 1 := by
  have hTlaw := hg.map_fst_joint_limit hY hμ hns hlim
  have hac : ∀ h, shiftLaw (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) Prod.fst h ≪
      (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) := fun h => withDensity_absolutelyContinuous _ _
  have hR0 : shiftLaw (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) Prod.fst 0 =
      (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) := by
    rw [shiftLaw]
    simp
  have hprob : ∀ h, IsProbabilityMeasure
      (shiftLaw (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) Prod.fst h) := fun h =>
    isProbabilityMeasure_shiftLaw measurable_fst hTlaw h
  have hwid' := ae_halfWidthSq_le_one (P := fun k => Measure.pi fun _ : Fin (ns k) => P)
    (T := fun k => scoreSum g (ns k)) (Y := fun k => Y (ns k)) (μ := fun k => μ (ns k))
    (fun _ => measurable_scoreSum hg.measurable _) (fun _ => hY _) (fun _ => hμ _) hlim
    fun ε hε => (hwidth ε hε).comp hns
  have hmean' := ae_mean_eq_zero (P := fun k => Measure.pi fun _ : Fin (ns k) => P)
    (T := fun k => scoreSum g (ns k)) (Y := fun k => Y (ns k)) (μ := fun k => μ (ns k))
    (fun _ => measurable_scoreSum hg.measurable _) (fun _ => hY _) (fun _ => hμ _) hlim
    fun k => ae_of_all _ fun x => hmean _ x
  have hmain := random_law_uniqueness
    (R := shiftLaw (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) Prod.fst)
    (T := fun z => z.1) (Y := fun z => z.2.1) (μ := fun z => (z.2.2 : ProbabilityMeasure ℝ))
    measurable_fst (measurable_fst.comp measurable_snd)
    (measurable_subtypeVal.comp (measurable_snd.comp measurable_snd))
    (by rw [hR0]; exact hTlaw) (fun h => by rw [hR0]; rfl) ?_ ?_ (by rw [hR0]; exact hmean') 0
  · rwa [hR0] at hmain
  · intro h
    filter_upwards [hg.ae_limsup_coverage_le hY hμ hns hlim, ae_restrict_mem measurableSet_Ioo]
      with u hu hu01
    have h1 : ENNReal.ofReal u ≤
        shiftLaw (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) Prod.fst h (coverEvent K h u) :=
      (hcov h u hu01).trans ((hns.liminf_le_liminf_comp).trans (le_trans liminf_le_limsup (hu h)))
    rw [← ofReal_measureReal] at h1
    exact (ENNReal.ofReal_le_ofReal_iff measureReal_nonneg).mp h1
  · intro h
    calc ∫⁻ z, (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal
          (lawHalfWidth ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ) u ^ 2))
          ∂(shiftLaw (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) Prod.fst h)
        ≤ ∫⁻ _, 1 ∂(shiftLaw (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) Prod.fst h) :=
          lintegral_mono_ae ((hac h).ae_le hwid')
      _ = 1 := by rw [lintegral_const, measure_univ, mul_one]

end Model

section Extraction

variable {K : ℝ≥0} {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)] {P : ∀ n, Measure (𝒳 n)}
  [∀ n, IsProbabilityMeasure (P n)] {T Y : ∀ n, 𝒳 n → ℝ} {μ : ∀ n, 𝒳 n → fourthMomentBall K}




theorem tendsto_wassersteinTwo_of_joint_limits (hT : ∀ n, Measurable (T n))
    (hY : ∀ n, Measurable (Y n)) (hμ : ∀ n, Measurable (μ n))
    (hCLT : Tendsto (fun n => ((P n).map (T n)).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 1).toProbabilityMeasure))
    (hYt : IsTightMeasureSet (range fun n => (P n).map (Y n)))
    (hid : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop →
      ∀ ρ : ProbabilityMeasure (ℝ × ℝ × fourthMomentBall K),
        Tendsto (fun k => ((P (ns k)).map fun x =>
          (T (ns k) x, Y (ns k) x, μ (ns k) x)).toProbabilityMeasure) atTop (𝓝 ρ) →
        ∀ᵐ z ∂(ρ : Measure (ℝ × ℝ × fourthMomentBall K)),
          z.2.1 = z.1 ∧ ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ) = gaussianReal 0 1)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun n => P n {x | ε ≤ wassersteinTwo
      (((μ n x : ProbabilityMeasure ℝ) : Measure ℝ).map fun y => (Y n x - T n x) + y)
      (gaussianReal 0 1)}) atTop (𝓝 0) := by
  have hX : ∀ n, Measurable fun x => (T n x, Y n x, μ n x) := fun n =>
    (hT n).prodMk ((hY n).prodMk (hμ n))
  have hTt : IsTightMeasureSet (range fun n => (P n).map (T n)) := by
    have hc2 : IsCompact (closure (range fun n => ((P n).map (T n)).toProbabilityMeasure)) :=
      hCLT.isCompact_insert_range.closure_of_subset (subset_insert _ _)
    refine (isTightMeasureSet_of_isCompact_closure hc2).subset ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨((P n).map (T n)).toProbabilityMeasure, ⟨n, rfl⟩, rfl⟩
  have htight : IsTightMeasureSet
      {((m : ProbabilityMeasure (ℝ × ℝ × fourthMomentBall K)) :
        Measure (ℝ × ℝ × fourthMomentBall K)) |
        m ∈ range fun n => ((P n).map fun x => (T n x, Y n x, μ n x)).toProbabilityMeasure} := by
    refine IsTightMeasureSet.prodMk ?_ (IsTightMeasureSet.prodMk ?_ ?_)
    · refine hTt.subset ?_
      rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
      exact ⟨n, (Measure.map_map measurable_fst (hX n)).symm⟩
    · refine hYt.subset ?_
      rintro _ ⟨_, ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      refine ⟨n, ?_⟩
      simp only [Measure.coe_toProbabilityMeasure, Measure.snd, Measure.fst]
      rw [Measure.map_map measurable_snd (hX n), Measure.map_map measurable_fst
        (measurable_snd.comp (hX n))]
      rfl
    · exact IsTightMeasureSet.of_compactSpace
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ρ, -, φ, hφ, hρ⟩ := (isCompact_closure_of_isTightMeasureSet htight).tendsto_subseq
    (x := fun k => ((P (ns k)).map fun x => (T (ns k) x, Y (ns k) x, μ (ns k) x)
      ).toProbabilityMeasure) fun k => subset_closure ⟨ns k, rfl⟩
  refine ⟨φ, ?_⟩
  have hclosed : IsClosed {z : ℝ × ℝ × fourthMomentBall K | ε ≤ wassersteinTwo
      (((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ).map fun x => (z.2.1 - z.1) + x)
      (gaussianReal 0 1)} :=
    isClosed_le continuous_const (continuous_wassersteinTwo_shift (K := K) (gaussianReal 0 1))
  have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hρ hclosed
  have hzero : (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) {z | ε ≤ wassersteinTwo
      (((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ).map fun x => (z.2.1 - z.1) + x)
      (gaussianReal 0 1)} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hid _ (hns.comp hφ.tendsto_atTop) ρ hρ] with z hz hz'
    have h0 : wassersteinTwo (((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ).map
        fun x => (z.2.1 - z.1) + x) (gaussianReal 0 1) = 0 := by
      rw [hz.1, hz.2, sub_self]
      have h1 := wassersteinTwo_map_const_add_const_add (gaussianReal 0 1) 0 0
      simpa using h1
    have hz'' : ε ≤ wassersteinTwo (((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ).map
        fun x => (z.2.1 - z.1) + x) (gaussianReal 0 1) := hz'
    rw [h0] at hz''
    exact absurd hz'' (not_le.mpr hε)
  rw [hzero] at hlimsup
  refine tendsto_of_le_liminf_of_limsup_le zero_le (le_trans (le_of_eq ?_) hlimsup)
  refine congrArg (fun f : ℕ → ℝ≥0∞ => limsup f atTop) (funext fun k => ?_)
  exact (Measure.map_apply (hX _) hclosed.measurableSet).symm

end Extraction

section Forward

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {f : E → ℝ}
  {B : ℝ} {K : ℝ≥0} {κ : ∀ n, Kernel (Fin n → E) ℝ} [∀ n, IsMarkovKernel (κ n)]
  (hK : ∀ n x, ∫⁻ y, ENNReal.ofReal ((√n * (y - ∫ z, z ∂(κ n x))) ^ 4) ∂(κ n x) ≤ K)

include hK in



theorem vanishes_of_localCoverage_by_tilting (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hv : 0 < Var[f; P]) {D : Set ℝ} (hD : D ⊆ Ioo 0 1) (hdense : Ioo 0 1 ⊆ closure D)
    (hcov : LocalCoverage P f κ D)
    (hwidth : VanishesInProbability P fun n x =>
      ENNReal.ofReal (reportedWidth (κ n x) Var[f; P] n - 1)) :
    VanishesInProbability P fun n x =>
      wassersteinTwo (empiricalErrorLaw κ f n x) (gaussianReal 0 Var[f; P].toNNReal) := by
  have hg := isBoundedScore_score hf hB hv
  have hs : 0 < √Var[f; P] := Real.sqrt_pos.mpr hv
  have hall := hcov.of_dense hD hdense
  have hμm := measurable_standardizedLaw (κ := κ) hK Var[f; P]
  have hYm : ∀ n, Measurable fun x : Fin n → E =>
      √(n : ℝ) / √Var[f; P] * (∫ z, z ∂(κ n x) - ∫ y, f y ∂P) := fun n =>
    ((measurable_kernel_mean (κ n)).sub_const _).const_mul _
  have hcov' : ∀ h, ∀ u ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal u ≤
      liminf (fun n => (Measure.pi fun _ : Fin n => localTilt P (score P f) n h) {x |
        |√(n : ℝ) / √Var[f; P] * (∫ z, z ∂(κ n x) - ∫ y, f y ∂P) + lawMidpoint
          ((standardizedLaw Var[f; P] κ hK n x : ProbabilityMeasure ℝ) : Measure ℝ) u - h| ≤
            lawHalfWidth ((standardizedLaw Var[f; P] κ hK n x : ProbabilityMeasure ℝ) :
              Measure ℝ) u}) atTop := by
    intro h u hu
    have h1 := hall h (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rw [sub_sub_cancel] at h1
    refine h1.trans (le_of_eq (liminf_congr ?_))
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (h ^ 2 * (2 * B / √Var[f; P]) ^ 2), eventually_gt_atTop 0] with n hn hpos
    rw [coverageProb, coverage_event_eq hK hf hB hv hpos hn hu]
  have hwidth' : ∀ ε : ℝ≥0, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {x |
      1 + (ε : ℝ≥0∞) ≤ halfWidthSq ((standardizedLaw Var[f; P] κ hK n x : ProbabilityMeasure ℝ) :
        Measure ℝ)}) atTop (𝓝 0) := by
    intro ε hε
    refine (hwidth ε (by exact_mod_cast hε)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hpos
    have hm : MeasurableSet {x : Fin n → E | 1 + (ε : ℝ≥0∞) ≤ halfWidthSq
        ((standardizedLaw Var[f; P] κ hK n x : ProbabilityMeasure ℝ) : Measure ℝ)} :=
      measurableSet_le measurable_const
        ((continuous_halfWidthSq (K := ((√Var[f; P])⁻¹ ^ 4).toNNReal * K)).measurable.comp
          (hμm n))
    rw [← measure_samplePrefix P hm]
    congr 1
    ext ω
    simp only [mem_ofPred_eq]
    rw [halfWidthSq_standardizedLaw hK hv hpos, ENNReal.ofReal_sub _ zero_le_one,
      ENNReal.ofReal_one, le_tsub_one_iff (by exact_mod_cast hε)]
  have htight := isTightMeasureSet_of_cover_zero (P := fun n => Measure.pi fun _ : Fin n => P)
    (Y := fun n x => √(n : ℝ) / √Var[f; P] * (∫ z, z ∂(κ n x) - ∫ y, f y ∂P))
    (μ := standardizedLaw Var[f; P] κ hK) hYm hμm fun u hu => by
      have h0 : ∀ n, localTilt P (score P f) n 0 = P := fun n => by simp [localTilt, scoreTilt]
      simpa only [h0] using hcov' 0 u hu
  have hmain := fun ε hε => tendsto_wassersteinTwo_of_joint_limits
    (P := fun n => Measure.pi fun _ : Fin n => P) (T := fun n => scoreSum (score P f) n)
    (Y := fun n x => √(n : ℝ) / √Var[f; P] * (∫ z, z ∂(κ n x) - ∫ y, f y ∂P))
    (μ := standardizedLaw Var[f; P] κ hK) (fun n => measurable_scoreSum hg.measurable n) hYm hμm
    hg.tendsto_scoreSum htight (fun ns hns ρ hρ => hg.limit_identification_localTilt hYm hμm hns
      hρ (fun n x => integral_standardizedLaw hK _ n x) hcov' hwidth') (ε := ε) hε
  intro ε hε
  have hε' : 0 < ε / ENNReal.ofReal √Var[f; P] := ENNReal.div_pos hε.ne' ENNReal.ofReal_ne_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hmain _ hε')
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hpos
  rw [← map_samplePrefix P n]
  refine le_trans (measure_mono fun ω hω => ?_) (Measure.le_map_apply
    (measurable_samplePrefix n).aemeasurable _)
  have hω' : ε ≤ wassersteinTwo (empiricalErrorLaw κ f n (samplePrefix n ω))
    (gaussianReal 0 Var[f; P].toNNReal) := hω
  rw [wassersteinTwo_empiricalErrorLaw hv, ← map_standardizedLaw hK hpos] at hω'
  rw [mem_preimage, mem_ofPred_eq]
  exact ENNReal.div_le_of_le_mul' hω'

end Forward

end CovarianceLoss.GaussianInterval

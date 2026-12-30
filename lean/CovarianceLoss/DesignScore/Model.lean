import CovarianceLoss.ParametricLimit.Resampling
import CovarianceLoss.RandomDesignCovariance
import CovarianceLoss.RegressionPrecision
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.Tilted
import Probability.Prefix
































namespace CovarianceLoss.DesignScore

open MeasureTheory ProbabilityTheory InnerProductSpace
open CovarianceLoss.JointPath CovarianceLoss.ParametricLimit CovarianceLoss.HilbertCoupling
open CovarianceLoss.GaussianInterval (futureFiltration)
open Agreement.Probability (samplePrefix prefixFiltration measurable_samplePrefix)
open scoped ENNReal RealInnerProductSpace Ring Topology

universe u

section Matrix

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {A : H →L[ℝ] H}

 
theorem isPositive_inverse (hA : A.IsPositive) (hu : IsUnit A) : (A⁻¹ʳ).IsPositive := by
  have h1 (x : H) : A (A⁻¹ʳ x) = x := DFunLike.congr_fun (Ring.mul_inverse_cancel A hu) x
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · change ⟪A⁻¹ʳ x, y⟫ = ⟪x, A⁻¹ʳ y⟫
    nth_rw 1 [← h1 y]
    rw [← hA.inner_left_eq_inner_right, h1]
  · have h2 := hA.inner_nonneg_right (A⁻¹ʳ x)
    rwa [h1] at h2

 
theorem isPositive_add_smul_rankOne (hA : A.IsPositive) {w : ℝ} (hw : 0 ≤ w) (x : H) :
    (A + w • rankOne ℝ x x).IsPositive :=
  hA.add ((isPositive_rankOne_self x).smul_of_nonneg hw)

 
theorem isUnit_add_smul_rankOne (hA : A.IsPositive) (hu : IsUnit A) {w : ℝ} (hw : 0 ≤ w)
    (x : H) : IsUnit (A + w • rankOne ℝ x x) := by
  have hp := isPositive_inverse hA hu
  have h1 : rankOne ℝ (√w • x) (√w • x) = w • rankOne ℝ x x := by
    ext y
    change ⟪√w • x, y⟫ • √w • x = w • ⟪x, y⟫ • x
    rw [real_inner_smul_left, smul_smul, smul_smul, mul_right_comm, Real.mul_self_sqrt hw]
  obtain ⟨W, hW⟩ : ∃ W, W = A⁻¹ʳ - FixedDesign.gain A⁻¹ʳ (√w • x) •
      rankOne ℝ (A⁻¹ʳ (√w • x)) (A⁻¹ʳ (√w • x)) := ⟨_, rfl⟩
  have h2 : (A + w • rankOne ℝ x x) * W = 1 := by
    rw [hW, ← h1]
    exact FixedDesign.precision_step hp (Ring.mul_inverse_cancel A hu) _
  have hWp : W.IsPositive := by
    rw [hW]
    exact FixedDesign.update_positive hp _
  have hB := isPositive_add_smul_rankOne hA hw x
  have h3 : W * (A + w • rankOne ℝ x x) = 1 := by
    ext y
    refine ext_inner_right ℝ fun z => ?_
    change ⟪W ((A + w • rankOne ℝ x x) y), z⟫ = ⟪y, z⟫
    rw [hWp.inner_left_eq_inner_right, hB.inner_left_eq_inner_right]
    exact congrArg (fun t => ⟪y, t⟫) (DFunLike.congr_fun h2 z)
  exact ⟨⟨_, W, h2, h3⟩, rfl⟩

 
@[fun_prop]
theorem measurable_inverse {R : Type*} [NormedRing R] [HasSummableGeomSeries R]
    [MeasurableSpace R] [BorelSpace R] : Measurable fun a : R => a⁻¹ʳ := by
  classical
  have h1 : ContinuousOn (fun a : R => a⁻¹ʳ) {a | IsUnit a} := by
    rintro _ ⟨u, rfl⟩
    exact (NormedRing.inverse_continuousAt u).continuousWithinAt
  have h2 := h1.measurable_piecewise (g := fun _ => 0) continuousOn_const Units.isOpen.measurableSet
  have h3 : (fun a : R => a⁻¹ʳ) = {a : R | IsUnit a}.piecewise (fun a => a⁻¹ʳ) fun _ => 0 := by
    funext a
    by_cases ha : IsUnit a
    · rw [Set.piecewise_eq_of_mem _ _ _ ha]
    · rw [Set.piecewise_eq_of_notMem _ _ _ ha, Ring.inverse_non_unit a ha]
  rw [h3]
  exact h2

theorem continuous_rankOne_self : Continuous fun x : H => rankOne ℝ x x :=
  (rankOne ℝ).continuous.clm_apply continuous_id

end Matrix

section Past

variable {X : Type u} [MeasurableSpace X]

 
theorem futureFiltration_eq_prefixFiltration {H : Type u} [MeasurableSpace H] (h : H) :
    futureFiltration X h = prefixFiltration X := by
  ext1
  funext k
  refine le_antisymm ?_ ?_
  · exact ((measurable_const.prodMk measurable_id : Measurable fun z : Fin k → X => (h, z)).comp
      (comap_measurable (samplePrefix k))).comap_le
  · exact (measurable_snd.comp (comap_measurable (withStart (E := X) h k))).comap_le

end Past

section ConditionalLaw

variable {Ω X X' Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace X']
  [MeasurableSpace Y] {μ : Measure Ω} [SFinite μ] {U : Ω → X} {V : Ω → Y} {κ : Kernel X Y}
  [IsSFiniteKernel κ] {κ' : Kernel X' Y} [IsSFiniteKernel κ']



theorem hasCondDistrib_comp (h : HasCondDistrib V U κ μ) {f : X → X'} (hf : Measurable f)
    (he : ∀ ω, κ' (f (U ω)) = κ (U ω)) : HasCondDistrib V (fun ω => f (U ω)) κ' μ := by
  have hU := h.aemeasurable_fst
  have hV := h.aemeasurable_snd
  refine ⟨by fun_prop, ?_⟩
  ext s hs
  have hs' : MeasurableSet (Prod.map f id ⁻¹' s : Set (X × Y)) := (hf.prodMap measurable_id) hs
  have h1 := congrArg (fun m : Measure (X × Y) => m (Prod.map f id ⁻¹' s)) h.map_eq
  rw [Measure.map_apply_of_aemeasurable (by fun_prop) hs', Measure.compProd_apply hs',
    lintegral_map' (Kernel.measurable_kernel_prodMk_left hs').aemeasurable hU] at h1
  rw [Measure.map_apply_of_aemeasurable (by fun_prop) hs, Measure.compProd_apply hs,
    lintegral_map' (Kernel.measurable_kernel_prodMk_left hs).aemeasurable (by fun_prop)]
  refine h1.trans (lintegral_congr fun ω => ?_)
  rw [he ω]
  rfl

end ConditionalLaw

 
abbrev Vec (ι : Type*) := EuclideanSpace ℝ ι

 
abbrev Mat (ι : Type*) [Fintype ι] := Vec ι →L[ℝ] Vec ι




structure ScoreFamily (E : Type*) [MeasurableSpace E] where
   
  law : Kernel ℝ E
  isMarkovKernel_law : IsMarkovKernel law
   
  score : ℝ × E → ℝ
  measurable_score : Measurable score
  mean_zero : ∀ t, ∫ y, score (t, y) ∂(law t) = 0
  integrable_sq : ∀ t, Integrable (fun y => score (t, y) ^ 2) (law t)
  integral_sq_pos : ∀ t, 0 < ∫ y, score (t, y) ^ 2 ∂(law t)

namespace ScoreFamily

attribute [instance] isMarkovKernel_law

section Weight

variable {E : Type*} [MeasurableSpace E] (R : ScoreFamily E)

 
noncomputable def weight (t : ℝ) : ℝ := ∫ y, R.score (t, y) ^ 2 ∂(R.law t)

theorem weight_pos (t : ℝ) : 0 < R.weight t := R.integral_sq_pos t

@[fun_prop]
theorem measurable_weight : Measurable R.weight :=
  ((R.measurable_score.pow_const 2).stronglyMeasurable.integral_kernel_prod_right'
    (κ := R.law)).measurable

end Weight

section Density

variable {E : Type*} [MeasurableSpace E]

 
theorem measurable_of_hasDerivAt {f r : ℝ × E → ℝ} (hf : Measurable f)
    (hr : ∀ t y, HasDerivAt (fun s => f (s, y)) (r (t, y)) t) : Measurable r := by
  have hs : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Filter.Eventually.of_forall fun n => (Nat.one_div_pos_of_nat (α := ℝ)).ne'⟩
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) (q : ℝ × E) =>
    (1 / ((n : ℝ) + 1))⁻¹ • (f (q.1 + 1 / ((n : ℝ) + 1), q.2) - f q)) (fun n => ?_)
      (tendsto_pi_nhds.2 fun q => ((hr q.1 q.2).tendsto_slope_zero).comp hs)
  have h1 : Measurable fun q : ℝ × E => (q.1 + 1 / ((n : ℝ) + 1), q.2) := by fun_prop
  exact ((hf.comp h1).sub hf).const_smul (1 / ((n : ℝ) + 1))⁻¹





noncomputable def ofDensity (ν : Measure E) [SFinite ν] (p r : ℝ × E → ℝ) (hp : Measurable p)
    (hp1 : ∀ t, ∫⁻ y, ENNReal.ofReal (p (t, y)) ∂ν = 1)
    (hr : ∀ t y, HasDerivAt (fun s => Real.log (p (s, y))) (r (t, y)) t)
    (h0 : ∀ t, ∫ y, r (t, y) ∂(ν.withDensity fun y => ENNReal.ofReal (p (t, y))) = 0)
    (h1 : ∀ t, Integrable (fun y => r (t, y) ^ 2)
      (ν.withDensity fun y => ENNReal.ofReal (p (t, y))))
    (h2 : ∀ t, 0 < ∫ y, r (t, y) ^ 2 ∂(ν.withDensity fun y => ENNReal.ofReal (p (t, y)))) :
    ScoreFamily E where
  law := (Kernel.const ℝ ν).withDensity fun t y => ENNReal.ofReal (p (t, y))
  isMarkovKernel_law := ⟨fun t => ⟨by
    rw [Kernel.withDensity_apply' _ hp.ennreal_ofReal, Kernel.const_apply, setLIntegral_univ,
      hp1 t]⟩⟩
  score := r
  measurable_score := measurable_of_hasDerivAt (Real.measurable_log.comp hp) hr
  mean_zero t := by
    rw [Kernel.withDensity_apply _ hp.ennreal_ofReal, Kernel.const_apply]
    exact h0 t
  integrable_sq t := by
    rw [Kernel.withDensity_apply _ hp.ennreal_ofReal, Kernel.const_apply]
    exact h1 t
  integral_sq_pos t := by
    rw [Kernel.withDensity_apply _ hp.ennreal_ofReal, Kernel.const_apply]
    exact h2 t

end Density

section Exponential

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [NeZero ν] {T : E → ℝ} {θ θ' : ℝ → ℝ}

 
theorem withDensity_exponential {s : ℝ} (hs : s ∈ interior (integrableExpSet T ν)) :
    (ν.withDensity fun y => ENNReal.ofReal (Real.exp (s * T y - cgf T ν s))) =
      ν.tilted (s * T ·) := by
  rw [Measure.tilted]
  refine congrArg _ (funext fun y => ?_)
  rw [Real.exp_sub, exp_cgf (interior_subset hs)]
  rfl

theorem integral_exponential_score {s : ℝ} (hs : s ∈ interior (integrableExpSet T ν)) (c : ℝ) :
    ∫ y, c * (T y - deriv (cgf T ν) s) ∂(ν.tilted (s * T ·)) = 0 := by
  have : IsProbabilityMeasure (ν.tilted (s * T ·)) :=
    isProbabilityMeasure_tilted (interior_subset hs)
  have h1 : Integrable T (ν.tilted (s * T ·)) := (memLp_tilted_mul hs 1).integrable le_rfl
  rw [integral_const_mul, integral_sub h1 (integrable_const _), integral_tilted_mul_self hs,
    integral_const, probReal_univ, one_smul, sub_self, mul_zero]

theorem memLp_exponential_score {s : ℝ} (hs : s ∈ interior (integrableExpSet T ν)) (c : ℝ) :
    MemLp (fun y => c * (T y - deriv (cgf T ν) s)) 2 (ν.tilted (s * T ·)) := by
  have : IsProbabilityMeasure (ν.tilted (s * T ·)) :=
    isProbabilityMeasure_tilted (interior_subset hs)
  exact ((memLp_tilted_mul hs 2).sub (memLp_const _)).const_mul c

theorem integral_exponential_score_sq_pos {s : ℝ} (hs : s ∈ interior (integrableExpSet T ν))
    {c : ℝ} (hc : c ≠ 0) (hT : ∀ r, ¬ T =ᵐ[ν] fun _ => r) :
    0 < ∫ y, (c * (T y - deriv (cgf T ν) s)) ^ 2 ∂(ν.tilted (s * T ·)) := by
  refine (integral_nonneg fun _ => sq_nonneg _).lt_of_ne fun h => hT (deriv (cgf T ν) s) ?_
  have h1 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (memLp_exponential_score hs c).integrable_sq).1 h.symm
  filter_upwards [(absolutelyContinuous_tilted (interior_subset hs)).ae_le h1] with y hy
  have h2 : (c * (T y - deriv (cgf T ν) s)) ^ 2 = 0 := hy
  exact sub_eq_zero.1 ((mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)).resolve_left hc)

omit [NeZero ν] in
theorem measurable_exponential_density (hT : Measurable T) (hd : ∀ t, HasDerivAt θ (θ' t) t)
    (hi : ∀ t, θ t ∈ interior (integrableExpSet T ν)) :
    Measurable fun q : ℝ × E => Real.exp (θ q.1 * T q.2 - cgf T ν (θ q.1)) := by
  have h1 : Continuous θ := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have h2 : Continuous fun t => cgf T ν (θ t) := continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (g := cgf T ν) (analyticAt_cgf (hi t)).continuousAt (hd t).continuousAt
  have h3 : Measurable fun q : ℝ × E => cgf T ν (θ q.1) := h2.measurable.comp measurable_fst
  have h4 : Measurable fun q : ℝ × E => θ q.1 * T q.2 :=
    (h1.measurable.comp measurable_fst).mul (hT.comp measurable_snd)
  exact (h4.sub h3).exp

theorem lintegral_exponential_density {s : ℝ} (hs : s ∈ interior (integrableExpSet T ν)) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (s * T y - cgf T ν s)) ∂ν = 1 := by
  have : IsProbabilityMeasure (ν.tilted (s * T ·)) :=
    isProbabilityMeasure_tilted (interior_subset hs)
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, withDensity_exponential hs,
    measure_univ]

omit [NeZero ν] in
theorem hasDerivAt_log_exponential_density {t : ℝ} (hd : HasDerivAt θ (θ' t) t)
    (hi : θ t ∈ interior (integrableExpSet T ν)) (y : E) :
    HasDerivAt (fun s => Real.log (Real.exp (θ s * T y - cgf T ν (θ s))))
      (θ' t * (T y - deriv (cgf T ν) (θ t))) t := by
  simp only [Real.log_exp]
  have h1 : HasDerivAt (fun s => cgf T ν (θ s)) (deriv (cgf T ν) (θ t) * θ' t) t :=
    HasDerivAt.comp (h₂ := cgf T ν) t (analyticAt_cgf hi).differentiableAt.hasDerivAt hd
  refine ((hd.mul_const (T y)).sub h1).congr_deriv ?_
  ring







noncomputable def exponential [SFinite ν] (hT : Measurable T) (hc : ∀ r, ¬ T =ᵐ[ν] fun _ => r)
    (hd : ∀ t, HasDerivAt θ (θ' t) t) (h0 : ∀ t, θ' t ≠ 0)
    (hi : ∀ t, θ t ∈ interior (integrableExpSet T ν)) : ScoreFamily E :=
  ofDensity ν (fun q => Real.exp (θ q.1 * T q.2 - cgf T ν (θ q.1)))
    (fun q => θ' q.1 * (T q.2 - deriv (cgf T ν) (θ q.1)))
    (measurable_exponential_density hT hd hi)
    (fun t => by
      have h1 := lintegral_exponential_density (hi t)
      exact h1)
    (fun t y => by
      have h1 := hasDerivAt_log_exponential_density (hd t) (hi t) y
      exact h1)
    (fun t => by
      have h1 := withDensity_exponential (hi t)
      have h2 := integral_exponential_score (hi t) (θ' t)
      rw [← h1] at h2
      exact h2)
    (fun t => by
      have h1 := withDensity_exponential (hi t)
      have h2 := (memLp_exponential_score (hi t) (θ' t)).integrable_sq
      rw [← h1] at h2
      exact h2)
    (fun t => by
      have h1 := withDensity_exponential (hi t)
      have h2 := integral_exponential_score_sq_pos (hi t) (h0 t) hc
      rw [← h1] at h2
      exact h2)

section Properties

variable [SFinite ν] (hT : Measurable T) (hc : ∀ r, ¬ T =ᵐ[ν] fun _ => r)
  (hd : ∀ t, HasDerivAt θ (θ' t) t) (h0 : ∀ t, θ' t ≠ 0)
  (hi : ∀ t, θ t ∈ interior (integrableExpSet T ν))

 
theorem exponential_law (t : ℝ) :
    (exponential hT hc hd h0 hi).law t = ν.tilted (θ t * T ·) := by
  have h1 : Measurable (Function.uncurry fun (t : ℝ) (y : E) =>
      ENNReal.ofReal (Real.exp (θ t * T y - cgf T ν (θ t)))) :=
    (measurable_exponential_density hT hd hi).ennreal_ofReal
  have h2 := Kernel.withDensity_apply (Kernel.const ℝ ν) h1 t
  rw [Kernel.const_apply, withDensity_exponential (hi t)] at h2
  exact h2

theorem exponential_score (t : ℝ) (y : E) : (exponential hT hc hd h0 hi).score (t, y) =
    θ' t * (T y - deriv (cgf T ν) (θ t)) := rfl

 
theorem exponential_weight (t : ℝ) :
    (exponential hT hc hd h0 hi).weight t = θ' t ^ 2 * iteratedDeriv 2 (cgf T ν) (θ t) := by
  have h1 := (memLp_tilted_mul (hi t) 1).aestronglyMeasurable.aemeasurable
  have h2 : (exponential hT hc hd h0 hi).weight t =
      ∫ y, (θ' t * (T y - deriv (cgf T ν) (θ t))) ^ 2 ∂(ν.tilted (θ t * T ·)) := by
    rw [weight, exponential_law]
    simp only [exponential_score]
  have h3 := variance_tilted_mul (hi t)
  rw [variance_eq_integral h1, integral_tilted_mul_self (hi t)] at h3
  rw [h2, ← h3, ← integral_const_mul]
  simp only [mul_pow]

end Properties

end Exponential

section Location

variable {g ψ : ℝ → ℝ}

 
theorem integral_withDensity_shift (hg : Measurable g) (h0 : ∀ x, 0 ≤ g x) (f : ℝ → ℝ) (t : ℝ) :
    ∫ y, f (y - t) ∂(volume.withDensity fun y => ENNReal.ofReal (g (y - t))) =
      ∫ x, g x * f x := by
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h0 _), smul_eq_mul]
  exact integral_sub_right_eq_self (fun x => g x * f x) t

theorem lintegral_shift (h1 : ∫⁻ x, ENNReal.ofReal (g x) = 1) (t : ℝ) :
    ∫⁻ y, ENNReal.ofReal (g (y - t)) = 1 :=
  (lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (g x)) t).trans h1

 
theorem odd_of_hasDerivAt_log (he : ∀ x, g (-x) = g x)
    (hd : ∀ x, HasDerivAt (fun x => Real.log (g x)) (-ψ x) x) (x : ℝ) : ψ (-x) = -ψ x := by
  have h1 : HasDerivAt (fun x => Real.log (g (-x))) (-ψ (-x) * -1) x :=
    HasDerivAt.comp (h₂ := fun x => Real.log (g x)) x (hd (-x)) (hasDerivAt_neg x)
  simp only [he] at h1
  linarith [h1.unique (hd x)]





noncomputable def location (hg : Measurable g) (h0 : ∀ x, 0 < g x)
    (h1 : ∫⁻ x, ENNReal.ofReal (g x) = 1) (he : ∀ x, g (-x) = g x)
    (hd : ∀ x, HasDerivAt (fun x => Real.log (g x)) (-ψ x) x) (hc : Continuous ψ) {C : ℝ}
    (hC : ∀ x, |ψ x| ≤ C) (hne : ∃ x, ψ x ≠ 0) : ScoreFamily ℝ :=
  ofDensity volume (fun q => g (q.2 - q.1)) (fun q => ψ (q.2 - q.1)) (by fun_prop)
    (lintegral_shift h1)
    (fun t y => by
      have h2 : HasDerivAt (fun s => Real.log (g (y - s))) (-ψ (y - t) * -1) t :=
        HasDerivAt.comp (h₂ := fun x => Real.log (g x)) t (hd (y - t))
          ((hasDerivAt_id t).const_sub y)
      exact h2.congr_deriv (by ring))
    (fun t => by
      have h2 := integral_withDensity_shift hg (fun x => (h0 x).le) ψ t
      have h3 : ∫ x, g x * ψ x = -∫ x, g x * ψ x := by
        nth_rw 1 [← integral_neg_eq_self (fun x => g x * ψ x) volume]
        simp only [he, odd_of_hasDerivAt_log he hd, mul_neg, integral_neg]
      rw [h2]
      linarith)
    (fun t => by
      have h2 : IsProbabilityMeasure (volume.withDensity fun y => ENNReal.ofReal (g (y - t))) :=
        ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_shift h1 t]⟩
      refine Integrable.of_bound (by fun_prop) (C ^ 2) (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC _) 2)
    (fun t => by
      have h2 := integral_withDensity_shift hg (fun x => (h0 x).le) (fun x => ψ x ^ 2) t
      have h3 : Continuous g := by
        have h4 : g = fun x => Real.exp (Real.log (g x)) :=
          funext fun x => (Real.exp_log (h0 x)).symm
        rw [h4]
        exact (continuous_iff_continuousAt.2 fun x => (hd x).continuousAt).rexp
      have h5 : Integrable g := by
        refine ⟨hg.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (h0 x).le), h1]
        exact ENNReal.one_lt_top
      obtain ⟨x, hx⟩ := hne
      rw [h2]
      refine integral_pos_of_integrable_nonneg_ne_zero (x := x) (h3.mul (hc.pow 2)) ?_
        (fun x => mul_nonneg (h0 x).le (sq_nonneg _)) (mul_ne_zero (h0 x).ne' (pow_ne_zero 2 hx))
      refine (h5.mul_const (C ^ 2)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (h0 x).le (sq_nonneg _)), ← sq_abs]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hC _) 2) (h0 x).le)

end Location

section Student

variable {k σ : ℝ}

 
noncomputable def studentKernel (k σ x : ℝ) : ℝ := (1 + x ^ 2 / (k * σ ^ 2)) ^ (-(k + 1) / 2)



noncomputable def studentDensity (k σ x : ℝ) : ℝ :=
  (∫ z, studentKernel k σ z)⁻¹ * studentKernel k σ x

theorem studentKernel_pos (hk : 0 < k) (x : ℝ) : 0 < studentKernel k σ x := by
  unfold studentKernel
  positivity

theorem integrable_studentKernel (hk : 0 < k) (hσ : 0 < σ) : Integrable (studentKernel k σ) := by
  have h1 : Integrable (fun x : ℝ => ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(k + 1) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by simpa using hk)
  have h2 : (√k * σ)⁻¹ ≠ 0 := by positivity
  refine (h1.comp_mul_left' h2).congr (ae_of_all _ fun x => ?_)
  change (1 + ‖(√k * σ)⁻¹ * x‖ ^ 2) ^ (-(k + 1) / 2) = _
  rw [studentKernel, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, mul_pow, Real.sq_sqrt hk.le,
    inv_mul_eq_div]

theorem integral_studentKernel_pos (hk : 0 < k) (hσ : 0 < σ) : 0 < ∫ z, studentKernel k σ z := by
  have h1 : Continuous (studentKernel k σ) := by
    unfold studentKernel
    refine Continuous.rpow_const (by fun_prop) fun x => Or.inl ?_
    positivity
  exact integral_pos_of_integrable_nonneg_ne_zero (x := 0) h1 (integrable_studentKernel hk hσ)
    (fun x => (studentKernel_pos hk x).le) (studentKernel_pos hk 0).ne'

theorem studentDensity_pos (hk : 0 < k) (hσ : 0 < σ) (x : ℝ) : 0 < studentDensity k σ x :=
  mul_pos (inv_pos.2 (integral_studentKernel_pos hk hσ)) (studentKernel_pos hk x)

theorem lintegral_studentDensity (hk : 0 < k) (hσ : 0 < σ) :
    ∫⁻ x, ENNReal.ofReal (studentDensity k σ x) = 1 := by
  have h1 : Integrable (studentDensity k σ) := (integrable_studentKernel hk hσ).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal h1
    (ae_of_all _ fun x => (studentDensity_pos hk hσ x).le)]
  unfold studentDensity
  rw [integral_const_mul, inv_mul_cancel₀ (integral_studentKernel_pos hk hσ).ne',
    ENNReal.ofReal_one]



theorem hasDerivAt_log_studentDensity (hk : 0 < k) (hσ : 0 < σ) (x : ℝ) :
    HasDerivAt (fun x => Real.log (studentDensity k σ x))
      (-((k + 1) * x / (k * σ ^ 2 + x ^ 2))) x := by
  have h0 (x : ℝ) : 0 < 1 + x ^ 2 / (k * σ ^ 2) := by positivity
  have h1 (x : ℝ) : Real.log (studentDensity k σ x) = Real.log (∫ z, studentKernel k σ z)⁻¹ +
      -(k + 1) / 2 * Real.log (1 + x ^ 2 / (k * σ ^ 2)) := by
    rw [studentDensity, Real.log_mul (inv_pos.2 (integral_studentKernel_pos hk hσ)).ne'
      (studentKernel_pos hk x).ne', studentKernel, Real.log_rpow (h0 x)]
  simp only [h1]
  have h2 : HasDerivAt (fun x : ℝ => 1 + x ^ 2 / (k * σ ^ 2)) (2 * x / (k * σ ^ 2)) x := by
    have h3 := (((hasDerivAt_id x).pow 2).div_const (k * σ ^ 2)).const_add 1
    refine h3.congr_deriv ?_
    simp
  refine (((h2.log (h0 x).ne').const_mul (-(k + 1) / 2)).const_add _).congr_deriv ?_
  have h3 : k * σ ^ 2 + x ^ 2 ≠ 0 := by positivity
  field_simp

theorem continuous_studentScore (hk : 0 < k) (hσ : 0 < σ) :
    Continuous fun x : ℝ => (k + 1) * x / (k * σ ^ 2 + x ^ 2) := by
  have h1 : Continuous fun x : ℝ => (k + 1) * x := by fun_prop
  have h2 : Continuous fun x : ℝ => k * σ ^ 2 + x ^ 2 := by fun_prop
  exact h1.div h2 fun x => by positivity




noncomputable def student (hk : 0 < k) (hσ : 0 < σ) : ScoreFamily ℝ :=
  location (g := studentDensity k σ) (ψ := fun x => (k + 1) * x / (k * σ ^ 2 + x ^ 2))
    (C := (k + 1) / (2 * √(k * σ ^ 2)))
    (by
      unfold studentDensity studentKernel
      fun_prop)
    (studentDensity_pos hk hσ) (lintegral_studentDensity hk hσ)
    (fun x => by simp only [studentDensity, studentKernel, neg_sq])
    (hasDerivAt_log_studentDensity hk hσ)
    (continuous_studentScore hk hσ)
    (fun x => by
      have h1 : 0 < √(k * σ ^ 2) := by positivity
      have h2 : √(k * σ ^ 2) ^ 2 = k * σ ^ 2 := Real.sq_sqrt (by positivity)
      have h3 : 0 < k * σ ^ 2 + x ^ 2 := by positivity
      rw [abs_div, abs_mul, abs_of_pos (by linarith : 0 < k + 1), abs_of_pos h3,
        div_le_div_iff₀ h3 (by positivity), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      nlinarith [sq_nonneg (|x| - √(k * σ ^ 2)), sq_abs x])
    ⟨1, by positivity⟩

end Student

variable {ι E : Type u} [Fintype ι] [MeasurableSpace E] (R : ScoreFamily E) (b : Vec ι)
  (A : Mat ι)



noncomputable def scale (β : Vec ι) (J : Mat ι) (x : Vec ι) : ℝ :=
  √(R.weight ⟪b, x⟫ / R.weight ⟪β, x⟫ * (1 + R.weight ⟪b, x⟫ * ⟪x, J⁻¹ʳ x⟫))



noncomputable def info : ℕ → (ℕ → Vec ι × E) → Mat ι
  | 0, _ => A
  | k + 1, ω => info k ω + R.weight ⟪b, (ω k).1⟫ • rankOne ℝ (ω k).1 (ω k).1



noncomputable def coef : ℕ → (ℕ → Vec ι × E) → Vec ι
  | 0, _ => b
  | k + 1, ω => coef k ω + R.scale b (coef k ω) (R.info b A k ω) (ω k).1 •
      (R.info b A (k + 1) ω)⁻¹ʳ (R.score (⟪coef k ω, (ω k).1⟫, (ω k).2) • (ω k).1)

theorem info_zero (ω : ℕ → Vec ι × E) : R.info b A 0 ω = A := rfl

theorem info_succ (k : ℕ) (ω : ℕ → Vec ι × E) : R.info b A (k + 1) ω =
    R.info b A k ω + R.weight ⟪b, (ω k).1⟫ • rankOne ℝ (ω k).1 (ω k).1 := rfl

theorem coef_zero (ω : ℕ → Vec ι × E) : R.coef b A 0 ω = b := rfl

 
theorem coef_succ (k : ℕ) (ω : ℕ → Vec ι × E) : R.coef b A (k + 1) ω = R.coef b A k ω +
    R.scale b (R.coef b A k ω) (R.info b A k ω) (ω k).1 • (R.info b A (k + 1) ω)⁻¹ʳ
      (R.score (⟪R.coef b A k ω, (ω k).1⟫, (ω k).2) • (ω k).1) := rfl



theorem info_eq_sum (k : ℕ) (ω : ℕ → Vec ι × E) : R.info b A k ω =
    A + ∑ j ∈ Finset.range k, R.weight ⟪b, (ω j).1⟫ • rankOne ℝ (ω j).1 (ω j).1 := by
  induction k with
  | zero => rw [Finset.sum_range_zero, add_zero, info_zero]
  | succ k ih => rw [info_succ, ih, Finset.sum_range_succ, add_assoc]

section Positive

variable {A}

 
theorem isPositive_info (hA : A.IsPositive) (k : ℕ) (ω : ℕ → Vec ι × E) :
    (R.info b A k ω).IsPositive := by
  induction k with
  | zero => exact hA
  | succ k ih => exact isPositive_add_smul_rankOne ih (R.weight_pos _).le _

 
theorem isUnit_info (hA : A.IsPositive) (hu : IsUnit A) (k : ℕ) (ω : ℕ → Vec ι × E) :
    IsUnit (R.info b A k ω) := by
  induction k with
  | zero => exact hu
  | succ k ih =>
    exact isUnit_add_smul_rankOne (R.isPositive_info b hA k ω) ih (R.weight_pos _).le _

end Positive

section Start

variable [DecidableEq ι] {n : ℕ}



noncomputable def startInfo (X : Fin n → Vec ι) (D : ι → ℝ) : Mat ι :=
  ∑ j, R.weight ⟪b, X j⟫ • rankOne ℝ (X j) (X j) +
    Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal D)

 
theorem isPositive_startInfo (X : Fin n → Vec ι) {D : ι → ℝ} (hD : ∀ i, 0 ≤ D i) :
    (R.startInfo b X D).IsPositive := by
  refine ContinuousLinearMap.IsPositive.add (ContinuousLinearMap.isPositive_sum _ fun j _ =>
    (isPositive_rankOne_self _).smul_of_nonneg (R.weight_pos _).le) ?_
  rw [← ContinuousLinearMap.isPositive_toLinearMap_iff,
    Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.isPositive_toEuclideanLin_iff]
  exact Matrix.PosSemidef.diagonal hD



theorem info_startInfo (X : Fin n → Vec ι) (D : ι → ℝ) (k : ℕ) (ω : ℕ → Vec ι × E) :
    R.info b (R.startInfo b X D) k ω =
      ∑ j, R.weight ⟪b, X j⟫ • rankOne ℝ (X j) (X j) +
        ∑ j ∈ Finset.range k, R.weight ⟪b, (ω j).1⟫ • rankOne ℝ (ω j).1 (ω j).1 +
          Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal D) := by
  rw [info_eq_sum, startInfo, add_right_comm]

end Start

section Law

variable (P : Measure (Vec ι)) [IsProbabilityMeasure P]

theorem measurable_scale : Measurable fun q : (Vec ι × Mat ι) × Vec ι =>
    R.scale b q.1.1 q.1.2 q.2 := by
  have h0 : Measurable fun J : Mat ι => J⁻¹ʳ := measurable_inverse
  have hc : Continuous fun p : Mat ι × Vec ι => ⟪p.2, p.1 p.2⟫ := by fun_prop
  have hp : Measurable fun q : (Vec ι × Mat ι) × Vec ι => (q.1.2⁻¹ʳ, q.2) :=
    (h0.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  have h1 := hc.measurable.comp hp
  simp only [Function.comp_def] at h1
  have h2 : Measurable fun q : (Vec ι × Mat ι) × Vec ι => R.weight ⟪b, q.2⟫ :=
    R.measurable_weight.comp (by fun_prop)
  have h3 : Measurable fun q : (Vec ι × Mat ι) × Vec ι => R.weight ⟪q.1.1, q.2⟫ :=
    R.measurable_weight.comp (by fun_prop)
  exact ((h2.div h3).mul (measurable_const.add (h2.mul h1))).sqrt



noncomputable def pairLaw : Kernel (Vec ι × Mat ι) (Vec ι × E) :=
  Kernel.const _ P ⊗ₖ
    R.law.comap (fun q : (Vec ι × Mat ι) × Vec ι => ⟪q.1.1, q.2⟫) (by fun_prop)

instance : IsMarkovKernel (R.pairLaw P) := by
  unfold pairLaw
  infer_instance



noncomputable def gradientModel : GradientModel (Vec ι × Mat ι) (Vec ι × E) where
  law := R.pairLaw P
  isMarkovKernel_law := inferInstance
  gradient q := (R.scale b q.1.1 q.1.2 q.2.1 •
    (q.1.2 + R.weight ⟪b, q.2.1⟫ • rankOne ℝ q.2.1 q.2.1)⁻¹ʳ
      (R.score (⟪q.1.1, q.2.1⟫, q.2.2) • q.2.1), R.weight ⟪b, q.2.1⟫ • rankOne ℝ q.2.1 q.2.1)
  measurable_gradient := by
    have h0 : Measurable fun J : Mat ι => J⁻¹ʳ := measurable_inverse
    have hc : Continuous fun p : Mat ι × Vec ι => p.1 p.2 := by fun_prop
    have h1 : Measurable fun q : (Vec ι × Mat ι) × (Vec ι × E) =>
        R.weight ⟪b, q.2.1⟫ • rankOne ℝ q.2.1 q.2.1 :=
      (R.measurable_weight.comp (by fun_prop)).smul
        (continuous_rankOne_self.measurable.comp (measurable_fst.comp measurable_snd))
    have h2 : Measurable fun q : (Vec ι × Mat ι) × (Vec ι × E) =>
        R.score (⟪q.1.1, q.2.1⟫, q.2.2) • q.2.1 :=
      (R.measurable_score.comp (by fun_prop)).smul (measurable_fst.comp measurable_snd)
    have hp : Measurable fun q : (Vec ι × Mat ι) × (Vec ι × E) =>
        ((q.1.2 + R.weight ⟪b, q.2.1⟫ • rankOne ℝ q.2.1 q.2.1)⁻¹ʳ,
          R.score (⟪q.1.1, q.2.1⟫, q.2.2) • q.2.1) :=
      (h0.comp ((measurable_snd.comp measurable_fst).add h1)).prodMk h2
    have h3 := hc.measurable.comp hp
    simp only [Function.comp_def] at h3
    exact (((R.measurable_scale b).comp (by fun_prop : Measurable
      fun q : (Vec ι × Mat ι) × (Vec ι × E) => (q.1, q.2.1))).smul h3).prodMk h1

 
theorem path_eq (k : ℕ) (ω : ℕ → Vec ι × E) :
    (R.gradientModel b P).path (fun _ => 1) (b, A) k ω = (R.coef b A k ω, R.info b A k ω) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [GradientModel.path_succ, ih, one_smul]
    rfl

@[fun_prop]
theorem measurable_coef (k : ℕ) : Measurable (R.coef b A k) := by
  have h := ((R.gradientModel b (Measure.dirac 0)).measurable_path (fun _ => 1) (b, A) k).fst
  simpa only [path_eq] using h

@[fun_prop]
theorem measurable_info (k : ℕ) : Measurable (R.info b A k) := by
  have h := ((R.gradientModel b (Measure.dirac 0)).measurable_path (fun _ => 1) (b, A) k).snd
  simpa only [path_eq] using h

 
theorem stronglyMeasurable_coef (k : ℕ) :
    StronglyMeasurable[prefixFiltration (Vec ι × E) k] (R.coef b A k) := by
  have h := (R.gradientModel b (Measure.dirac 0)).stronglyMeasurable_path (fun _ => 1) (b, A) k
  rw [futureFiltration_eq_prefixFiltration] at h
  simpa only [path_eq] using continuous_fst.comp_stronglyMeasurable h

 
theorem stronglyMeasurable_info (k : ℕ) :
    StronglyMeasurable[prefixFiltration (Vec ι × E) k] (R.info b A k) := by
  have h := (R.gradientModel b (Measure.dirac 0)).stronglyMeasurable_path (fun _ => 1) (b, A) k
  rw [futureFiltration_eq_prefixFiltration] at h
  simpa only [path_eq] using continuous_snd.comp_stronglyMeasurable h

 
def withCovariate (k : ℕ) (ω : ℕ → Vec ι × E) : (Fin k → Vec ι × E) × Vec ι :=
  (samplePrefix k ω, (ω k).1)

omit [Fintype ι] in
@[fun_prop]
theorem measurable_withCovariate (k : ℕ) :
    Measurable (withCovariate k : (ℕ → Vec ι × E) → _) :=
  (measurable_samplePrefix k).prodMk (measurable_pi_apply k).fst

 
@[instance_reducible]
def pastCovariate (ι E : Type u) [MeasurableSpace E] (k : ℕ) : MeasurableSpace (ℕ → Vec ι × E) :=
  MeasurableSpace.comap (withCovariate k) inferInstance

omit [Fintype ι] in
theorem prefixFiltration_le_pastCovariate (k : ℕ) :
    prefixFiltration (Vec ι × E) k ≤ pastCovariate ι E k :=
  (measurable_fst.comp (comap_measurable (withCovariate k))).comap_le

variable [StandardBorelSpace E] [Nonempty E]




noncomputable def resampling : Measure (ℕ → Vec ι × E) :=
  (R.gradientModel b P).resampling (fun _ => 1) (b, A)

instance : IsProbabilityMeasure (R.resampling b A P) := by
  unfold resampling
  infer_instance

 
theorem hasCondDistrib_pair (k : ℕ) :
    HasCondDistrib (fun ω : ℕ → Vec ι × E => ((ω k).1, (ω k).2)) (withStart (b, A) k)
      (Kernel.const _ P ⊗ₖ R.law.comap
        (fun q : History (Vec ι × Mat ι) (Vec ι × E) k × Vec ι =>
          ⟪((R.gradientModel b P).state (fun _ => 1) k q.1).1, q.2⟫) (by fun_prop))
      (R.resampling b A P) := by
  have h1 := (R.gradientModel b P).resampling_draw (fun _ => 1) (b, A) k
  have h2 : (R.gradientModel b P).rule (fun _ => 1) k = Kernel.const _ P ⊗ₖ R.law.comap
      (fun q : History (Vec ι × Mat ι) (Vec ι × E) k × Vec ι =>
        ⟪((R.gradientModel b P).state (fun _ => 1) k q.1).1, q.2⟫) (by fun_prop) := by
    ext z s hs
    change R.pairLaw P ((R.gradientModel b P).state (fun _ => 1) k z) s = _
    rw [pairLaw, Kernel.compProd_apply hs, Kernel.compProd_apply hs]
    rfl
  rw [← h2]
  exact h1



theorem hasLaw_covariate (k : ℕ) :
    HasLaw (fun ω => (ω k).1) P (R.resampling b A P) ∧
      IndepFun (samplePrefix k) (fun ω => (ω k).1) (R.resampling b A P) := by
  have h1 := (R.hasCondDistrib_pair b A P k).fst
  rw [Kernel.fst_compProd] at h1
  have h2 : HasLaw (fun ω => (ω k).1) P (R.resampling b A P) := h1.hasLaw_of_const
  refine ⟨h2, (indepFun_iff_hasCondDistrib_const_of_hasLaw
    (measurable_samplePrefix k).aemeasurable h2).2 ?_⟩
  exact hasCondDistrib_comp h1 measurable_snd fun _ => rfl



theorem hasCondDistrib_outcome (k : ℕ) {S : Type*} [MeasurableSpace S]
    {f : (Fin k → Vec ι × E) × Vec ι → S} (hf : Measurable f) {t : S → ℝ} (ht : Measurable t)
    (he : ∀ ω, t (f (withCovariate k ω)) = ⟪R.coef b A k ω, (ω k).1⟫) :
    HasCondDistrib (fun ω => (ω k).2) (fun ω => f (withCovariate k ω)) (R.law.comap t ht)
      (R.resampling b A P) := by
  have h1 := (R.hasCondDistrib_pair b A P k).of_compProd
  refine hasCondDistrib_comp h1 (f := fun q => f (q.1.2, q.2)) (hf.comp (by fun_prop)) fun ω => ?_
  rw [Kernel.comap_apply, Kernel.comap_apply]
  refine congrArg R.law ((he ω).trans ?_)
  exact congrArg (fun p : Vec ι × Mat ι => ⟪p.1, (ω k).1⟫) (R.path_eq b A P k ω).symm



theorem condDistrib_outcome (k : ℕ) : ∀ᵐ ω ∂(R.resampling b A P),
    condDistrib (fun ω => (ω k).2) (withCovariate k) (R.resampling b A P) (withCovariate k ω) =
      R.law ⟪R.coef b A k ω, (ω k).1⟫ := by
  have ht : Measurable fun z : (Fin k → Vec ι × E) × Vec ι =>
      ⟪((R.gradientModel b P).state (fun _ => 1) k ((b, A), z.1)).1, z.2⟫ := by fun_prop
  have he (ω : ℕ → Vec ι × E) :
      ⟪((R.gradientModel b P).state (fun _ => 1) k ((b, A), (withCovariate k ω).1)).1,
        (withCovariate k ω).2⟫ = ⟪R.coef b A k ω, (ω k).1⟫ :=
    congrArg (fun p : Vec ι × Mat ι => ⟪p.1, (ω k).1⟫) (R.path_eq b A P k ω)
  have h1 := R.hasCondDistrib_outcome b A P k measurable_id ht he
  have h2 := (hasCondDistrib_iff_condDistrib_ae_eq (measurable_withCovariate k).aemeasurable
    (measurable_pi_apply k).snd.aemeasurable).1 h1
  filter_upwards [ae_of_ae_map (measurable_withCovariate k).aemeasurable h2] with ω hω
  refine hω.trans ?_
  rw [Kernel.comap_apply]
  exact congrArg R.law (he ω)

end Law

end ScoreFamily

end CovarianceLoss.DesignScore

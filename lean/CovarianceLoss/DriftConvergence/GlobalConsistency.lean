import CovarianceLoss.DriftConvergence.Blum
import CovarianceLoss.DriftConvergence.Gladyshev
import CovarianceLoss.DriftConvergence.IndependentObservations
import CovarianceLoss.PersistentCoverage.DriftCriterion















namespace CovarianceLoss.DriftConvergence

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.PersistentCoverage
open scoped Topology ENNReal RealInnerProductSpace

universe u

section SquaredNorm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

 
theorem taylorTerm_norm_sq {a : ℝ} (ha : a ≠ 0) (x y : H) :
    taylorTerm (fun x : H => ‖x‖ ^ 2) a x y = 2 * ‖y‖ ^ 2 := by
  have h1 : fderiv ℝ (fun x : H => ‖x‖ ^ 2) x y = 2 * ⟪x, y⟫ := by
    rw [fderiv_norm_sq_apply]
    simp
  rw [taylorTerm, h1, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs]
  field_simp
  ring

 
theorem lyapunovDrift_norm_sq [MeasurableSpace H] (κ : Kernel H H) (x : H) :
    lyapunovDrift κ (fun x : H => ‖x‖ ^ 2) x = 2 * ⟪x, meanResponse κ x⟫ := by
  rw [lyapunovDrift, fderiv_norm_sq_apply]
  simp

end SquaredNorm

section Response

variable {E : Type u} [Fintype E] [DecidableEq E] (S : PersistentSmoother E)

omit [DecidableEq E] in
theorem measurableSet_openSimplex : MeasurableSet (openSimplex E) := by
  have h1 : openSimplex E = (⋂ i, {q : EuclideanSpace ℝ E | 0 < q i}) ∩ {q | ∑ i, q i = 1} := by
    ext q
    simp [openSimplex]
  rw [h1]
  refine (MeasurableSet.iInter fun i => ?_).inter ?_
  · exact measurableSet_lt measurable_const (by fun_prop)
  · exact measurableSet_eq_fun (by fun_prop) measurable_const

theorem measurable_row (y : E) : Measurable fun q : openSimplex E => S.row q y := by
  have h1 : Measurable fun q : openSimplex E => S.kernel q y :=
    (measurable_pi_apply y).comp S.measurable_kernel
  have h2 : (fun q : openSimplex E => S.row q y) = fun q => WithLp.toLp 2 (S.kernel q y) := by
    funext q
    ext j
    exact S.row_apply q y j
  rw [h2]
  exact (WithLp.measurable_toLp 2 _).comp h1

theorem measurable_blumResponse (p : openSimplex E) (y : E) :
    Measurable fun x => blumResponse S p x y := by
  classical
  have h1 : MeasurableSet {x : EuclideanSpace ℝ E | x + p ∈ openSimplex E} :=
    measurableSet_openSimplex.preimage (measurable_id.add_const _)
  have h2 : Measurable fun x : {x : EuclideanSpace ℝ E | x + p ∈ openSimplex E} =>
      S.row ⟨x + p, x.2⟩ y - ((x : EuclideanSpace ℝ E) + p) :=
    ((measurable_row S y).comp (Measurable.subtype_mk
      (measurable_subtypeVal.add_const _))).sub (measurable_subtypeVal.add_const _)
  have h3 : Measurable fun x : ({x : EuclideanSpace ℝ E | x + p ∈ openSimplex E}ᶜ : Set _) =>
      -((1 + ‖(x : EuclideanSpace ℝ E)‖)⁻¹ • (x : EuclideanSpace ℝ E)) := by fun_prop
  exact Measurable.dite h2 h3 h1

variable [MeasurableSpace E] [MeasurableSingletonClass E]

theorem measurable_blumResponse_prod (p : openSimplex E) :
    Measurable fun z : EuclideanSpace ℝ E × E => blumResponse S p z.1 z.2 :=
  measurable_from_prod_countable_left (measurable_blumResponse S p)

end Response

section Routes

variable {E : Type u} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {a : ℝ} (S : PersistentSmoother E) (ha : 0 < a) (q₀ p : openSimplex E) {κ₀ : ℝ}

 
theorem ae_tendsto_state_of_robbinsSiegmund (hκ : 0 < κ₀) (h : IsRadiallyCoercive S p κ₀) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => S.state ha q₀ n (samplePrefix n ω)) atTop (𝓝 p) := by
  have h0 (n : ℕ) (ω : ℕ → E) : 0 ≤ sqError S ha q₀ p n ω := sq_nonneg _
  have hZ := stronglyAdapted_sqError S ha q₀ p
  filter_upwards [ae_tendsto_of_condExp_le (z := sqError S ha q₀ p) (β := fun _ _ => 0)
    (ξ := fun n _ => 4 * ((a + n + 1)⁻¹) ^ 2)
    (ζ := fun n ω => 2 * κ₀ * (a + n + 1)⁻¹ * sqError S ha q₀ p n ω) hZ
    (fun n => stronglyMeasurable_const) (fun n => stronglyMeasurable_const)
    (fun n => (hZ n).const_mul _) h0 (fun _ _ => le_rfl) (fun n ω => by positivity)
    (fun n ω => mul_nonneg (by positivity) (h0 n ω)) (integrable_sqError S ha q₀ p)
    fun n => by
      filter_upwards [condExp_sqError_le S ha q₀ p h n] with ω h1
      refine h1.trans (le_of_eq ?_)
      ring] with ω h1
  obtain ⟨⟨l, hl⟩, h2⟩ := h1 summable_zero ((summable_gain_sq ha.le).mul_left 4)
  have h3 : l = 0 := by
    refine eq_zero_of_summable_mul (fun n => by positivity) (not_summable_gain ha.le)
      (fun n => h0 n ω) hl ((h2.mul_left (2 * κ₀)⁻¹).congr fun n => ?_)
    field_simp
  rw [h3] at hl
  rw [tendsto_subtype_rng, tendsto_iff_norm_sub_tendsto_zero]
  have h5 := (Real.continuous_sqrt.tendsto 0).comp hl
  rw [Real.sqrt_zero] at h5
  exact h5.congr fun n => Real.sqrt_sq (norm_nonneg _)

 
theorem ae_tendsto_state_of_blum (hκ : 0 < κ₀) (h : IsRadiallyCoercive S p κ₀) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => S.state ha q₀ n (samplePrefix n ω)) atTop (𝓝 p) := by
  have hΦ := measurable_blumResponse_prod S p
  have h1 := ae_tendsto_of_blum
    (μ := Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))
    (κ := responseKernel (vecLaw (p : EuclideanSpace ℝ E)) hΦ)
    (fun x => (integrable_responseKernel_iff _ hΦ measurable_id.stronglyMeasurable x).2
      Integrable.of_finite)
    (by
      rw [meanResponse_responseKernel]
      have h2 := integral_increment_self S p
      simp only [← blumResponse_sub S p p, sub_self] at h2
      exact h2)
    (g := fun n : ℕ => (a + n + 1)⁻¹) (fun n => by positivity) (not_summable_gain ha.le)
    (summable_gain_sq ha.le) (contDiff_norm_sq ℝ) (fun x => sq_nonneg _)
    (fun ε hε => by
      obtain ⟨δ, hδ, h2⟩ := exists_drift_blumResponse_le S hκ h hε
      refine ⟨δ, hδ, fun x hx => ?_⟩
      rw [lyapunovDrift_norm_sq, meanResponse_responseKernel]
      exact h2 x hx)
    (fun ε hε => ⟨ε ^ 2, by positivity, fun x hx => by
      rw [norm_zero, zero_pow two_ne_zero, sub_zero, abs_of_nonneg (sq_nonneg _)]
      gcongr⟩)
    (V := 8) (fun n x => by
      have h2 : (0 : ℝ) < (a + n + 1)⁻¹ := by positivity
      have h3 : taylorTerm (fun x : EuclideanSpace ℝ E => ‖x‖ ^ 2) (a + n + 1)⁻¹ x =
          fun y => 2 * ‖y‖ ^ 2 := funext fun y => taylorTerm_norm_sq h2.ne' x y
      have h4 : StronglyMeasurable fun y : EuclideanSpace ℝ E => 2 * ‖y‖ ^ 2 := by fun_prop
      rw [h3, integrable_responseKernel_iff _ hΦ h4, integral_responseKernel _ hΦ h4,
        integral_const_mul]
      exact ⟨Integrable.of_finite, secondOrder_blumResponse_le S p x⟩)
    (x := fun n ω => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - p)
    (y := fun n ω =>
      blumResponse S p ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - p) (ω n))
    (fun n => (Measurable.of_discrete (f := fun z : Fin n → E =>
      (S.state ha q₀ n z : EuclideanSpace ℝ E) - p)).comp (measurable_samplePrefix n))
    (hasResponseLaw_of_independent _ hΦ
      (x := fun n z => (S.state ha q₀ n z : EuclideanSpace ℝ E) - p)
      fun n => Measurable.of_discrete)
    (fun n => ae_of_all _ fun ω => by
      rw [samplePrefix_succ]
      exact state_sub_snoc S ha q₀ p n _ _)
  filter_upwards [h1] with ω h2
  rw [tendsto_subtype_rng]
  have h3 := h2.add_const (p : EuclideanSpace ℝ E)
  rw [zero_add] at h3
  exact h3.congr fun n => sub_add_cancel _ _



theorem ae_tendsto_state_of_gladyshev (hκ : 0 < κ₀) (h : IsRadiallyCoercive S p κ₀) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => S.state ha q₀ n (samplePrefix n ω)) atTop (𝓝 p) := by
  have hΦ : Measurable fun z : EuclideanSpace ℝ E × E => -blumResponse S p (z.1 - p) z.2 :=
    ((measurable_blumResponse_prod S p).comp
      ((measurable_fst.sub_const _).prodMk measurable_snd)).neg
  obtain ⟨h1, -⟩ := gladyshev_conditions S hκ h
  have h2 := ae_tendsto_of_gladyshev
    (μ := Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))
    (κ := responseKernel (vecLaw (p : EuclideanSpace ℝ E)) hΦ) (θ := (p : EuclideanSpace ℝ E))
    (α := 0) (g := fun n : ℕ => (a + n + 1)⁻¹) (fun n => by positivity) (not_summable_gain ha.le)
    (summable_gain_sq ha.le)
    (fun ε hε => by
      obtain ⟨δ, hδ, h3⟩ := h1 ε hε
      refine ⟨δ, hδ, fun x hx _ => ?_⟩
      rw [meanResponse_responseKernel, sub_zero]
      exact h3 x hx.le)
    (d := 4) four_pos
    (fun x => by
      rw [lintegral_responseKernel _ hΦ (by fun_prop)]
      refine (lintegral_mono (g := fun _ => ENNReal.ofReal 4) fun w => ?_).trans ?_
      · change ‖-blumResponse S p (x - p) w‖ₑ ^ 2 ≤ ENNReal.ofReal 4
        rw [eNorm_neg, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [norm_blumResponse_le S p (x - p) w, norm_nonneg (blumResponse S p (x - p) w)]
      · rw [lintegral_const, measure_univ, mul_one]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ‖x‖]))
    (x := fun n ω => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E))
    (y := fun n ω =>
      -blumResponse S p ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - p) (ω n))
    (fun n => (Measurable.of_discrete (f := fun z : Fin n → E =>
      (S.state ha q₀ n z : EuclideanSpace ℝ E))).comp (measurable_samplePrefix n))
    (hasResponseLaw_of_independent _ hΦ
      (x := fun n z => (S.state ha q₀ n z : EuclideanSpace ℝ E)) fun n => Measurable.of_discrete)
    (fun n => ae_of_all _ fun ω => by
      have h3 := state_sub_snoc S ha q₀ p n (samplePrefix n ω) (ω n)
      rw [← samplePrefix_succ, sub_eq_iff_eq_add] at h3
      rw [h3, sub_zero, smul_neg]
      abel)
  filter_upwards [h2] with ω h3
  rw [tendsto_subtype_rng]
  exact h3

end Routes

end CovarianceLoss.DriftConvergence

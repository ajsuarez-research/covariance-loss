import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure











namespace CovarianceLoss.GaussianInterval

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real

 
noncomputable def oddPart (z : ℝ) (g : C(AddCircle (4 * z), ℂ)) (x : ℝ) : ℂ :=
  g ((x + z : ℝ) : AddCircle (4 * z)) - g ((-(x + z) : ℝ) : AddCircle (4 * z))

variable {z : ℝ}

theorem continuous_oddPart (g : C(AddCircle (4 * z), ℂ)) : Continuous (oddPart z g) := by
  unfold oddPart
  exact (g.continuous.comp ((AddCircle.continuous_mk' (4 * z)).comp (by fun_prop))).sub
    (g.continuous.comp ((AddCircle.continuous_mk' (4 * z)).comp (by fun_prop)))

theorem norm_oddPart_le [Fact (0 < 4 * z)] (g : C(AddCircle (4 * z), ℂ)) (x : ℝ) :
    ‖oddPart z g x‖ ≤ 2 * ‖g‖ := by
  refine (norm_sub_le _ _).trans ?_
  have h1 := g.norm_coe_le_norm ((x + z : ℝ) : AddCircle (4 * z))
  have h2 := g.norm_coe_le_norm ((-(x + z) : ℝ) : AddCircle (4 * z))
  linarith

theorem integrable_oddPart [Fact (0 < 4 * z)] (g : C(AddCircle (4 * z), ℂ)) (μ : Measure ℝ)
    [IsFiniteMeasure μ] : Integrable (oddPart z g) μ :=
  Integrable.of_bound (continuous_oddPart g).aestronglyMeasurable (2 * ‖g‖)
    (ae_of_all _ (norm_oddPart_le g))

theorem oddPart_fourier (hz : 0 < z) (n : ℤ) (x : ℝ) :
    oddPart z (AddCircle.fourier n) x =
      2 * Complex.I * (Real.sin (n * π / (2 * z) * (x + z)) : ℝ) := by
  have h1 : (2 * π * Complex.I * n * ((x + z : ℝ) : ℂ) / ((4 * z : ℝ) : ℂ) : ℂ) =
      ((n * π / (2 * z) * (x + z) : ℝ) : ℂ) * Complex.I := by
    have h2 : (z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
    push_cast
    field_simp
    ring
  have h3 : (2 * π * Complex.I * n * ((-(x + z) : ℝ) : ℂ) / ((4 * z : ℝ) : ℂ) : ℂ) =
      -((n * π / (2 * z) * (x + z) : ℝ) : ℂ) * Complex.I := by
    rw [neg_mul, ← h1]
    push_cast
    ring
  rw [oddPart, AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply, h1, h3,
    Complex.ofReal_sin, Complex.sin]
  have h4 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (Complex.exp (((n * π / (2 * z) * (x + z) : ℝ) : ℂ) * Complex.I) -
    Complex.exp (-((n * π / (2 * z) * (x + z) : ℝ) : ℂ) * Complex.I)) * h4

theorem integral_oddPart_fourier (hz : 0 < z) (n : ℤ) (μ : Measure ℝ) :
    ∫ x, oddPart z (AddCircle.fourier n) x ∂μ =
      2 * Complex.I * ((∫ x, Real.sin (n * π / (2 * z) * (x + z)) ∂μ : ℝ) : ℂ) := by
  simp only [oddPart_fourier hz]
  rw [integral_const_mul, integral_complex_ofReal]

variable {ι : Type*} {l : Filter ι} {L : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}

 
theorem tendsto_integral_oddPart (hz : 0 < z)
    (hsin : ∀ k : ℕ, Tendsto (fun i => ∫ x, Real.sin (k * π / (2 * z) * (x + z)) ∂(L i : Measure ℝ))
      l (𝓝 (∫ x, Real.sin (k * π / (2 * z) * (x + z)) ∂(ν : Measure ℝ))))
    (g : C(AddCircle (4 * z), ℂ)) :
    Tendsto (fun i => ∫ x, oddPart z g x ∂(L i : Measure ℝ)) l
      (𝓝 (∫ x, oddPart z g x ∂(ν : Measure ℝ))) := by
  have : Fact (0 < 4 * z) := ⟨by linarith⟩
  let S : Submodule ℂ C(AddCircle (4 * z), ℂ) :=
    { carrier := {g | Tendsto (fun i => ∫ x, oddPart z g x ∂(L i : Measure ℝ)) l
        (𝓝 (∫ x, oddPart z g x ∂(ν : Measure ℝ)))}
      add_mem' := fun {g₁ g₂} h₁ h₂ => by
        have h (μ : Measure ℝ) [IsFiniteMeasure μ] : ∫ x, oddPart z (g₁ + g₂) x ∂μ =
            ∫ x, oddPart z g₁ x ∂μ + ∫ x, oddPart z g₂ x ∂μ := by
          rw [← integral_add (integrable_oddPart g₁ μ) (integrable_oddPart g₂ μ)]
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          simp only [oddPart, add_apply]
          ring
        rw [mem_ofPred_eq, h]
        simp only [h]
        exact Tendsto.add h₁ h₂
      zero_mem' := by
        have h (μ : Measure ℝ) : ∫ x, oddPart z 0 x ∂μ = 0 := by
          simp [oddPart]
        rw [mem_ofPred_eq, h]
        simp only [h]
        exact tendsto_const_nhds
      smul_mem' := fun c g₁ h₁ => by
        have h (μ : Measure ℝ) : ∫ x, oddPart z (c • g₁) x ∂μ = c * ∫ x, oddPart z g₁ x ∂μ := by
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          simp only [oddPart, smul_apply, smul_eq_mul]
          ring
        rw [mem_ofPred_eq, h]
        simp only [h]
        exact Tendsto.const_mul c h₁ }
  have hnat (k : ℕ) : AddCircle.fourier (T := 4 * z) (k : ℤ) ∈ S := by
    have h : Tendsto (fun i => ∫ x, oddPart z (AddCircle.fourier (k : ℤ)) x ∂(L i : Measure ℝ)) l
        (𝓝 (∫ x, oddPart z (AddCircle.fourier (k : ℤ)) x ∂(ν : Measure ℝ))) := by
      simp only [integral_oddPart_fourier hz, Int.cast_natCast]
      exact Tendsto.const_mul _ ((Complex.continuous_ofReal.tendsto _).comp (hsin k))
    exact h
  have hspan : Submodule.span ℂ (range (@AddCircle.fourier (4 * z))) ≤ S := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨n, rfl⟩
    obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact hnat k
    · have h1 (x : ℝ) : oddPart z (AddCircle.fourier (-(k : ℤ))) x =
          -oddPart z (AddCircle.fourier (k : ℤ)) x := by
        rw [oddPart_fourier hz, oddPart_fourier hz, Int.cast_neg, neg_mul, neg_div, neg_mul,
          Real.sin_neg, Complex.ofReal_neg, mul_neg]
      have h : Tendsto (fun i => ∫ x, oddPart z (AddCircle.fourier (-(k : ℤ))) x
          ∂(L i : Measure ℝ)) l
          (𝓝 (∫ x, oddPart z (AddCircle.fourier (-(k : ℤ))) x ∂(ν : Measure ℝ))) := by
        simp only [h1, integral_neg]
        exact Tendsto.neg (hnat k)
      exact h
  have hclosed : IsClosed (S : Set C(AddCircle (4 * z), ℂ)) := by
    refine isClosed_of_closure_subset fun g hg => ?_
    change Tendsto _ _ _
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨g', hg', hd⟩ := Metric.mem_closure_iff.1 hg (ε / 8) (by positivity)
    have h1 (μ : Measure ℝ) [IsProbabilityMeasure μ] :
        ‖∫ x, oddPart z g x ∂μ - ∫ x, oddPart z g' x ∂μ‖ ≤ ε / 4 := by
      rw [← integral_sub (integrable_oddPart g μ) (integrable_oddPart g' μ)]
      have h2 : ∀ᵐ x ∂μ, ‖oddPart z g x - oddPart z g' x‖ ≤ ε / 4 := ae_of_all _ fun x => by
        have h3 : oddPart z g x - oddPart z g' x = oddPart z (g - g') x := by
          simp only [oddPart, sub_apply]
          ring
        rw [h3]
        refine (norm_oddPart_le _ _).trans ?_
        rw [← dist_eq_norm]
        linarith
      simpa using norm_integral_le_of_norm_le_const h2
    have h2 : ∀ᶠ i in l, dist (∫ x, oddPart z g' x ∂(L i : Measure ℝ))
        (∫ x, oddPart z g' x ∂(ν : Measure ℝ)) < ε / 4 :=
      (Metric.tendsto_nhds.1 (show Tendsto _ _ _ from hg')) _ (by positivity)
    filter_upwards [h2] with i hi
    rw [dist_eq_norm] at hi ⊢
    have h3 := h1 (L i : Measure ℝ)
    have h4 := h1 (ν : Measure ℝ)
    rw [norm_sub_rev] at h4
    calc ‖∫ x, oddPart z g x ∂(L i : Measure ℝ) - ∫ x, oddPart z g x ∂(ν : Measure ℝ)‖
        = ‖(∫ x, oddPart z g x ∂(L i : Measure ℝ) - ∫ x, oddPart z g' x ∂(L i : Measure ℝ)) +
          (∫ x, oddPart z g' x ∂(L i : Measure ℝ) - ∫ x, oddPart z g' x ∂(ν : Measure ℝ)) +
          (∫ x, oddPart z g' x ∂(ν : Measure ℝ) - ∫ x, oddPart z g x ∂(ν : Measure ℝ))‖ := by
          congr 1
          ring
      _ ≤ ε / 4 + ε / 4 + ε / 4 := (norm_add₃_le).trans (by gcongr)
      _ < ε := by linarith
  have htop : (⊤ : Submodule ℂ C(AddCircle (4 * z), ℂ)) ≤ S := by
    rw [← AddCircle.span_fourier_closure_eq_top]
    exact Submodule.topologicalClosure_minimal _ hspan hclosed
  exact htop (Submodule.mem_top (x := g))



theorem exists_affine_add_oddPart (hz : 0 < z) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∃ (A b : ℝ) (g : C(AddCircle (4 * z), ℂ)), ∀ x, |x| ≤ z →
      φ x = A + b * x + (oddPart z g x).re := by
  have : Fact (0 < 4 * z) := ⟨by linarith⟩
  set b : ℝ := (φ z - φ (-z)) / (2 * z) with hb
  set A : ℝ := φ (-z) + b * z with hA
  set F : ℝ → ℝ := fun y => φ (y - z) - (A + b * (y - z)) with hF
  have hF0 : F 0 = 0 := by
    simp only [hF, zero_sub, hA]
    ring
  have hF2 : F (2 * z) = 0 := by
    have h1 : 2 * z - z = z := by ring
    simp only [hF, h1, hA, hb]
    field_simp
    ring
  have hFc : Continuous F := by
    simp only [hF]
    fun_prop
  set f : ℝ → ℂ := fun y => ((F (min (max y 0) (2 * z)) : ℝ) : ℂ) with hf
  have hfc : Continuous f :=
    Complex.continuous_ofReal.comp (hFc.comp ((continuous_id.max continuous_const).min
      continuous_const))
  have hneg {y : ℝ} (hy : y ≤ 0) : f y = 0 := by
    simp only [hf, max_eq_right hy, min_eq_left (by linarith : (0 : ℝ) ≤ 2 * z), hF0,
      Complex.ofReal_zero]
  have hmid {y : ℝ} (h0 : 0 ≤ y) (h2 : y ≤ 2 * z) : f y = (F y : ℝ) := by
    simp only [hf, max_eq_left h0, min_eq_left h2]
  have hend : f (-(2 * z)) = f (-(2 * z) + 4 * z) := by
    have h1 : -(2 * z) + 4 * z = 2 * z := by ring
    rw [h1, hneg (by linarith), hmid (by linarith) le_rfl, hF2, Complex.ofReal_zero]
  refine ⟨A, b, ⟨AddCircle.liftIco (4 * z) (-(2 * z)) f,
    AddCircle.liftIco_continuous hend hfc.continuousOn⟩, fun x hx => ?_⟩
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  have h1 : AddCircle.liftIco (4 * z) (-(2 * z)) f ((-(x + z) : ℝ) : AddCircle (4 * z)) = 0 := by
    rw [AddCircle.liftIco_coe_apply ⟨by linarith, by linarith⟩, hneg (by linarith)]
  have h2 : AddCircle.liftIco (4 * z) (-(2 * z)) f ((x + z : ℝ) : AddCircle (4 * z)) =
      (F (x + z) : ℝ) := by
    rcases hx2.lt_or_eq with h | h
    · rw [AddCircle.liftIco_coe_apply ⟨by linarith, by linarith⟩, hmid (by linarith) (by linarith)]
    · have h3 : x + z = -(2 * z) + 4 * z := by
        rw [h]
        ring
      rw [h3, AddCircle.coe_add_period, AddCircle.liftIco_coe_apply ⟨le_rfl, by linarith⟩, hend,
        hmid (by linarith) (by linarith)]
  simp only [oddPart, ContinuousMap.coe_mk]
  rw [h1, h2, sub_zero, Complex.ofReal_re, hF]
  simp only [add_sub_cancel_right]
  ring



theorem tendsto_integral_zero_of_vanishes (hz : 0 < z) {C₂ : ℝ}
    (hL : ∀ i, Integrable (fun x => x ^ 2) (L i : Measure ℝ))
    (hL2 : ∀ i, ∫ x, x ^ 2 ∂(L i : Measure ℝ) ≤ C₂)
    (htail : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun i => (L i : Measure ℝ).real {x | z + δ < |x|}) l (𝓝 0))
    {r : ℝ → ℝ} (hr : Continuous r) (hr0 : ∀ x, |x| ≤ z → r x = 0) {C : ℝ}
    (hC : ∀ x, |r x| ≤ C * (1 + |x|)) :
    Tendsto (fun i => ∫ x, r x ∂(L i : Measure ℝ)) l (𝓝 0) := by
  have hC0 : 0 ≤ C := by
    have h := (abs_nonneg _).trans (hC 0)
    simpa using h
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ : ∃ δ > 0, ∀ x, |x| ≤ z + δ → |r x| ≤ ε / 4 := by
    have h1 := Metric.continuousAt_iff.1 (hr.continuousAt (x := z)) (ε / 4) (by positivity)
    have h2 := Metric.continuousAt_iff.1 (hr.continuousAt (x := -z)) (ε / 4) (by positivity)
    obtain ⟨δ₁, hδ₁, h1⟩ := h1
    obtain ⟨δ₂, hδ₂, h2⟩ := h2
    refine ⟨min δ₁ δ₂ / 2, by positivity, fun x hx => ?_⟩
    have h3 : min δ₁ δ₂ / 2 < δ₁ := by
      have := min_le_left δ₁ δ₂
      linarith
    have h4 : min δ₁ δ₂ / 2 < δ₂ := by
      have := min_le_right δ₁ δ₂
      linarith
    rcases le_or_gt |x| z with h | h
    · rw [hr0 x h, abs_zero]
      positivity
    · rcases le_or_gt 0 x with h5 | h5
      · rw [abs_of_nonneg h5] at hx h
        have h6 := h1 (x := x) (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
        rw [hr0 z (abs_of_pos hz).le, dist_zero_right, Real.norm_eq_abs] at h6
        exact h6.le
      · rw [abs_of_neg h5] at hx h
        have h6 := h2 (x := x) (by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith)
        rw [hr0 (-z) (by rw [abs_neg, abs_of_pos hz]), dist_zero_right, Real.norm_eq_abs] at h6
        exact h6.le
  have hC2 : 0 ≤ max C₂ 0 := le_max_right _ _
  set M : ℝ := 4 * C * max C₂ 0 / ε + 1 with hM
  have hM1 : 0 < M := by positivity
  have hM2 : C / M * max C₂ 0 ≤ ε / 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hM1, hM]
    have h1 : ε / 4 * (4 * C * max C₂ 0 / ε + 1) = C * max C₂ 0 + ε / 4 := by
      field_simp
    rw [h1]
    linarith
  have hS : MeasurableSet {x : ℝ | z + δ < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hpoint (x : ℝ) : |r x| ≤ ε / 4 +
      {x : ℝ | z + δ < |x|}.indicator (fun _ => C * (1 + M)) x + C / M * x ^ 2 := by
    have h0 : 0 ≤ C / M * x ^ 2 := by positivity
    by_cases hx : z + δ < |x|
    · rw [indicator_of_mem (show x ∈ {x : ℝ | z + δ < |x|} from hx)]
      refine (hC x).trans ?_
      rcases le_or_gt |x| M with h | h
      · have h1 : C * (1 + |x|) ≤ C * (1 + M) := by gcongr
        linarith
      · have h1 : C * |x| ≤ C / M * x ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hM1, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hC0
          rw [← sq_abs, pow_two]
          exact mul_le_mul_of_nonneg_left h.le (abs_nonneg x)
        have h2 : 0 ≤ C * M := by positivity
        linarith
    · rw [indicator_of_notMem (show x ∉ {x : ℝ | z + δ < |x|} from hx), add_zero]
      have := hsmall x (not_lt.1 hx)
      linarith
  have hev : ∀ᶠ i in l, C * (1 + M) * (L i : Measure ℝ).real {x | z + δ < |x|} < ε / 4 := by
    have h1 := (htail δ hδ).const_mul (C * (1 + M))
    rw [mul_zero] at h1
    exact h1.eventually_lt_const (by positivity)
  filter_upwards [hev] with i hi
  rw [dist_zero_right]
  have hi1 : Integrable (fun x => ε / 4 +
      {x : ℝ | z + δ < |x|}.indicator (fun _ => C * (1 + M)) x) (L i : Measure ℝ) :=
    (integrable_const _).add ((integrable_const _).indicator hS)
  have hi2 : Integrable (fun x => ε / 4 +
      {x : ℝ | z + δ < |x|}.indicator (fun _ => C * (1 + M)) x + C / M * x ^ 2)
      (L i : Measure ℝ) := hi1.add ((hL i).const_mul (C / M))
  have h1 := norm_integral_le_of_norm_le (f := r) hi2
    (ae_of_all (L i : Measure ℝ) fun x => (Real.norm_eq_abs _).trans_le (hpoint x))
  refine lt_of_le_of_lt h1 ?_
  rw [integral_add hi1 ((hL i).const_mul (C / M)),
    integral_add (integrable_const _) ((integrable_const _).indicator hS),
    integral_indicator hS, setIntegral_const, integral_const, probReal_univ, one_smul,
    smul_eq_mul, integral_const_mul]
  have h2 : C / M * ∫ x, x ^ 2 ∂(L i : Measure ℝ) ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_left ((hL2 i).trans (le_max_left _ _)) (by positivity)).trans hM2
  linarith [mul_comm ((L i : Measure ℝ).real {x | z + δ < |x|}) (C * (1 + M))]

 
theorem tendsto_of_sine_integrals (hz : 0 < z) (hν : ∀ᵐ x ∂(ν : Measure ℝ), |x| ≤ z) {C₂ : ℝ}
    (hL : ∀ i, Integrable (fun x => x ^ 2) (L i : Measure ℝ))
    (hL2 : ∀ i, ∫ x, x ^ 2 ∂(L i : Measure ℝ) ≤ C₂)
    (htail : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun i => (L i : Measure ℝ).real {x | z + δ < |x|}) l (𝓝 0))
    (hmean : Tendsto (fun i => ∫ x, x ∂(L i : Measure ℝ)) l (𝓝 (∫ x, x ∂(ν : Measure ℝ))))
    (hsin : ∀ k : ℕ, Tendsto (fun i => ∫ x, Real.sin (k * π / (2 * z) * (x + z)) ∂(L i : Measure ℝ))
      l (𝓝 (∫ x, Real.sin (k * π / (2 * z) * (x + z)) ∂(ν : Measure ℝ)))) :
    Tendsto L l (𝓝 ν) := by
  have : Fact (0 < 4 * z) := ⟨by linarith⟩
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro φ
  obtain ⟨A, b, g, hg⟩ := exists_affine_add_oddPart hz φ.continuous
  set r : ℝ → ℝ := fun x => φ x - (A + b * x + (oddPart z g x).re) with hr
  have hrc : Continuous r :=
    φ.continuous.sub ((continuous_const.add (continuous_const_mul b)).add
      (Complex.continuous_re.comp (continuous_oddPart g)))
  have hr0 (x : ℝ) (hx : |x| ≤ z) : r x = 0 := by rw [hr, sub_eq_zero]; exact hg x hx
  have hrb (x : ℝ) : |r x| ≤ (‖φ‖ + |A| + |b| + 2 * ‖g‖) * (1 + |x|) := by
    have h1 : |φ x| ≤ ‖φ‖ := φ.norm_coe_le_norm x
    have h2 : |(oddPart z g x).re| ≤ 2 * ‖g‖ :=
      (Complex.abs_re_le_norm _).trans (norm_oddPart_le g x)
    have h3 : |r x| ≤ |φ x| + (|A| + |b| * |x| + |(oddPart z g x).re|) := by
      rw [hr, ← abs_mul]
      exact (abs_sub _ _).trans (by gcongr; exact abs_add_three _ _ _)
    have h4 := abs_nonneg x
    have h5 := abs_nonneg A
    have h6 := abs_nonneg b
    have h7 := norm_nonneg φ
    have h8 := norm_nonneg g
    nlinarith [mul_nonneg h7 h4, mul_nonneg h5 h4, mul_nonneg h8 h4]
  have hdecomp (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Integrable (fun x => x) μ) :
      ∫ x, φ x ∂μ = A + b * ∫ x, x ∂μ + (∫ x, oddPart z g x ∂μ).re + ∫ x, r x ∂μ := by
    have h1 : Integrable (fun x => A + b * x) μ := (integrable_const A).add (hμ.const_mul b)
    have h2 : Integrable (fun x => (oddPart z g x).re) μ :=
      Complex.reCLM.integrable_comp (integrable_oddPart g μ)
    have h3 : Integrable (fun x => A + b * x + (oddPart z g x).re) μ := h1.add h2
    have h4 : Integrable (fun x => φ x) μ := φ.integrable μ
    have h5 : ∫ x, (oddPart z g x).re ∂μ = (∫ x, oddPart z g x ∂μ).re :=
      Complex.reCLM.integral_comp_comm (integrable_oddPart g μ)
    simp only [hr]
    rw [integral_sub h4 h3, integral_add h1 h2, integral_add (integrable_const A) (hμ.const_mul b),
      integral_const, probReal_univ, one_smul, integral_const_mul, h5]
    ring
  have hid (i : ι) : Integrable (fun x => x) (L i : Measure ℝ) :=
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 (hL i)).integrable
      one_le_two
  have hidν : Integrable (fun x => x) (ν : Measure ℝ) :=
    Integrable.of_bound measurable_id.aestronglyMeasurable z hν
  have hrν : ∫ x, r x ∂(ν : Measure ℝ) = 0 :=
    integral_eq_zero_of_ae (hν.mono fun x hx => hr0 x hx)
  rw [hdecomp (ν : Measure ℝ) hidν, hrν]
  simp only [fun i => hdecomp (L i : Measure ℝ) (hid i)]
  exact ((tendsto_const_nhds.add (hmean.const_mul b)).add ((Complex.continuous_re.tendsto _).comp
    (tendsto_integral_oddPart hz hsin g))).add
      (tendsto_integral_zero_of_vanishes hz hL hL2 htail hrc hr0 hrb)

 
theorem eq_of_sine_integrals (hz : 0 < z) {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : ∀ᵐ x ∂μ, |x| ≤ z) (hν : ∀ᵐ x ∂ν, |x| ≤ z)
    (hmean : ∫ x, x ∂μ = ∫ x, x ∂ν)
    (hsin : ∀ k : ℕ, ∫ x, Real.sin (k * π / (2 * z) * (x + z)) ∂μ =
      ∫ x, Real.sin (k * π / (2 * z) * (x + z)) ∂ν) : μ = ν := by
  have hsq : ∀ᵐ x ∂μ, ‖x ^ 2‖ ≤ z ^ 2 := hμ.mono fun x hx => by
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hint : Integrable (fun x : ℝ => x ^ 2) μ :=
    Integrable.of_bound (by fun_prop) (z ^ 2) hsq
  have h1 : Tendsto (fun _ : ℕ => μ.toProbabilityMeasure) atTop (𝓝 ν.toProbabilityMeasure) := by
    refine tendsto_of_sine_integrals hz hν (C₂ := z ^ 2) (fun _ => hint) (fun _ => ?_)
      (fun δ hδ => ?_) ?_ fun k => ?_
    · have h2 := norm_integral_le_of_norm_le_const hsq
      rw [probReal_univ, mul_one, Real.norm_eq_abs] at h2
      exact (le_abs_self _).trans h2
    · have h2 : μ.real {x | z + δ < |x|} = 0 := by
        rw [measureReal_def, ENNReal.toReal_eq_zero_iff]
        left
        refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hμ)
        have h3 : z + δ < |x| := hx
        exact not_le.2 (by linarith)
      change Tendsto (fun _ : ℕ => μ.real {x | z + δ < |x|}) atTop (𝓝 0)
      rw [h2]
      exact tendsto_const_nhds
    · change Tendsto (fun _ : ℕ => ∫ x, x ∂μ) atTop (𝓝 (∫ x, x ∂ν))
      rw [hmean]
      exact tendsto_const_nhds
    · change Tendsto (fun _ : ℕ => ∫ x, Real.sin (k * π / (2 * z) * (x + z)) ∂μ) atTop
        (𝓝 (∫ x, Real.sin (k * π / (2 * z) * (x + z)) ∂ν))
      rw [hsin k]
      exact tendsto_const_nhds
  exact congrArg (fun p : ProbabilityMeasure ℝ => (p : Measure ℝ))
    (tendsto_nhds_unique tendsto_const_nhds h1)

end CovarianceLoss.GaussianInterval

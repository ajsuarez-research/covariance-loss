import CovarianceLoss.GaussianProjections
import CovarianceLoss.SecondTransport
import CovarianceLoss.TraceClass.Compression
import CovarianceLoss.TraceClass.GammaRows


















namespace CovarianceLoss.TraceClass

open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open CovarianceLoss.HilbertCoupling CovarianceLoss.GaussianInterval CovarianceLoss.Dirichlet
open Operator
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u v

section Positive

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

 
theorem tendsto_isPositive {ι : Type*} {l : Filter ι} [l.NeBot] {T : ι → Operator H}
    {A : Operator H} (h : Tendsto T l (𝓝 A)) (hT : ∀ i, (T i : H →L[ℝ] H).IsPositive) :
    (A : H →L[ℝ] H).IsPositive := by
  have h1 (x y : H) : Tendsto (fun i => ⟪(T i : H →L[ℝ] H) x, y⟫) l
      (𝓝 ⟪(A : H →L[ℝ] H) x, y⟫) := by
    simpa only [Function.comp_def, coeff_apply] using ((coeff x y).continuous.tendsto A).comp h
  refine ⟨fun x y => ?_, fun x => ge_of_tendsto (h1 x x)
    (Eventually.of_forall fun i => (hT i).inner_nonneg_left x)⟩
  have h2 : Tendsto (fun i => ⟪x, (T i : H →L[ℝ] H) y⟫) l (𝓝 ⟪x, (A : H →L[ℝ] H) y⟫) := by
    simpa only [real_inner_comm] using h1 y x
  exact tendsto_nhds_unique (h1 x y) (h2.congr fun i => ((hT i).1 x y).symm)

end Positive

section Gaussian

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]



def IsCenteredGaussian (G : Measure H) (C : Operator H) : Prop :=
  ∀ u : H, G.map (fun x => ⟪u, x⟫) = gaussianReal 0 ⟪(C : H →L[ℝ] H) u, u⟫.toNNReal

 
theorem IsCenteredGaussian.unique {G G' : ProbabilityMeasure H} {C : Operator H}
    (h : IsCenteredGaussian (G : Measure H) C) (h' : IsCenteredGaussian (G' : Measure H) C) :
    G = G' := by
  refine eq_of_inner_laws fun u => ProbabilityMeasure.toMeasure_injective ?_
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, h u, h' u]

 
theorem IsCenteredGaussian.covariance_eq {G : ProbabilityMeasure H} {C : Operator H}
    (hC : (C : H →L[ℝ] H).IsPositive) (h : IsCenteredGaussian (G : Measure H) C) :
    IsGaussian (G : Measure H) ∧ ∫ x, x ∂(G : Measure H) = 0 ∧
      covariance (G : Measure H) id = C := by
  obtain ⟨h1, h2, h3⟩ := centered_of_inner_gaussian h
  refine ⟨h1, h2, toCLM_injective (ContinuousLinearMap.ext fun u => ext_inner_right ℝ fun v => ?_)⟩
  have h4 (w : H) : ⟪featureCovariance (G : Measure H) id w, w⟫ = ⟪(C : H →L[ℝ] H) w, w⟫ := by
    rw [h3, Real.coe_toNNReal _ (hC.inner_nonneg_left w)]
  rw [coe_covariance IsGaussian.memLp_two_id,
    real_polarize _ (featureCovariance_positive (G : Measure H) id) u v, real_polarize _ hC u v,
    h4, h4, h4]

 
theorem IsCenteredGaussian.integral_norm_sq {G : ProbabilityMeasure H} {C : Operator H}
    (hC : (C : H →L[ℝ] H).IsPositive) (h : IsCenteredGaussian (G : Measure H) C) :
    MemLp id 2 (G : Measure H) ∧ ∫ x, ‖x‖ ^ 2 ∂(G : Measure H) = trace C := by
  obtain ⟨h1, h2, h3⟩ := h.covariance_eq hC
  have h4 : MemLp id 2 (G : Measure H) := IsGaussian.memLp_two_id
  refine ⟨h4, ?_⟩
  have h5 := trace_covariance h4
  rw [h3, featureVariance] at h5
  simp only [id_eq, h2, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] at h5
  exact h5.symm

end Gaussian

section Law

variable {E : Type*} [MeasurableSpace E] {H : Type u} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {s : ℝ} (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q]
  {Φ : E → H}

 
noncomputable def dirichletLaw (s : ℝ) (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q]
    (Φ : E → H) : Measure H :=
  (stickLaw s hs q).map fun p : ProbabilityMeasure E =>
    √s • (∫ y, Φ y ∂(p : Measure E) - ∫ y, Φ y ∂q)

omit [CompleteSpace H] [SecondCountableTopology H] in
theorem measurable_scaledMean (s : ℝ) (hΦ : StronglyMeasurable Φ) (q : Measure E) :
    Measurable fun p : ProbabilityMeasure E =>
      √s • (∫ y, Φ y ∂(p : Measure E) - ∫ y, Φ y ∂q) :=
  (((hΦ.integral_kernel (κ := evaluation E)).sub stronglyMeasurable_const).const_smul _).measurable

include hs

omit [CompleteSpace H] [SecondCountableTopology H] in
theorem isProbabilityMeasure_dirichletLaw (hΦ : StronglyMeasurable Φ) :
    IsProbabilityMeasure (dirichletLaw s hs q Φ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_scaledMean s hΦ q).aemeasurable).2 inferInstance

 
theorem evaluation_comp_stickLaw : evaluation E ∘ₘ stickLaw s hs q = q :=
  mixture_of_rectangles hs (rectangles_of_beta hs (stickLaw_beta hs q))

variable (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 q)

include hΦ hi

theorem memLp_dirichletLaw : MemLp id 2 (dirichletLaw s hs q Φ) := by
  have h1 : MemLp Φ 2 (evaluation E ∘ₘ stickLaw s hs q) := by rwa [evaluation_comp_stickLaw]
  have h2 : MemLp (fun p : ProbabilityMeasure E =>
      √s • (∫ y, Φ y ∂(p : Measure E) - ∫ y, Φ y ∂q)) 2 (stickLaw s hs q) :=
    ((memLp_feature_mean h1).sub (memLp_const _)).const_smul (√s)
  exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable
    (measurable_scaledMean s hΦ q).aemeasurable).2 h2

variable {F : Type v} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [SecondCountableTopology F]

omit [SecondCountableTopology H] in


theorem integral_norm_sq_map_dirichletLaw (A : H →L[ℝ] F) :
    ∫ z, ‖A z‖ ^ 2 ∂(dirichletLaw s hs q Φ) =
      s / (s + 1) * trace (compress A (covariance q Φ)) := by
  have hAm : StronglyMeasurable fun y => A (Φ y) := A.continuous.comp_stronglyMeasurable hΦ
  have hAi : MemLp (fun y => A (Φ y)) 2 q := A.comp_memLp' hi
  have h1 : MemLp Φ 2 (evaluation E ∘ₘ stickLaw s hs q) := by rwa [evaluation_comp_stickLaw]
  have h2 := variance_of_beta hs (stickLaw_beta hs q) hAm hAi
  have h3 : ∀ᵐ p : ProbabilityMeasure E ∂(stickLaw s hs q),
      ‖A (√s • (∫ y, Φ y ∂(p : Measure E) - ∫ y, Φ y ∂q))‖ ^ 2 =
      s * ‖∫ y, A (Φ y) ∂(evaluation E p) - ∫ y, A (Φ y) ∂q‖ ^ 2 := by
    filter_upwards [ae_memLp hΦ h1] with p hp
    rw [A.integral_comp_comm (hp.integrable one_le_two),
      A.integral_comp_comm (hi.integrable one_le_two), ← map_sub, map_smul, norm_smul, mul_pow,
      Real.norm_of_nonneg (Real.sqrt_nonneg s), Real.sq_sqrt hs.le]
    rfl
  rw [dirichletLaw, integral_map (measurable_scaledMean s hΦ q).aemeasurable
    (by fun_prop), integral_congr_ae h3, integral_const_mul, h2, ← trace_covariance hAi,
    covariance_comp A hi]
  ring



theorem integral_norm_sq_projection {P : H →L[ℝ] H} (hP : IsStarProjection P) :
    ∃ T : Operator H, (T : H →L[ℝ] H) = P ∘L (covariance q Φ : H →L[ℝ] H) ∘L P ∧
      ∫ z, ‖P z‖ ^ 2 ∂(dirichletLaw s hs q Φ) = s / (s + 1) * trace T :=
  ⟨compress P (covariance q Φ), coe_compress_of_isStarProjection hP _,
    integral_norm_sq_map_dirichletLaw hs q hΦ hi P⟩

 
theorem integral_norm_sq_dirichletLaw :
    ∫ z, ‖z‖ ^ 2 ∂(dirichletLaw s hs q Φ) = s / (s + 1) * trace (covariance q Φ) := by
  have h1 := integral_norm_sq_map_dirichletLaw hs q hΦ hi (ContinuousLinearMap.id ℝ H)
  have h2 : compress (ContinuousLinearMap.id ℝ H) (covariance q Φ) = covariance q Φ :=
    toCLM_injective (by
      rw [coe_compress]
      ext x
      simp)
  rwa [h2] at h1

omit hs hΦ [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
 
theorem integral_sq_inner_sub (u : H) :
    ∫ y, ⟪u, Φ y - ∫ z, Φ z ∂q⟫ ^ 2 ∂q = ⟪(covariance q Φ : H →L[ℝ] H) u, u⟫ := by
  have h1 : MemLp (fun y => Φ y - ∫ z, Φ z ∂q) 2 q := hi.sub (memLp_const _)
  rw [covariance_eq_integral hi, inner_integral (integrable_tensor h1 h1)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  beta_reduce
  rw [tensor_apply, real_inner_smul_left, real_inner_comm u, pow_two]

omit hs hΦ [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
 
theorem integral_inner_sub (u : H) : ∫ y, ⟪u, Φ y - ∫ z, Φ z ∂q⟫ ∂q = 0 := by
  have h1 := hi.integrable one_le_two
  have h2 : Integrable (fun y => Φ y - ∫ z, Φ z ∂q) q := h1.sub (integrable_const _)
  rw [integral_inner h2, integral_sub h1 (integrable_const _), integral_const, probReal_univ,
    one_smul, sub_self, inner_zero_right]

 
theorem map_inner_dirichletLaw (u : H) :
    (dirichletLaw s hs q Φ).map (fun z => ⟪u, z⟫) =
      (stickLaw s hs q).map fun p : ProbabilityMeasure E =>
        √s * ∫ y, ⟪u, Φ y - ∫ z, Φ z ∂q⟫ ∂(p : Measure E) := by
  have h0 : MemLp Φ 2 (evaluation E ∘ₘ stickLaw s hs q) := by rwa [evaluation_comp_stickLaw]
  rw [dirichletLaw, Measure.map_map (by fun_prop) (measurable_scaledMean s hΦ q)]
  refine Measure.map_congr ?_
  filter_upwards [ae_memLp hΦ h0] with p hp
  have h1 : Integrable Φ (p : Measure E) := hp.integrable one_le_two
  have h2 : Integrable (fun y => Φ y - ∫ z, Φ z ∂q) (p : Measure E) := h1.sub (integrable_const _)
  rw [Function.comp_apply, real_inner_smul_right, integral_inner h2, integral_sub h1
    (integrable_const _), integral_const, probReal_univ, one_smul]

end Law

section Limit

variable {E : Type*} [MeasurableSpace E] {H : Type u} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hs1 : Tendsto s atTop atTop)
  {q : ℕ → Measure E} [∀ n, IsProbabilityMeasure (q n)] {C : Operator H}

include hs1

 
theorem tendsto_div_add_one : Tendsto (fun n => s n / (s n + 1)) atTop (𝓝 1) := by
  have h1 := ((tendsto_inv_atTop_zero.comp hs1).const_add 1).inv₀ (by norm_num)
  rw [add_zero, inv_one] at h1
  refine h1.congr' ?_
  filter_upwards [hs1.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp_apply]
  field_simp






theorem exists_tendsto_wassersteinTwo_of_charFun {Φ : ℕ → E → H}
    (hΦ : ∀ n, StronglyMeasurable (Φ n)) (hi : ∀ n, MemLp (Φ n) 2 (q n))
    (hC : Tendsto (fun n => covariance (q n) (Φ n)) atTop (𝓝 C))
    (hu : ∀ (u : H) (t : ℝ), Tendsto (fun n => charFun ((stickLaw (s n) (hs n) (q n)).map
      fun p : ProbabilityMeasure E =>
        √(s n) * ∫ y, ⟪u, Φ n y - ∫ z, Φ n z ∂q n⟫ ∂(p : Measure E)) t) atTop
          (𝓝 (Complex.exp ((-(t ^ 2 / 2 * ⟪(C : H →L[ℝ] H) u, u⟫) : ℝ) : ℂ)))) :
    ∃ G : ProbabilityMeasure H, IsCenteredGaussian (G : Measure H) C ∧
      Tendsto (fun n => wassersteinTwo (dirichletLaw (s n) (hs n) (q n) (Φ n)) (G : Measure H))
        atTop (𝓝 0) := by
  have hpos : (C : H →L[ℝ] H).IsPositive :=
    tendsto_isPositive hC fun n => covariance_isPositive (hi n)
  have hfac := tendsto_div_add_one hs1
  let V : ℕ → ProbabilityMeasure H := fun n =>
    ⟨dirichletLaw (s n) (hs n) (q n) (Φ n), isProbabilityMeasure_dirichletLaw (hs n) (q n) (hΦ n)⟩
  have hV (n : ℕ) : MemLp id 2 (V n : Measure H) := memLp_dirichletLaw (hs n) (q n) (hΦ n) (hi n)
  have hmom (A : H →L[ℝ] H) : Tendsto (fun n => ∫ z, ‖A z‖ ^ 2 ∂(V n : Measure H)) atTop
      (𝓝 (trace (compress A C))) := by
    have h1 := hfac.mul (((trace ∘L compress A).continuous.tendsto C).comp hC)
    rw [one_mul] at h1
    exact h1.congr fun n =>
      (integral_norm_sq_map_dirichletLaw (hs n) (q n) (hΦ n) (hi n) A).symm
  have hsec : Tendsto (fun n => ∫ z, ‖z‖ ^ 2 ∂(V n : Measure H)) atTop (𝓝 (trace C)) := by
    have h1 := hfac.mul ((trace.continuous.tendsto C).comp hC)
    rw [one_mul] at h1
    exact h1.congr fun n => (integral_norm_sq_dirichletLaw (hs n) (q n) (hΦ n) (hi n)).symm
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  have ht : IsTightMeasureSet (Set.range fun n => (V n : Measure H)) := by
    refine tight_of_projection_tails b.orthonormal hV
      ⟨trace C + 1, hsec.eventually (ge_mem_nhds (by linarith))⟩ fun c hc => ?_
    obtain ⟨t, ht⟩ := ((tendsto_trace_compress_compl b C).eventually (gt_mem_nhds hc)).exists
    refine ⟨t, ?_⟩
    filter_upwards [(hmom (complProj b t)).eventually (gt_mem_nhds ht)] with n hn
    simpa only [complProj_apply] using hn.le
  have hproj (u : H) : Tendsto (fun n => (V n).map (fun x => ⟪u, x⟫)) atTop
      (𝓝 (gaussianReal 0 ⟪(C : H →L[ℝ] H) u, u⟫.toNNReal).toProbabilityMeasure) := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
    have h2 := hu u t
    rw [Measure.coe_toProbabilityMeasure, charFun_gaussianReal]
    have h4 : Complex.exp ((-(t ^ 2 / 2 * ⟪(C : H →L[ℝ] H) u, u⟫) : ℝ) : ℂ) =
        Complex.exp (t * (0 : ℝ) * Complex.I -
          (⟪(C : H →L[ℝ] H) u, u⟫.toNNReal : ℝ) * t ^ 2 / 2) := by
      rw [Real.coe_toNNReal _ (hpos.inner_nonneg_left u)]
      congr 1
      push_cast
      ring
    rw [h4] at h2
    refine h2.congr fun n => ?_
    rw [← map_inner_dirichletLaw (hs n) (q n) (hΦ n) (hi n) u, ProbabilityMeasure.toMeasure_map]
    rfl
  obtain ⟨G, hG, hlim⟩ := limit_of_tight_inner_laws ht hproj
  have hG' : IsCenteredGaussian (G : Measure H) C := fun u => by
    rw [← ProbabilityMeasure.toMeasure_map, hG u, Measure.coe_toProbabilityMeasure]
  obtain ⟨hG2, hG3⟩ := hG'.integral_norm_sq hpos
  refine ⟨G, hG', ?_⟩
  exact (tendsto_wassersteinTwo_iff_weak_second hG2 hV).2 ⟨hlim, by rwa [hG3]⟩




theorem exists_tendsto_wassersteinTwo_dirichletLaw {Φ : ℕ → E → H}
    (hΦ : ∀ n, StronglyMeasurable (Φ n)) {B : ℕ → ℝ} (hB : ∀ n y, ‖Φ n y‖ ≤ B n)
    (hBs : Tendsto (fun n => B n / √(s n)) atTop (𝓝 0))
    (hC : Tendsto (fun n => covariance (q n) (Φ n)) atTop (𝓝 C)) :
    ∃ G : ProbabilityMeasure H, IsCenteredGaussian (G : Measure H) C ∧
      Tendsto (fun n => wassersteinTwo (dirichletLaw (s n) (hs n) (q n) (Φ n)) (G : Measure H))
        atTop (𝓝 0) := by
  have hi (n : ℕ) : MemLp (Φ n) 2 (q n) :=
    MemLp.of_bound (hΦ n).aestronglyMeasurable (B n) (ae_of_all _ (hB n))
  refine exists_tendsto_wassersteinTwo_of_charFun hs hs1 hΦ hi hC fun u t => ?_
  have hv : Tendsto (fun n => ∫ y, ⟪u, Φ n y - ∫ z, Φ n z ∂q n⟫ ^ 2 ∂q n) atTop
      (𝓝 ⟪(C : H →L[ℝ] H) u, u⟫) := by
    have h1 := ((coeff u u).continuous.tendsto C).comp hC
    simp only [Function.comp_def, coeff_apply] at h1
    exact h1.congr fun n => (integral_sq_inner_sub (q n) (hi n) u).symm
  have hm (n : ℕ) : ‖∫ z, Φ n z ∂q n‖ ≤ B n := by
    have h1 := norm_integral_le_of_norm_le_const (μ := q n) (ae_of_all _ (hB n))
    rwa [probReal_univ, mul_one] at h1
  refine tendsto_charFun_stickLaw hs hs1 (q := q)
    (g := fun n y => ⟪u, Φ n y - ∫ z, Φ n z ∂q n⟫) (G := fun n => ‖u‖ * (2 * B n))
    (fun n => (stronglyMeasurable_const.inner
      ((hΦ n).sub stronglyMeasurable_const)).measurable)
    (fun n y => (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (by linarith [hB n y, hm n])) (norm_nonneg u))) ?_
    (fun n => integral_inner_sub (q n) (hi n) u) hv t
  have h3 := hBs.const_mul (2 * ‖u‖)
  rw [mul_zero] at h3
  exact h3.congr fun n => by ring





theorem tendsto_wassersteinTwo_dirichletLaw {Φ : E → H} (hΦ : StronglyMeasurable Φ) {B : ℝ}
    (hB : ∀ y, ‖Φ y‖ ≤ B) (hC : Tendsto (fun n => ‖covariance (q n) Φ - C‖) atTop (𝓝 0))
    {G : ProbabilityMeasure H} (hG : IsCenteredGaussian (G : Measure H) C) :
    Tendsto (fun n => wassersteinTwo (dirichletLaw (s n) (hs n) (q n) Φ) (G : Measure H))
      atTop (𝓝 0) := by
  have hr : Tendsto (fun n => B / √(s n)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hs1)).const_mul B
  obtain ⟨G', hG', hlim⟩ := exists_tendsto_wassersteinTwo_dirichletLaw hs hs1 (q := q)
    (Φ := fun _ => Φ) (fun _ => hΦ) (B := fun _ => B) (fun _ => hB) hr
    (tendsto_iff_norm_sub_tendsto_zero.2 hC)
  rwa [hG'.unique hG] at hlim

end Limit

end CovarianceLoss.TraceClass

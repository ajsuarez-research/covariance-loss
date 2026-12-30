import CovarianceLoss.FabianLimit.FabianTheorem
import CovarianceLoss.FabianLimit.ScalarLimit
import CovarianceLoss.Intervention.RedrawExample
import CovarianceLoss.LocalizedSampling.EarlierTheorems
import CovarianceLoss.SpectralCollapse.GainCoupling



















namespace CovarianceLoss.FabianLimit

open Filter MeasureTheory ProbabilityTheory Topology Matrix Finset
open CovarianceLoss.CovarianceOrder CovarianceLoss.ExternalLimit CovarianceLoss.GaussianInterval
  CovarianceLoss.Intervention CovarianceLoss.LocalizedSampling CovarianceLoss.SpectralCollapse
open scoped RealInnerProductSpace unitInterval

 

section Scheme

variable {Ω m : Type*} [Fintype m] [DecidableEq m] {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {a : ℝ}
  {S : Scheme μ ℱ (EuclideanSpace ℝ m) a} {A Γ V : Matrix m m ℝ}



theorem tendstoInDistribution_state_of_fabian
    (C : S.NoiseCovariance (toEuclideanCLM (n := m) (𝕜 := ℝ) Γ)) (ha : 0 ≤ a) (hA : A.IsSymm)
    (hs : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => S.drift k ω) atTop
      (𝓝 (toEuclideanCLM (n := m) (𝕜 := ℝ) A))) (hΓ : Γᵀ = Γ)
    (hV : lyapunovShift A * V + V * (lyapunovShift A)ᵀ = Γ) :
    TendstoInDistribution (fun (n : ℕ) ω => √n • S.state n ω) atTop id (fun _ => μ)
      (multivariateGaussian 0 V) := by
  obtain ⟨P, d, h⟩ := S.exists_fabianHypotheses C ha hA hs hlim
  have h1 := tendstoInDistribution_of_fabianHypotheses h
    (fun n _ => ((S.stronglyMeasurable_state (n - 1)).mono (ℱ.le _)).aestronglyMeasurable)
    (fun n hn => MemLp.of_bound
      ((S.stronglyMeasurable_shiftedNoise hn).mono (ℱ.le _)).aestronglyMeasurable S.noiseBound
        (.of_forall fun ω => S.norm_shiftedNoise_le ha n ω)) hΓ
  have h2 : fabianCovariance 1 Γ P d = V := by
    have h3 := fabianCovariance_lyapunov Γ h.orthogonal h.diagonal fun i => (h.gap i).1 rfl
    obtain ⟨W, -, hW⟩ := stable_unique (lyapunovShift A) Γ (lyapunovShift_spectrum_re hs)
    have h4 : A - (1 / 2 : ℝ) • (1 : Matrix m m ℝ) = lyapunovShift A := by
      rw [lyapunovShift, one_div]
    rw [h4] at h3
    rw [hW _ h3, hW _ hV]
  rw [betaPlus_one, map_zero, Matrix.one_mul, transpose_one, Matrix.mul_one, h2] at h1
  exact tendstoInDistribution_sqrt_smul h1

end Scheme

section Sampling

universe u

variable {E : Type u} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {m : Type*} [Fintype m] [DecidableEq m] {a : ℝ} {U : Matrix E m ℝ}





theorem fabian_sampling_limit (S : PersistentSmoother E) (ha : 0 < a) (q₀ p : openSimplex E)
    (hcont : ContinuousAt S.kernel p) (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E)
    (hsymm : (tangentGain (S.kernel p) U).IsSymm)
    (hA : ∀ z ∈ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p))
    {V : Matrix m m ℝ} (hV : lyapunovShift (tangentGain (S.kernel p) U) * V +
      V * (lyapunovShift (tangentGain (S.kernel p) U))ᵀ =
        tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) => √n • tangentCoord U
        ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - (p : EuclideanSpace ℝ E)))
      atTop id (fun _ => Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))
      (multivariateGaussian 0 V) := by
  have h1 := (posDef_tangentContinuationCovariance S p hU hP hA).isHermitian
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h1
  exact tendstoInDistribution_state_of_fabian (tangentNoiseCovariance S ha q₀ p hU hP hcont hq)
    ha.le hsymm hA (ae_tendsto_tangentScheme_drift S ha q₀ p hU hP hcont hq) h1 hV

end Sampling

 

section Gain

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {f : E → ℝ}
  {g : ℝ}

 
theorem tendsto_shiftFactor_succ (a : ℝ) :
    Tendsto (fun k : ℕ => shiftFactor a (k + 1)) atTop (𝓝 1) :=
  (tendsto_shiftFactor a).comp (tendsto_add_atTop_nat 1)

theorem inv_mul_shiftFactor (a : ℝ) (k : ℕ) :
    ((k : ℝ) + 1)⁻¹ * shiftFactor a (k + 1) = (a + k + 1)⁻¹ := by
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [shiftFactor, Nat.cast_add_one, ← mul_div_assoc, inv_mul_cancel₀ h1, one_div, add_assoc]

theorem measurable_recursion (w : ℕ → ℝ) (x₀ : ℝ) (hf : Measurable f) (n : ℕ) :
    Measurable fun ω : ℕ → E => recursion w x₀ (fun i => f (ω i)) n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (ih.const_mul _).add ((hf.comp (measurable_pi_apply n)).const_mul _)





theorem gain_tendstoInDistribution (a : ℝ) (hg : 1 / 2 < g) (hf : Measurable f)
    (hf2 : MemLp f 2 P) (x₀ : ℝ) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) => √n *
        (recursion (fun i => g / (a + i + 1)) x₀ (fun i => f (ω i)) n - ∫ y, f y ∂P)) atTop id
      (fun _ => Measure.infinitePi fun _ : ℕ => P)
        (gaussianReal 0 (g ^ 2 * Var[f; P] / (2 * g - 1)).toNNReal) := by
  have hs : Tendsto (fun k : ℕ => g * shiftFactor a (k + 1)) atTop (𝓝 g) := by
    simpa using (tendsto_shiftFactor_succ a).const_mul g
  have h := tendstoInDistribution_iid (P := P) (e := fun _ => 0) (t := 0)
    (x := fun n ω => recursion (fun i => g / (a + i + 1)) x₀ (fun i => f (ω i)) n - ∫ y, f y ∂P)
    hf hf2 hg hs hs (by simp)
    (fun k => ((measurable_recursion _ x₀ hf k).sub_const _).aestronglyMeasurable)
    fun k => .of_forall fun ω => by
      have h1 : g / (a + k + 1) = ((k : ℝ) + 1)⁻¹ * (g * shiftFactor a (k + 1)) := by
        rw [mul_left_comm, inv_mul_shiftFactor a, div_eq_mul_inv]
      rw [recursion_succ, h1]
      ring
  rwa [zero_div] at h



theorem unshifted_tendstoInDistribution (hg : 1 / 2 < g) (hf : Measurable f) (hf2 : MemLp f 2 P)
    (z₀ : ℝ) :
    TendstoInDistribution (fun (n : ℕ) ω => √n * (unshifted g z₀ f n ω - ∫ y, f y ∂P)) atTop id
      (fun _ => Measure.infinitePi fun _ : ℕ => P)
        (gaussianReal 0 (g ^ 2 * Var[f; P] / (2 * g - 1)).toNNReal) := by
  have h := gain_tendstoInDistribution 0 hg hf hf2 z₀
  simp only [zero_add] at h
  exact h

end Gain

 

section Redraw

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] {Q₀ P : Measure E}
  [IsProbabilityMeasure Q₀] [IsProbabilityMeasure P] [NullSingletonClass Q₀]
  [NullSingletonClass P] {f : E → ℝ} {B a : ℝ} {u : ℕ → ℝ}




theorem redraw_tendstoInDistribution_of_fabian (ha : 0 ≤ a) (h0 : ∀ i, 0 ≤ u i)
    (h1 : ∀ i, u i ≤ 1) (hu : Tendsto u atTop (𝓝 0)) (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    {τ : ℝ} (hτ : Tendsto (fun n : ℕ => √n * u n * (∫ y, f y ∂Q₀ - ∫ y, f y ∂P)) atTop (𝓝 τ)) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) => √n * (∫ y, f y ∂((redrawRule Q₀ ha h0
        h1).opinion n (samplePrefix n ω)) - ∫ y, f y ∂P)) atTop id
      (fun _ => Measure.infinitePi fun _ : ℕ => P)
        (gaussianReal (τ / (1 - 1 / 2)) Var[f; P].toNNReal) := by
  set β := ∫ y, f y ∂Q₀ - ∫ y, f y ∂P with hβ
  set s : ℕ → ℝ := fun k => shiftFactor a (k + 1)
  have hs : Tendsto s atTop (𝓝 1) := tendsto_shiftFactor_succ a
  have hp : Tendsto (fun k => s k * (1 - u k)) atTop (𝓝 1) := by
    simpa using hs.mul (hu.const_sub 1)
  have he : Tendsto (fun k : ℕ => √((k : ℝ) + 1) * (s k * (u k * β))) atTop (𝓝 τ) := by
    have h2 : Tendsto (fun k : ℕ => (√((k + 1 : ℕ) : ℝ) - √k) * u k * β) atTop (𝓝 0) := by
      have h3 : Tendsto (fun k : ℕ => (√((k + 1 : ℕ) : ℝ) - √k) * u k) atTop (𝓝 0) :=
        squeeze_zero (fun k => mul_nonneg (sqrt_schedule_mem k).1 (h0 k))
          (fun k => mul_le_of_le_one_left (h0 k) (sqrt_schedule_mem k).2) hu
      simpa using h3.mul_const β
    have h4 := hs.mul (hτ.add h2)
    rw [one_mul, add_zero] at h4
    refine h4.congr fun k => ?_
    push_cast
    ring
  have h := tendstoInDistribution_iid (P := P) (g := 1) (c := 1) (t := τ)
    (x := fun n ω => ∫ y, f y ∂((redrawRule Q₀ ha h0 h1).opinion n (samplePrefix n ω)) -
      ∫ y, f y ∂P) hf (memLp_two_of_abs_le hf hB) (by norm_num) hs hp he
    (fun k => ((((redrawRule Q₀ ha h0 h1).measurable_integral_opinion hf k).comp
      (measurable_samplePrefix k)).sub_const _).aestronglyMeasurable)
    fun k => by
      filter_upwards [ae_injective_samplePrefix P] with ω hω
      have h5 := hω (k + 1)
      rw [samplePrefix_succ, Fin.snoc_injective_iff] at h5
      rw [samplePrefix_succ, redraw_centred_step Q₀ ha h0 h1 hf hB _ h5.2, ← hβ,
        ← inv_mul_shiftFactor a k]
      ring
  have h6 : (1 : ℝ) ^ 2 * Var[f; P] / (2 * 1 - 1) = Var[f; P] := by norm_num
  rwa [h6] at h




theorem redraw_example_of_fabian (ha : 0 ≤ a) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → I) => √n * (∫ y, (y : ℝ) ∂((redrawRule
        (volume : Measure I) ha (fun i => (sqrt_schedule_mem i).1)
          fun i => (sqrt_schedule_mem i).2).opinion n (samplePrefix n ω)) - 2 / 3)) atTop id
      (fun _ => Measure.infinitePi fun _ : ℕ => betaTwoOne) (gaussianReal (-(1 / 6)) (1 / 18)) := by
  have hu : Tendsto (fun n : ℕ => √((n + 1 : ℕ) : ℝ) - √n) atTop (𝓝 0) := by
    have h1 := (tendsto_forcing.mul (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))).mul_const (-6 : ℝ)
    rw [mul_zero, zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h2 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
    simp only [Function.comp_apply]
    rw [integral_sub_betaTwoOne]
    field_simp
  have h := redraw_tendstoInDistribution_of_fabian (Q₀ := (volume : Measure I)) (P := betaTwoOne)
    ha (fun i => (sqrt_schedule_mem i).1) (fun i => (sqrt_schedule_mem i).2) hu
    measurable_subtypeVal abs_coe_unitInterval_le tendsto_forcing
  have h3 : (1 / 18 : ℝ).toNNReal = 1 / 18 := by
    rw [Real.toNNReal_div zero_le_one, Real.toNNReal_one, Real.toNNReal_ofNat]
  rw [integral_betaTwoOne, variance_betaTwoOne, h3] at h
  convert h using 2
  norm_num

end Redraw

end CovarianceLoss.FabianLimit

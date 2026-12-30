import CovarianceLoss.GaussianInterval.TriggerCoverage
import CovarianceLoss.GaussianInterval.WindowDraws
import CovarianceLoss.Interior.HybridLaw
import CovarianceLoss.ScalarStickLimit












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.Interior
open scoped ENNReal NNReal Topology

universe u

section Errors

variable {E : Type u} [MeasurableSpace E]

 
noncomputable def samplingError (P : Measure E) (f : E → ℝ) {n : ℕ} (x : Fin n → E) : ℝ :=
  √n * (empMean f n x - ∫ y, f y ∂P)

theorem measurable_samplingError (P : Measure E) {f : E → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (samplingError P f (n := n)) :=
  ((measurable_empMean hf n).sub_const _).const_mul _

 
theorem abs_variance_sub_le {P m : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure m]
    {f : E → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B) :
    |Var[f; m] - Var[f; P]| ≤ |∫ y, f y ^ 2 ∂m - ∫ y, f y ^ 2 ∂P| +
      2 * B * |∫ y, f y ∂m - ∫ y, f y ∂P| := by
  have hvar (p : Measure E) [IsProbabilityMeasure p] :
      Var[f; p] = ∫ y, f y ^ 2 ∂p - (∫ y, f y ∂p) ^ 2 := by
    rw [variance_eq_sub (memLp_two_of_abs_le hf hB)]
    rfl
  have h1 : |∫ y, f y ∂m| ≤ B := abs_integral_le_of_abs_le hB
  have h2 : |∫ y, f y ∂P| ≤ B := abs_integral_le_of_abs_le hB
  have h3 : |(∫ y, f y ∂m) ^ 2 - (∫ y, f y ∂P) ^ 2| ≤ 2 * B * |∫ y, f y ∂m - ∫ y, f y ∂P| := by
    rw [sq_sub_sq, abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
  rw [hvar m, hvar P, show ∫ y, f y ^ 2 ∂m - (∫ y, f y ∂m) ^ 2 - (∫ y, f y ^ 2 ∂P -
    (∫ y, f y ∂P) ^ 2) = (∫ y, f y ^ 2 ∂m - ∫ y, f y ^ 2 ∂P) -
      ((∫ y, f y ∂m) ^ 2 - (∫ y, f y ∂P) ^ 2) by ring]
  exact (abs_sub _ _).trans (add_le_add le_rfl h3)

end Errors

section StickMoments

variable {E : Type u} [MeasurableSpace E]

theorem measurable_integral_random {f : E → ℝ} (hf : Measurable f) :
    Measurable fun m : ProbabilityMeasure E => ∫ y, f y ∂(m : Measure E) :=
  (hf.stronglyMeasurable.integral_kernel (κ := evaluation E)).measurable

 
theorem integral_abs_stick_sub_le [Nonempty E] {s : ℝ} (hs : 0 < s) (q : Measure E)
    [IsProbabilityMeasure q] {f : E → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B) :
    ∫ m : ProbabilityMeasure E, |∫ y, f y ∂(m : Measure E) - ∫ y, f y ∂q| ∂(stickLaw s hs q) ≤
      2 * B / √(s + 1) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (Classical.arbitrary E))
  have hq : |∫ y, f y ∂q| ≤ B := abs_integral_le_of_abs_le hB
  set g : E → ℝ := fun y => f y - ∫ z, f z ∂q with hg
  have hgm : Measurable g := hf.sub_const _
  have hgb (y : E) : |g y| ≤ 2 * B := (abs_sub _ _).trans (by linarith [hB y])
  have hg0 : ∫ y, g y ∂q = 0 := by
    rw [hg, integral_sub (integrable_of_abs_le hf hB) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  have h1 (m : ProbabilityMeasure E) :
      ∫ y, g y ∂(m : Measure E) = ∫ y, f y ∂(m : Measure E) - ∫ y, f y ∂q := by
    rw [hg, integral_sub (integrable_of_abs_le hf hB) (integrable_const _), integral_const,
      probReal_univ, one_smul]
  have h2 := stick_centered_second hs hgm.stronglyMeasurable (memLp_two_of_abs_le (q := q) hgm hgb)
    hg0
  have h3 : ∫ m : ProbabilityMeasure E, (∫ y, g y ∂(m : Measure E)) ^ 2 ∂(stickLaw s hs q) ≤
      (2 * B) ^ 2 / (s + 1) := by
    simp only [Real.norm_eq_abs, sq_abs] at h2
    rw [h2]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine (integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _)
      (integrable_const ((2 * B) ^ 2)) (ae_of_all _ fun y => ?_)).trans ?_
    · rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hgb y) 2
    · rw [integral_const, probReal_univ, one_smul]
  have h4 := integral_abs_le_sqrt (memLp_two_of_abs_le (q := stickLaw s hs q)
    (measurable_integral_random hgm) fun m => abs_integral_le_of_abs_le hgb) h3
  simp only [h1] at h4
  rwa [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)] at h4

end StickMoments

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}

 
noncomputable def latentError (R : HarmonicRule E a) (f : E → ℝ) {n : ℕ} (x : Fin n → E)
    (m : ProbabilityMeasure E) : ℝ :=
  √n * (∫ y, f y ∂(m : Measure E) - ∫ y, f y ∂(R.opinion n x))

omit [StandardBorelSpace E] [Nonempty E] in
theorem measurable_latentError (R : HarmonicRule E a) {f : E → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable fun p : (Fin n → E) × ProbabilityMeasure E => R.latentError f p.1 p.2 :=
  (((measurable_integral_random hf).comp measurable_snd).sub
    ((hf.stronglyMeasurable.integral_kernel (κ := R.opinion n)).measurable.comp
      measurable_fst)).const_mul _

omit [StandardBorelSpace E] [Nonempty E] in
theorem measurable_latentError_right (R : HarmonicRule E a) {f : E → ℝ} (hf : Measurable f) {n : ℕ}
    (x : Fin n → E) : Measurable (R.latentError f x) :=
  ((measurable_integral_random hf).sub_const _).const_mul _

variable (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a)

section LatentLaw



noncomputable def latentLaw (P : Measure E) (n : ℕ) :
    Measure ((Fin n → E) × ProbabilityMeasure E × (ℕ → E)) :=
  (Measure.pi fun _ : Fin n => P) ⊗ₘ
    (stickKernel (a + n) (by positivity) ((polyaRule Q₀ ha).opinion n) ⊗ₖ
      Kernel.prodMkLeft (Fin n → E) (drawSequence E))

variable (P : Measure E) [IsProbabilityMeasure P]

instance isProbabilityMeasure_latentLaw (n : ℕ) : IsProbabilityMeasure (latentLaw Q₀ ha P n) := by
  unfold latentLaw
  infer_instance

 
theorem map_latentLaw (n : ℕ) : (latentLaw Q₀ ha P n).map (fun p => joinedPath p.1 p.2.2) =
    hybridLaw (polyaRule Q₀ ha) P n := by
  have hm : Measurable fun p : (Fin n → E) × ProbabilityMeasure E × (ℕ → E) =>
      joinedPath p.1 p.2.2 :=
    (measurable_joinedPath n).comp (measurable_fst.prodMk measurable_snd.snd)
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg hm, lintegral_hybridLaw _ P n hg, latentLaw,
    Measure.lintegral_compProd (f := fun p : (Fin n → E) × ProbabilityMeasure E × (ℕ → E) =>
      g (joinedPath p.1 p.2.2)) (hg.comp hm)]
  refine lintegral_congr fun x => ?_
  have h1 : Measurable fun y : ℕ → E => g (joinedPath x y) :=
    hg.comp ((measurable_joinedPath n).comp measurable_prodMk_left)
  rw [Kernel.lintegral_compProd _ _ _ (f := fun p : ProbabilityMeasure E × (ℕ → E) =>
    g (joinedPath x p.2)) (h1.comp measurable_snd), continuation_polyaRule_eq,
    Measure.lintegral_bind (Kernel.aemeasurable _) h1.aemeasurable]
  rfl

theorem integral_latentLaw {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ)
    {g : (Fin n → E) × ProbabilityMeasure E × (ℕ → E) → F} (hg : StronglyMeasurable g) {C : ℝ}
    (hC : ∀ p, ‖g p‖ ≤ C) :
    ∫ p, g p ∂(latentLaw Q₀ ha P n) = ∫ ω, ∫ m, ∫ y, g (samplePrefix n ω, m, y) ∂(drawSequence E m)
      ∂(stickLaw (a + n) (by positivity) ((polyaRule Q₀ ha).opinion n (samplePrefix n ω)))
        ∂(Measure.infinitePi fun _ : ℕ => P) := by
  set κ := stickKernel (a + n) (by positivity) ((polyaRule Q₀ ha).opinion n) ⊗ₖ
    Kernel.prodMkLeft (Fin n → E) (drawSequence E) with hκ
  have hi (x : Fin n → E) : Integrable (fun p => g (x, p)) (κ x) :=
    Integrable.of_bound (hg.comp_measurable measurable_prodMk_left).aestronglyMeasurable C
      (ae_of_all _ fun p => hC _)
  have h1 : StronglyMeasurable fun x : Fin n → E => ∫ p, g (x, p) ∂(κ x) :=
    hg.integral_kernel_prod_right'
  rw [latentLaw, Measure.integral_compProd (Integrable.of_bound hg.aestronglyMeasurable C
    (ae_of_all _ hC)), ← map_samplePrefix, integral_map (measurable_samplePrefix n).aemeasurable
      h1.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  exact integral_compProd (hi (samplePrefix n ω))



theorem map_cellVector_latent {J : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {c : E → J} (hc : Measurable c) (n : ℕ) (x : Fin n → E) :
    (stickLaw (a + n) (by positivity) ((polyaRule Q₀ ha).opinion n x)).map (cellVector c) =
      gammaNormalizedLaw fun j => a * Q₀.real (c ⁻¹' {j}) + cellCount c x j := by
  have h1 := map_cellLimit ((polyaRule Q₀ ha).harmonicSteps n) (by positivity : 0 < a + n) hc
    ((keeps_polyaRule Q₀ ha c).keepsCells n) x
  have h2 := (keeps_polyaRule Q₀ ha c).cellLimitLaw_eq ha hc x
  have h3 (j : J) : (polyaRule Q₀ ha).initialWeight (c ⁻¹' {j}) = Q₀.real (c ⁻¹' {j}) :=
    initialWeight_ofCellKernel ha _ _
  rw [future_zero] at h1
  simp only [h3] at h2
  rw [map_cellVector_stickLaw _ _ hc]
  exact h1.symm.trans h2

end LatentLaw

section Limit

variable {P : Measure E} [IsProbabilityMeasure P] {f g h : E → ℝ} {B : ℝ}

omit [Nonempty E] in
 
theorem ae_tendsto_integral_polyaRule (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n : ℕ =>
      ∫ y, f y ∂((polyaRule Q₀ ha).opinion n (samplePrefix n ω))) atTop (𝓝 (∫ y, f y ∂P)) := by
  filter_upwards [ae_tendsto_empMean (P := P) hf (integrable_of_abs_le hf hB)] with ω hω
  have h1 : Tendsto (fun n : ℕ => ∫ y, f y ∂((polyaRule Q₀ ha).opinion n (samplePrefix n ω)) -
      empMean f n (samplePrefix n ω)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (tendsto_const_div_add_nat (a := a) (2 * a * B))
    have h2 := abs_integral_ofCellKernel_sub_le ha (isCellKernel_id Q₀) hf hB n (samplePrefix n ω)
    rw [cellMean_id hf] at h2
    exact h2
  simpa using h1.add hω

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem charFun_scaledStickLaw_one (R : HarmonicRule E a) (hg : Measurable g) (n : ℕ)
    (x : Fin n → E) : charFun (R.scaledStickLaw ha g n x : Measure ℝ) 1 =
      ∫ m, Complex.exp ((R.latentError g x m : ℝ) * Complex.I)
        ∂(stickLaw (a + n) (by positivity) (R.opinion n x)) := by
  have h5 : (R.scaledStickLaw ha g n x : Measure ℝ) =
      (stickLaw (a + n) (by positivity) (R.opinion n x)).map (R.latentError g x) := by
    rw [scaledStickLaw, Measure.coe_toProbabilityMeasure]
    refine congrArg (fun φ => Measure.map φ _) (funext fun m => ?_)
    rw [Function.comp_apply, smul_eq_mul, latentError]
  rw [h5, charFun_apply_real,
    integral_map (R.measurable_latentError_right hg x).aemeasurable (by fun_prop)]
  simp only [Complex.ofReal_one, one_mul]



theorem ae_tendsto_latent_charFun (hg : Measurable g) (hB : ∀ y, |g y| ≤ B) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n : ℕ =>
      ∫ m, Complex.exp (((polyaRule Q₀ ha).latentError g (samplePrefix n ω) m : ℝ) * Complex.I)
        ∂(stickLaw (a + n) (by positivity) ((polyaRule Q₀ ha).opinion n (samplePrefix n ω))))
          atTop (𝓝 (Real.exp (-(1 / 2 * Var[g; P])) : ℂ)) := by
  filter_upwards [ae_tendsto_variance_polyaRule Q₀ ha (P := P) hg hB] with ω hω
  have hv0 : 0 ≤ Var[g; P] := variance_nonneg _ _
  have hvB : Var[g; P] ≤ B ^ 2 := by
    rw [← featureVariance_eq_variance (memLp_two_of_abs_le hg hB)]
    exact featureVariance_le hB P
  have h1 : Tendsto (fun n : ℕ => |featureVariance ((polyaRule Q₀ ha).opinion n (samplePrefix n ω))
      g - Var[g; P]|) atTop (𝓝 0) := by
    have h2 := (hω.sub_const Var[g; P]).abs
    rw [sub_self, abs_zero] at h2
    refine h2.congr fun n => ?_
    rw [featureVariance_eq_variance (memLp_two_of_abs_le hg hB)]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    (tendsto_gaussianError ha.le tendsto_id tendsto_const_nhds h1 1 B)
  have h3 := (polyaRule Q₀ ha).stick_charFun_le ha hg hB n (samplePrefix n ω) hv0 hvB 1
  rw [charFun_scaledStickLaw_one ha _ hg, one_pow] at h3
  exact h3



theorem norm_window_charFun_sub_le (hh : Measurable h) (hB : ∀ y, |h y| ≤ B) {n : ℕ} (hn : 0 < n)
    (m : ProbabilityMeasure E) :
    ‖∫ y, Complex.exp ((samplingError (m : Measure E) h (samplePrefix n y) : ℝ) * Complex.I)
      ∂(drawSequence E m) - (Real.exp (-(1 / 2 * Var[h; (m : Measure E)])) : ℂ)‖ ≤
        drawError 1 B n := by
  have h1 := norm_integral_cexp_draws_sub_le (m := (m : Measure E)) hh hB hn 1
  simp only [one_mul, one_pow] at h1
  exact h1

 
theorem ae_tendsto_integral_abs_variance_sub (hh : Measurable h) (hB : ∀ y, |h y| ≤ B) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n : ℕ =>
      ∫ m : ProbabilityMeasure E, |Var[h; (m : Measure E)] - Var[h; P]|
        ∂(stickLaw (a + n) (by positivity) ((polyaRule Q₀ ha).opinion n (samplePrefix n ω))))
          atTop (𝓝 0) := by
  have hh2 : Measurable fun y => h y ^ 2 := hh.pow_const 2
  have hB2 (y : E) : |h y ^ 2| ≤ B ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB y) 2
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (Classical.arbitrary E))
  have hrate (C : ℝ) : Tendsto (fun n : ℕ => 2 * C / √(a + n + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ 1
        (tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop)))
  have hdist {φ : E → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ y, |φ y| ≤ C) (n : ℕ)
      (x : Fin n → E) : ∫ m : ProbabilityMeasure E, |∫ y, φ y ∂(m : Measure E) - ∫ y, φ y ∂P|
        ∂(stickLaw (a + n) (by positivity) ((polyaRule Q₀ ha).opinion n x)) ≤
          2 * C / √(a + n + 1) +
            |∫ y, φ y ∂((polyaRule Q₀ ha).opinion n x) - ∫ y, φ y ∂P| := by
    have hi : Integrable (fun m : ProbabilityMeasure E => |∫ y, φ y ∂(m : Measure E) -
        ∫ y, φ y ∂((polyaRule Q₀ ha).opinion n x)|)
          (stickLaw (a + n) (by positivity) ((polyaRule Q₀ ha).opinion n x)) :=
      ((integrable_of_abs_le (measurable_integral_random hφ) fun m =>
        abs_integral_le_of_abs_le hC).sub (integrable_const _)).abs
    refine (integral_mono_of_nonneg (ae_of_all _ fun m => abs_nonneg _)
      (hi.add (integrable_const (|∫ y, φ y ∂((polyaRule Q₀ ha).opinion n x) - ∫ y, φ y ∂P|)))
        (ae_of_all _ fun m => abs_sub_le _ _ _)).trans ?_
    have h3 := integral_add hi (integrable_const (μ := stickLaw (a + n) (by positivity)
      ((polyaRule Q₀ ha).opinion n x))
        (|∫ y, φ y ∂((polyaRule Q₀ ha).opinion n x) - ∫ y, φ y ∂P|))
    rw [integral_const, probReal_univ, one_smul] at h3
    exact h3.le.trans (add_le_add (integral_abs_stick_sub_le _ _ hφ hC) le_rfl)
  filter_upwards [ae_tendsto_integral_polyaRule Q₀ ha (P := P) hh hB,
    ae_tendsto_integral_polyaRule Q₀ ha (P := P) hh2 hB2] with ω h1 h2
  have h4 := ((hrate (B ^ 2)).add ((h2.sub_const (∫ y, h y ^ 2 ∂P)).abs)).add
    (((hrate B).add ((h1.sub_const (∫ y, h y ∂P)).abs)).const_mul (2 * B))
  simp only [sub_self, abs_zero, add_zero, mul_zero] at h4
  refine squeeze_zero (fun n => integral_nonneg fun m => abs_nonneg _) (fun n => ?_) h4
  have hi {φ : E → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ y, |φ y| ≤ C) :
      Integrable (fun m : ProbabilityMeasure E => |∫ y, φ y ∂(m : Measure E) - ∫ y, φ y ∂P|)
        (stickLaw (a + n) (by positivity)
          ((polyaRule Q₀ ha).opinion n (samplePrefix n ω))) :=
    ((integrable_of_abs_le (measurable_integral_random hφ) fun m =>
      abs_integral_le_of_abs_le hC).sub (integrable_const _)).abs
  refine (integral_mono_of_nonneg (ae_of_all _ fun m => abs_nonneg _)
    ((hi hh2 hB2).add ((hi hh hB).const_mul (2 * B)))
      (ae_of_all _ fun m => abs_variance_sub_le hh hB)).trans ?_
  have h5 := integral_add (hi hh2 hB2) ((hi hh hB).const_mul (2 * B))
  rw [integral_const_mul] at h5
  exact h5.le.trans (add_le_add (hdist hh2 hB2 n _)
    (mul_le_mul_of_nonneg_left (hdist hh hB n _) (by positivity)))



noncomputable def conditionalCharFun (g h : E → ℝ) (n : ℕ) (x : Fin n → E) : ℂ :=
  ∫ m, Complex.exp (((polyaRule Q₀ ha).latentError g x m : ℝ) * Complex.I) *
    ∫ y, Complex.exp ((samplingError (m : Measure E) h (samplePrefix n y) : ℝ) * Complex.I)
      ∂(drawSequence E m) ∂(stickLaw (a + n) (by positivity) ((polyaRule Q₀ ha).opinion n x))

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem measurable_windowError (hh : Measurable h) (n : ℕ) :
    Measurable fun p : ProbabilityMeasure E × (ℕ → E) =>
      samplingError (p.1 : Measure E) h (samplePrefix n p.2) :=
  (((measurable_empMean hh n).comp ((measurable_samplePrefix n).comp measurable_snd)).sub
    ((measurable_integral_random hh).comp measurable_fst)).const_mul _

theorem stronglyMeasurable_window_charFun (hh : Measurable h) (n : ℕ) :
    StronglyMeasurable fun m : ProbabilityMeasure E =>
      ∫ y, Complex.exp ((samplingError (m : Measure E) h (samplePrefix n y) : ℝ) * Complex.I)
        ∂(drawSequence E m) := by
  have h1 : StronglyMeasurable fun p : ProbabilityMeasure E × (ℕ → E) =>
      Complex.exp ((samplingError (p.1 : Measure E) h (samplePrefix n p.2) : ℝ) * Complex.I) := by
    have := measurable_windowError hh n
    exact Measurable.stronglyMeasurable (by fun_prop)
  exact h1.integral_kernel_prod_right' (κ := drawSequence E)

theorem norm_window_charFun_le (n : ℕ) (m : ProbabilityMeasure E) :
    ‖∫ y, Complex.exp ((samplingError (m : Measure E) h (samplePrefix n y) : ℝ) * Complex.I)
      ∂(drawSequence E m)‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun y => ?_)).trans ?_
  · rw [Complex.norm_exp_ofReal_mul_I]
  · rw [probReal_univ, mul_one]

theorem norm_conditionalCharFun_le (n : ℕ) (x : Fin n → E) :
    ‖conditionalCharFun Q₀ ha g h n x‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun m => ?_)).trans ?_
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact norm_window_charFun_le n m
  · rw [probReal_univ, mul_one]

theorem measurable_conditionalCharFun (hg : Measurable g) (hh : Measurable h) (n : ℕ) :
    StronglyMeasurable (conditionalCharFun Q₀ ha g h n) := by
  have h1 : StronglyMeasurable fun p : (Fin n → E) × ProbabilityMeasure E =>
      Complex.exp (((polyaRule Q₀ ha).latentError g p.1 p.2 : ℝ) * Complex.I) *
        ∫ y, Complex.exp ((samplingError (p.2 : Measure E) h (samplePrefix n y) : ℝ) * Complex.I)
          ∂(drawSequence E p.2) := by
    have h2 := measurable_latentError (polyaRule Q₀ ha) hg n
    exact (Measurable.stronglyMeasurable (by fun_prop)).mul
      ((stronglyMeasurable_window_charFun hh n).comp_measurable measurable_snd)
  exact h1.integral_kernel_prod_right'
    (κ := stickKernel (a + n) (by positivity) ((polyaRule Q₀ ha).opinion n))




theorem ae_tendsto_conditionalCharFun {C : ℝ} (hg : Measurable g) (hC : ∀ y, |g y| ≤ C)
    (hh : Measurable h) (hB : ∀ y, |h y| ≤ B) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n : ℕ =>
      conditionalCharFun Q₀ ha g h n (samplePrefix n ω)) atTop
        (𝓝 ((Real.exp (-(1 / 2 * Var[g; P])) : ℂ) * (Real.exp (-(1 / 2 * Var[h; P])) : ℂ))) := by
  filter_upwards [ae_tendsto_latent_charFun Q₀ ha (P := P) hg hC,
    ae_tendsto_integral_abs_variance_sub Q₀ ha (P := P) hh hB] with ω h1 h2
  set c : ℂ := (Real.exp (-(1 / 2 * Var[h; P])) : ℂ) with hc
  have h3 : Tendsto (fun n : ℕ => conditionalCharFun Q₀ ha g h n (samplePrefix n ω) -
      (∫ m, Complex.exp (((polyaRule Q₀ ha).latentError g (samplePrefix n ω) m : ℝ) * Complex.I)
        ∂(stickLaw (a + n) (by positivity) ((polyaRule Q₀ ha).opinion n (samplePrefix n ω)))) * c)
          atTop (𝓝 0) := by
    have h4 := (tendsto_drawError 1 B).add (h2.const_mul (1 / 2))
    rw [mul_zero, add_zero] at h4
    refine squeeze_zero_norm' ?_ h4
    filter_upwards [eventually_gt_atTop 0] with n hn
    set S := stickLaw (a + n) (by positivity : 0 < a + n)
      ((polyaRule Q₀ ha).opinion n (samplePrefix n ω)) with hS
    have hm : StronglyMeasurable fun m => Complex.exp
        (((polyaRule Q₀ ha).latentError g (samplePrefix n ω) m : ℝ) * Complex.I) := by
      have := (polyaRule Q₀ ha).measurable_latentError_right hg (samplePrefix n ω)
      exact Measurable.stronglyMeasurable (by fun_prop)
    have hψ := stronglyMeasurable_window_charFun (h := h) hh n
    have hi1 : Integrable (fun m => Complex.exp
        (((polyaRule Q₀ ha).latentError g (samplePrefix n ω) m : ℝ) * Complex.I) *
          ∫ y, Complex.exp ((samplingError (m : Measure E) h (samplePrefix n y) : ℝ) * Complex.I)
            ∂(drawSequence E m)) S :=
      Integrable.of_bound (hm.mul hψ).aestronglyMeasurable 1 (ae_of_all _ fun m => by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        exact norm_window_charFun_le n m)
    have hi2 : Integrable (fun m => Complex.exp
        (((polyaRule Q₀ ha).latentError g (samplePrefix n ω) m : ℝ) * Complex.I) * c) S :=
      (Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun m => by
        rw [Complex.norm_exp_ofReal_mul_I])).mul_const c
    have hi3 : Integrable (fun m : ProbabilityMeasure E =>
        |Var[h; (m : Measure E)] - Var[h; P]|) S := by
      have hv : Measurable fun m : ProbabilityMeasure E => Var[h; (m : Measure E)] := by
        have h5 (m : ProbabilityMeasure E) : Var[h; (m : Measure E)] =
            ∫ y, h y ^ 2 ∂(m : Measure E) - (∫ y, h y ∂(m : Measure E)) ^ 2 := by
          rw [variance_eq_sub (memLp_two_of_abs_le hh hB)]
          rfl
        simp only [h5]
        exact (measurable_integral_random (hh.pow_const 2)).sub
          ((measurable_integral_random hh).pow_const 2)
      refine Integrable.of_bound
        (continuous_abs.measurable.comp (hv.sub_const Var[h; P])).aestronglyMeasurable (2 * B ^ 2)
        (ae_of_all _ fun m => ?_)
      have h6 (p : Measure E) [IsProbabilityMeasure p] : |Var[h; p]| ≤ B ^ 2 := by
        rw [abs_of_nonneg (variance_nonneg _ _),
          ← featureVariance_eq_variance (memLp_two_of_abs_le hh hB)]
        exact featureVariance_le hB p
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (by linarith [h6 (m : Measure E), h6 P])
    rw [conditionalCharFun, ← hS, ← integral_mul_const, ← integral_sub hi1 hi2]
    refine (norm_integral_le_of_norm_le ((integrable_const (drawError 1 B n)).add
      (hi3.const_mul (1 / 2))) (ae_of_all _ fun m => ?_)).trans_eq ?_
    · rw [← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      refine (norm_sub_le_norm_sub_add_norm_sub _
        (Real.exp (-(1 / 2 * Var[h; (m : Measure E)])) : ℂ) _).trans
          (add_le_add (norm_window_charFun_sub_le hh hB hn m) ?_)
      rw [hc, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      refine (abs_exp_sub_exp_le (m := 0) ?_ ?_).trans_eq ?_
      · linarith [variance_nonneg h (m : Measure E)]
      · linarith [variance_nonneg h P]
      · rw [Real.exp_zero, one_mul, show -(1 / 2 * Var[h; (m : Measure E)]) -
          -(1 / 2 * Var[h; P]) = -(1 / 2 * (Var[h; (m : Measure E)] - Var[h; P])) by ring, abs_neg,
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    · have h7 := integral_add (integrable_const (μ := S) (drawError 1 B n))
        (hi3.const_mul (1 / 2))
      rw [integral_const, probReal_univ, one_smul, integral_const_mul] at h7
      exact h7
  have h8 := h3.add (h1.mul_const c)
  rw [zero_add] at h8
  refine h8.congr fun n => ?_
  rw [sub_add_cancel]






theorem tendsto_joint_charFun {A C : ℝ} (hf : Measurable f) (hA : ∀ y, |f y| ≤ A)
    (hg : Measurable g) (hC : ∀ y, |g y| ≤ C) (hh : Measurable h) (hB : ∀ y, |h y| ≤ B) :
    Tendsto (fun n : ℕ => ∫ p, Complex.exp ((samplingError P f p.1 +
      (polyaRule Q₀ ha).latentError g p.1 p.2.1 +
        samplingError (p.2.1 : Measure E) h (samplePrefix n p.2.2) : ℝ) * Complex.I)
          ∂(latentLaw Q₀ ha P n)) atTop (𝓝 ((Real.exp (-(1 / 2 * Var[f; P])) : ℂ) *
            ((Real.exp (-(1 / 2 * Var[g; P])) : ℂ) * (Real.exp (-(1 / 2 * Var[h; P])) : ℂ)))) := by
  set c : ℂ := (Real.exp (-(1 / 2 * Var[g; P])) : ℂ) * (Real.exp (-(1 / 2 * Var[h; P])) : ℂ)
    with hc
  set S := Measure.infinitePi fun _ : ℕ => P with hS
  have hG (n : ℕ) : StronglyMeasurable fun p : (Fin n → E) × ProbabilityMeasure E × (ℕ → E) =>
      Complex.exp ((samplingError P f p.1 + (polyaRule Q₀ ha).latentError g p.1 p.2.1 +
        samplingError (p.2.1 : Measure E) h (samplePrefix n p.2.2) : ℝ) * Complex.I) := by
    have h1 : Measurable fun p : (Fin n → E) × ProbabilityMeasure E × (ℕ → E) =>
        samplingError P f p.1 := (measurable_samplingError P hf n).comp measurable_fst
    have h2 : Measurable fun p : (Fin n → E) × ProbabilityMeasure E × (ℕ → E) =>
        (polyaRule Q₀ ha).latentError g p.1 p.2.1 :=
      Measurable.comp (g := fun q : (Fin n → E) × ProbabilityMeasure E =>
        (polyaRule Q₀ ha).latentError g q.1 q.2)
          (f := fun p : (Fin n → E) × ProbabilityMeasure E × (ℕ → E) => (p.1, p.2.1))
            (measurable_latentError (polyaRule Q₀ ha) hg n)
              (measurable_fst.prodMk measurable_snd.fst)
    have h3 : Measurable fun p : (Fin n → E) × ProbabilityMeasure E × (ℕ → E) =>
        samplingError (p.2.1 : Measure E) h (samplePrefix n p.2.2) :=
      Measurable.comp (g := fun q : ProbabilityMeasure E × (ℕ → E) =>
        samplingError (q.1 : Measure E) h (samplePrefix n q.2))
          (f := fun p : (Fin n → E) × ProbabilityMeasure E × (ℕ → E) => p.2)
            (measurable_windowError hh n) measurable_snd
    exact (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
      ((h1.add h2).add h3)).mul_const Complex.I)).stronglyMeasurable
  have h1 (n : ℕ) : ∫ p, Complex.exp ((samplingError P f p.1 +
      (polyaRule Q₀ ha).latentError g p.1 p.2.1 +
        samplingError (p.2.1 : Measure E) h (samplePrefix n p.2.2) : ℝ) * Complex.I)
          ∂(latentLaw Q₀ ha P n) =
      ∫ ω, Complex.exp ((samplingError P f (samplePrefix n ω) : ℝ) * Complex.I) *
        conditionalCharFun Q₀ ha g h n (samplePrefix n ω) ∂S := by
    rw [integral_latentLaw Q₀ ha P n (hG n) (C := 1) fun p => by
      rw [Complex.norm_exp_ofReal_mul_I]]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [conditionalCharFun]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun m => ?_)
    simp only
    rw [← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hU (n : ℕ) : StronglyMeasurable fun ω : ℕ → E =>
      Complex.exp ((samplingError P f (samplePrefix n ω) : ℝ) * Complex.I) := by
    have := (measurable_samplingError P hf n).comp (measurable_samplePrefix n)
    exact (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
      this).mul_const Complex.I)).stronglyMeasurable
  have hK (n : ℕ) : StronglyMeasurable fun ω : ℕ → E =>
      conditionalCharFun Q₀ ha g h n (samplePrefix n ω) :=
    (measurable_conditionalCharFun Q₀ ha hg hh n).comp_measurable (measurable_samplePrefix n)
  have h2 : Tendsto (fun n : ℕ => ∫ ω, Complex.exp ((samplingError P f (samplePrefix n ω) : ℝ) *
      Complex.I) ∂S) atTop (𝓝 (Real.exp (-(1 / 2 * Var[f; P])) : ℂ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ (tendsto_drawError 1 A)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h3 := norm_integral_cexp_draws_sub_le (m := P) hf hA hn 1
    simp only [one_mul, one_pow] at h3
    exact h3
  have h4 : Tendsto (fun n : ℕ => ∫ ω, Complex.exp ((samplingError P f (samplePrefix n ω) : ℝ) *
      Complex.I) * (conditionalCharFun Q₀ ha g h n (samplePrefix n ω) - c) ∂S) atTop (𝓝 0) := by
    have h5 : ∫ _ω : ℕ → E, (0 : ℂ) ∂S = 0 := integral_zero _ _
    rw [← h5]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1 + ‖c‖)
      (fun n => ((hU n).mul ((hK n).sub stronglyMeasurable_const)).aestronglyMeasurable)
        (integrable_const _) (fun n => ae_of_all _ fun ω => ?_) ?_
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact (norm_sub_le _ _).trans (add_le_add (norm_conditionalCharFun_le Q₀ ha n _) le_rfl)
    · filter_upwards [ae_tendsto_conditionalCharFun Q₀ ha (P := P) hg hC hh hB] with ω hω
      have h6 := (hω.sub_const c)
      rw [sub_self] at h6
      refine squeeze_zero_norm (fun n => ?_) (by simpa using h6.norm)
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h7 := h4.add (h2.mul_const c)
  rw [zero_add] at h7
  refine h7.congr fun n => ?_
  have hi1 : Integrable (fun ω => Complex.exp ((samplingError P f (samplePrefix n ω) : ℝ) *
      Complex.I)) S := Integrable.of_bound (hU n).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
        rw [Complex.norm_exp_ofReal_mul_I])
  have hi2 : Integrable (fun ω => Complex.exp ((samplingError P f (samplePrefix n ω) : ℝ) *
      Complex.I) * (conditionalCharFun Q₀ ha g h n (samplePrefix n ω) - c)) S := by
    refine Integrable.of_bound
      ((hU n).mul ((hK n).sub stronglyMeasurable_const)).aestronglyMeasurable
      (1 + ‖c‖) (ae_of_all _ fun ω => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact (norm_sub_le _ _).trans (add_le_add (norm_conditionalCharFun_le Q₀ ha n _) le_rfl)
  rw [h1, ← integral_mul_const, ← integral_add hi2 (hi1.mul_const c)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only
  ring

end Limit

end HarmonicRule

end CovarianceLoss.GaussianInterval

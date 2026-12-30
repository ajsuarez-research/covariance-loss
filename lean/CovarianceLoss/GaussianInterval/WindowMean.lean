import CovarianceLoss.GaussianInterval.WindowLimit











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.Interior
open scoped ENNReal NNReal Topology

universe u

section Perturbation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]



theorem norm_integral_cexp_perturb_le {X R : Ω → ℝ} (hX : Measurable X) (hR : Measurable R) {ε : ℝ}
    (hε : ∀ ω, |R ω| ≤ ε) : ‖∫ ω, Complex.exp ((X ω : ℝ) * Complex.I) ∂μ -
      ∫ ω, Complex.exp ((X ω - R ω : ℝ) * Complex.I) ∂μ‖ ≤ ε := by
  have hi1 : Integrable (fun ω => Complex.exp ((X ω : ℝ) * Complex.I)) μ :=
    Integrable.of_bound (Measurable.stronglyMeasurable (by fun_prop)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by rw [Complex.norm_exp_ofReal_mul_I])
  have hi2 : Integrable (fun ω => Complex.exp ((X ω - R ω : ℝ) * Complex.I)) μ :=
    Integrable.of_bound (Measurable.stronglyMeasurable (by fun_prop)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by rw [Complex.norm_exp_ofReal_mul_I])
  rw [← integral_sub hi1 hi2]
  refine (norm_integral_le_of_norm_le_const (C := ε) (ae_of_all _ fun ω => ?_)).trans
    (by rw [probReal_univ, mul_one])
  refine (norm_cexp_sub_cexp_le _ _).trans ?_
  rw [sub_sub_cancel]
  exact hε ω

end Perturbation

section Block

variable {E : Type u}

 
def nextBlock (n : ℕ) (ω : ℕ → E) (i : Fin n) : E := ω (n + i)

theorem nextBlock_joinedPath {n : ℕ} (x : Fin n → E) (y : ℕ → E) :
    nextBlock n (joinedPath x y) = samplePrefix n y :=
  funext fun i => joinedPath_tail x y i

variable [MeasurableSpace E]

 
theorem measurable_nextBlock_prefix (n : ℕ) :
    Measurable[prefixFiltration E (2 * n)] (nextBlock (E := E) n) := by
  have h1 : Measurable fun (x : Fin (2 * n) → E) (i : Fin n) => x ⟨n + i, by omega⟩ :=
    Measurable.of_eval fun i => measurable_pi_apply _
  exact h1.comp (comap_measurable (samplePrefix (2 * n)))

theorem measurable_nextBlock (n : ℕ) : Measurable (nextBlock (E := E) n) :=
  (measurable_nextBlock_prefix n).mono ((prefixFiltration E).le _) le_rfl

 
theorem map_nextBlock (P : Measure E) [IsProbabilityMeasure P] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => P).map (nextBlock n) = Measure.pi fun _ : Fin n => P :=
  (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => P)
    (f := fun i : Fin n => n + (i : ℕ)) fun i j h => Fin.ext (by simpa using h)).trans
      (Measure.infinitePi_eq_pi _)

variable {P : Measure E} [IsProbabilityMeasure P] {f : E → ℝ} {B : ℝ}

theorem measurable_cexp_samplingError (P : Measure E) (hf : Measurable f) (n : ℕ) :
    Measurable fun x : Fin n → E => Complex.exp ((samplingError P f x : ℝ) * Complex.I) := by
  have h1 := measurable_samplingError P hf n
  fun_prop



theorem tendsto_block_charFun (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) :
    Tendsto (fun n : ℕ => ∫ ω, Complex.exp ((samplingError P f (nextBlock n ω) : ℝ) * Complex.I)
      ∂(Measure.infinitePi fun _ : ℕ => P)) atTop
        (𝓝 (Real.exp (-(1 / 2 * Var[f; P])) : ℂ)) := by
  have h1 (n : ℕ) : ∫ ω, Complex.exp ((samplingError P f (nextBlock n ω) : ℝ) * Complex.I)
      ∂(Measure.infinitePi fun _ : ℕ => P) =
        ∫ ω, Complex.exp ((samplingError P f (samplePrefix n ω) : ℝ) * Complex.I)
          ∂(Measure.infinitePi fun _ : ℕ => P) := by
    have hm := (measurable_cexp_samplingError P hf n).stronglyMeasurable
    rw [← integral_map (μ := Measure.infinitePi fun _ : ℕ => P)
      (measurable_nextBlock n).aemeasurable (f := fun x : Fin n → E =>
        Complex.exp ((samplingError P f x : ℝ) * Complex.I)) hm.aestronglyMeasurable,
      map_nextBlock, ← map_samplePrefix, integral_map (measurable_samplePrefix n).aemeasurable
        hm.aestronglyMeasurable]
  simp only [h1]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ (tendsto_drawError 1 B)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h2 := norm_integral_cexp_draws_sub_le (m := P) hf hB hn 1
  simp only [one_mul, one_pow] at h2
  exact h2

end Block

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
variable (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a)
variable {P : Measure E} [IsProbabilityMeasure P] {f : E → ℝ} {B : ℝ}

omit [StandardBorelSpace E] [Nonempty E] [IsProbabilityMeasure P] in


theorem samplingError_eq_add (R : HarmonicRule E a) {n : ℕ} (x z : Fin n → E)
    (m : ProbabilityMeasure E) : samplingError P f z =
      samplingError P f x + R.latentError f x m + samplingError (m : Measure E) f z +
        √n * (∫ y, f y ∂(R.opinion n x) - empMean f n x) := by
  unfold samplingError latentError
  ring



theorem norm_block_charFun_sub_le (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) (n : ℕ) :
    ‖∫ p, Complex.exp ((samplingError P f (samplePrefix n p.2.2) : ℝ) * Complex.I)
        ∂(latentLaw Q₀ ha P n) - ∫ p, Complex.exp ((samplingError P f p.1 +
          (polyaRule Q₀ ha).latentError f p.1 p.2.1 +
            samplingError (p.2.1 : Measure E) f (samplePrefix n p.2.2) : ℝ) * Complex.I)
              ∂(latentLaw Q₀ ha P n)‖ ≤ 2 * a * B * (√(n : ℝ) / (a + n)) := by
  have hm1 : Measurable fun p : (Fin n → E) × ProbabilityMeasure E × (ℕ → E) =>
      samplingError P f (samplePrefix n p.2.2) :=
    (measurable_samplingError P hf n).comp
      ((measurable_samplePrefix n).comp (measurable_snd.comp measurable_snd))
  have hm2 : Measurable fun p : (Fin n → E) × ProbabilityMeasure E × (ℕ → E) =>
      √(n : ℝ) * (∫ y, f y ∂((polyaRule Q₀ ha).opinion n p.1) - empMean f n p.1) :=
    (((hf.stronglyMeasurable.integral_kernel (κ := (polyaRule Q₀ ha).opinion n)).measurable.comp
      measurable_fst).sub ((measurable_empMean hf n).comp measurable_fst)).const_mul _
  have heq (p : (Fin n → E) × ProbabilityMeasure E × (ℕ → E)) :
      samplingError P f p.1 + (polyaRule Q₀ ha).latentError f p.1 p.2.1 +
        samplingError (p.2.1 : Measure E) f (samplePrefix n p.2.2) =
      samplingError P f (samplePrefix n p.2.2) -
        √(n : ℝ) * (∫ y, f y ∂((polyaRule Q₀ ha).opinion n p.1) - empMean f n p.1) := by
    rw [samplingError_eq_add (P := P) (polyaRule Q₀ ha) p.1 (samplePrefix n p.2.2) p.2.1]
    ring
  simp only [heq]
  refine norm_integral_cexp_perturb_le hm1 hm2 fun p => ?_
  have h4 := abs_sqrt_mul_integral_ofCellKernel_sub_le ha (isCellKernel_id Q₀) hf hB n p.1
  rw [cellMean_id hf] at h4
  exact h4

 
theorem integral_block_hybridLaw (hf : Measurable f) (n : ℕ) :
    ∫ ω, Complex.exp ((samplingError P f (nextBlock n ω) : ℝ) * Complex.I)
      ∂(hybridLaw (polyaRule Q₀ ha) P n) =
        ∫ p, Complex.exp ((samplingError P f (samplePrefix n p.2.2) : ℝ) * Complex.I)
          ∂(latentLaw Q₀ ha P n) := by
  have hjm : Measurable fun p : (Fin n → E) × ProbabilityMeasure E × (ℕ → E) =>
      joinedPath p.1 p.2.2 :=
    (measurable_joinedPath n).comp (measurable_fst.prodMk measurable_snd.snd)
  have hm : Measurable fun ω : ℕ → E =>
      Complex.exp ((samplingError P f (nextBlock n ω) : ℝ) * Complex.I) :=
    (measurable_cexp_samplingError P hf n).comp (measurable_nextBlock n)
  rw [← map_latentLaw, integral_map hjm.aemeasurable hm.stronglyMeasurable.aestronglyMeasurable]
  simp only [nextBlock_joinedPath]



theorem tendsto_hybrid_block_charFun (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) :
    Tendsto (fun n : ℕ => ∫ ω, Complex.exp ((samplingError P f (nextBlock n ω) : ℝ) * Complex.I)
      ∂(hybridLaw (polyaRule Q₀ ha) P n)) atTop
        (𝓝 (Real.exp (-(3 / 2 * Var[f; P])) : ℂ)) := by
  have h0 := tendsto_joint_charFun Q₀ ha (P := P) hf hB hf hB hf hB
  have hc : (Real.exp (-(1 / 2 * Var[f; P])) : ℂ) * ((Real.exp (-(1 / 2 * Var[f; P])) : ℂ) *
      (Real.exp (-(1 / 2 * Var[f; P])) : ℂ)) = (Real.exp (-(3 / 2 * Var[f; P])) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  rw [hc] at h0
  have h3 := (squeeze_zero_norm (norm_block_charFun_sub_le Q₀ ha (P := P) hf hB)
    (tendsto_const_mul_sqrt_div ha (2 * a * B))).add h0
  rw [zero_add] at h3
  refine h3.congr fun n => ?_
  rw [sub_add_cancel, integral_block_hybridLaw Q₀ ha hf n]

end HarmonicRule

end CovarianceLoss.GaussianInterval

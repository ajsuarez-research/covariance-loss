import CovarianceLoss.ChungLimit.ChungTheorem
import CovarianceLoss.DriftConvergence.IndependentObservations
import CovarianceLoss.SpectralCollapse.GainCoupling

















namespace CovarianceLoss.ChungLimit

open MeasureTheory ProbabilityTheory Filter CovarianceLoss.DriftConvergence Asymptotics
open CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
open scoped Topology ENNReal NNReal

universe u

variable {E : Type u} [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P] {f : E → ℝ}

theorem measurable_unitResponse (hf : Measurable f) : Measurable fun p : ℝ × E => p.1 - f p.2 :=
  measurable_fst.sub (hf.comp measurable_snd)

 
noncomputable def unitKernel (hf : Measurable f) : Kernel ℝ ℝ :=
  responseKernel P (measurable_unitResponse hf)

instance (hf : Measurable f) : IsMarkovKernel (unitKernel P hf) :=
  inferInstanceAs (IsMarkovKernel (responseKernel P (measurable_unitResponse hf)))

theorem integral_unitKernel (hf : Measurable f) {g : ℝ → ℝ} (hg : Measurable g) (x : ℝ) :
    ∫ y, g y ∂(unitKernel P hf x) = ∫ z, g (x - f z) ∂P :=
  integral_responseKernel P (measurable_unitResponse hf) hg.stronglyMeasurable x

theorem meanResponse_unitKernel (hf : Measurable f) (hi : Integrable f P) (x : ℝ) :
    meanResponse (unitKernel P hf) x = x - ∫ z, f z ∂P := by
  rw [unitKernel, meanResponse_responseKernel, integral_sub (integrable_const x) hi,
    integral_const, probReal_univ, one_smul]

 
theorem chungAssumptions_unitSlope (hf : Measurable f) (hm : ∀ p : ℕ, MemLp f p P) :
    ChungAssumptions (unitKernel P hf) 0 (∫ z, f z ∂P) 1 √(∫ z, (f z - ∫ z', f z' ∂P) ^ 2 ∂P) := by
  have hi : Integrable f P := memLp_one_iff_integrable.1 (by simpa using hm 1)
  have hM := meanResponse_unitKernel P hf hi
  set a : ℝ := ∫ z, f z ∂P with ha
  refine
    { sign := fun x hx => ?_
      slope_pos := one_pos
      slope := ?_
      separated := fun δ hδ => ⟨δ, hδ, fun x hx => ?_⟩
      variance := fun x => ?_
      bounded := fun R => ⟨R + |a|, fun x hx => ?_⟩
      growth := ⟨1 / 2, by norm_num, 3 / 2, 2 * |a| + 1, fun x hx => ?_⟩
      memLp := fun x p => ?_
      moments := fun p _ => ⟨∫ z, (a - f z) ^ p ∂P, fun x => ?_⟩ }
  · rw [hM, sub_zero]
    exact mul_self_pos.2 (sub_ne_zero.2 hx)
  · simp only [hM, sub_zero, one_mul, sub_self]
    exact isLittleO_zero _ _
  · rw [hM, sub_zero]
    exact hx.le
  · rw [hM, integral_unitKernel P hf (by fun_prop), Real.sq_sqrt
      (integral_nonneg fun z => sq_nonneg _)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    ring
  · rw [hM]
    exact (abs_sub _ _).trans (by linarith)
  · rw [hM]
    have h1 : 0 < |x| := by linarith [abs_nonneg a]
    have h2 : x ≠ 0 := abs_pos.1 h1
    have h3 : (x - a) / x = 1 - a / x := by field_simp
    have h4 : |a / x| ≤ 1 / 2 := by
      rw [abs_div, div_le_iff₀ h1]
      linarith
    rw [h3]
    constructor <;> linarith [abs_le.1 h4]
  · have h1 : MemLp (fun z => x - f z) p P := (memLp_const x).sub (hm p)
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable
      ((measurable_unitResponse hf).comp measurable_prodMk_left).aemeasurable).2 h1
  · rw [hM, integral_unitKernel P hf (by fun_prop)]
    refine (integral_congr_ae (ae_of_all _ fun z => ?_)).le
    ring

 
theorem lowerSlope_unitSlope (hf : Measurable f) (hi : Integrable f P) :
    lowerSlope (unitKernel P hf) 0 (∫ z, f z ∂P) = 1 := by
  have h1 : ∀ x : {x : ℝ // x ≠ ∫ z, f z ∂P},
      (meanResponse (unitKernel P hf) x - 0) / ((x : ℝ) - ∫ z, f z ∂P) = 1 := fun x => by
    rw [meanResponse_unitKernel P hf hi, sub_zero]
    exact div_self (sub_ne_zero.2 x.2)
  have : Nonempty {x : ℝ // x ≠ ∫ z, f z ∂P} := ⟨⟨(∫ z, f z ∂P) + 1, by simp⟩⟩
  rw [lowerSlope, iInf_congr h1, ciInf_const]

variable {g : ℝ}

theorem hasResponseLaw_unshifted (g z₀ : ℝ) (hf : Measurable f) :
    HasResponseLaw (fun n ω => unshifted g z₀ f n ω) (fun n ω => unshifted g z₀ f n ω - f (ω n))
      (fun _ => unitKernel P hf) (Measure.infinitePi fun _ : ℕ => P) := by
  have h1 : ∀ n, ∃ F : (Fin n → E) → ℝ, Measurable F ∧
      ∀ ω : ℕ → E, unshifted g z₀ f n ω = F (samplePrefix n ω) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => z₀, measurable_const, fun ω => rfl⟩
    | succ n ih =>
      obtain ⟨F, hF, h2⟩ := ih
      refine ⟨fun z => F (fun i => z i.castSucc) +
        g / ((n : ℝ) + 1) * (f (z (Fin.last n)) - F (fun i => z i.castSucc)), ?_, fun ω => ?_⟩
      · have h3 : Measurable fun z : Fin (n + 1) → E => F fun i => z i.castSucc :=
          hF.comp (Measurable.of_eval fun i => measurable_pi_apply _)
        exact h3.add (((hf.comp (measurable_pi_apply _)).sub h3).const_mul _)
      · rw [unshifted, recursion_succ]
        change (1 - _) * unshifted g z₀ f n ω + _ = _
        rw [h2]
        change _ = F (samplePrefix n ω) + g / ((n : ℝ) + 1) * (f (ω n) - F (samplePrefix n ω))
        ring
  choose F hF h2 using h1
  have h3 := hasResponseLaw_of_independent P (measurable_unitResponse hf) hF
  simp only [← h2] at h3
  exact h3

omit [MeasurableSpace E] in
theorem unshifted_succ (g z₀ : ℝ) (f : E → ℝ) (n : ℕ) (ω : ℕ → E) :
    unshifted g z₀ f (n + 1) ω =
      unshifted g z₀ f n ω - g / ((n : ℝ) + 1) * (unshifted g z₀ f n ω - f (ω n) - 0) := by
  rw [unshifted, recursion_succ]
  change (1 - _) * unshifted g z₀ f n ω + _ = _
  ring



theorem tendsto_moments_unshifted (hg : 1 / 2 < g) (hf : Measurable f)
    (hm : ∀ p : ℕ, MemLp f p P) (z₀ : ℝ) (r : ℕ) :
    Tendsto (fun n : ℕ => √(n : ℝ) ^ r *
        ∫ ω, (unshifted g z₀ f n ω - ∫ z, f z ∂P) ^ r ∂(Measure.infinitePi fun _ : ℕ => P)) atTop
      (𝓝 (normalMoment ((∫ z, (f z - ∫ z', f z' ∂P) ^ 2 ∂P) * g ^ 2 / (2 * g - 1)) r)) := by
  have hi : Integrable f P := memLp_one_iff_integrable.1 (by simpa using hm 1)
  have h1 := chung_moments (chungAssumptions_unitSlope P hf hm)
    (hasResponseLaw_unshifted P g z₀ hf) (c := g) (fun n => ae_of_all _ fun ω => by
      exact unshifted_succ g z₀ f n ω)
    (by rw [lowerSlope_unitSlope P hf hi]; linarith) (fun p => memLp_const z₀) r
  rw [Real.sq_sqrt (integral_nonneg fun z => sq_nonneg _), mul_one] at h1
  have h2 : Tendsto (fun n : ℕ => (√(n : ℝ) / √((n : ℝ) + 1)) ^ r) atTop (𝓝 1) := by
    have h3 : Tendsto (fun n : ℕ => √((n : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 1) := by
      simpa using (tendsto_natCast_div_add_atTop (1 : ℝ)).sqrt
    have h4 := h3.pow r
    rw [one_pow] at h4
    refine h4.congr fun n => ?_
    rw [Real.sqrt_div (Nat.cast_nonneg n)]
  have h3 := h2.mul h1
  rw [one_mul] at h3
  refine h3.congr fun n => ?_
  have h4 : √((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ h4]

 
theorem tendsto_second_moment_unshifted (hg : 1 / 2 < g) (hf : Measurable f)
    (hm : ∀ p : ℕ, MemLp f p P) (z₀ : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) *
        ∫ ω, (unshifted g z₀ f n ω - ∫ z, f z ∂P) ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P)) atTop
      (𝓝 ((∫ z, (f z - ∫ z', f z' ∂P) ^ 2 ∂P) * g ^ 2 / (2 * g - 1))) := by
  have h1 := tendsto_moments_unshifted P hg hf hm z₀ 2
  simp only [normalMoment, Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_zero, zero_add, one_mul,
    mul_one] at h1
  exact h1



theorem tendstoInDistribution_unshifted (hg : 1 / 2 < g) (hf : Measurable f)
    (hm : ∀ p : ℕ, MemLp f p P) (z₀ : ℝ) {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0
      ((∫ z, (f z - ∫ z', f z' ∂P) ^ 2 ∂P) * g ^ 2 / (2 * g - 1)).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω =>
      √((n : ℝ) + 1) * (unshifted g z₀ f n ω - ∫ z, f z ∂P)) atTop Z
      (fun _ => Measure.infinitePi fun _ : ℕ => P) P' := by
  have hi : Integrable f P := memLp_one_iff_integrable.1 (by simpa using hm 1)
  refine chung_normal_limit (chungAssumptions_unitSlope P hf hm)
    (hasResponseLaw_unshifted P g z₀ hf) (c := g) (fun n => ae_of_all _ fun ω => by
      exact unshifted_succ g z₀ f n ω)
    (by rw [lowerSlope_unitSlope P hf hi]; linarith) ?_
  rwa [Real.sq_sqrt (integral_nonneg fun z => sq_nonneg _), mul_one]

end CovarianceLoss.ChungLimit

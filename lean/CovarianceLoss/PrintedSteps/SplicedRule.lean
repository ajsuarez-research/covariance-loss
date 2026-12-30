import CovarianceLoss.FeatureLaws
import CovarianceLoss.GaussianInterval.TriggerClock
import CovarianceLoss.Intervention.PolicyRule
import CovarianceLoss.ZeroLossLaw










namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.HarmonicRule
open CovarianceLoss.Intervention
open scoped ENNReal

universe u

section Splice

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a) (N : ℕ) (u : ℝ)

 
noncomputable def splicedOpinion : ∀ n, Kernel (Fin n → E) E
  | 0 => R.opinion 0
  | n + 1 => if n < N then R.opinion (n + 1) else
      blend (fun _ => (1 - u) / (a + n + 1)) measurable_const
        ((splicedOpinion n).comap (fun x => (Fin.init x : Fin n → E)) (Policy.measurable_init n))
        (Kernel.deterministic (fun x => x (Fin.last n)) (measurable_pi_apply _))

theorem splicedOpinion_of_le {n : ℕ} (h : n ≤ N) : splicedOpinion R N u n = R.opinion n := by
  cases n with
  | zero => rfl
  | succ n => exact ite_eq_left h

theorem splicedOpinion_snoc {n : ℕ} (h : N ≤ n) (x : Fin n → E) (y : E) :
    splicedOpinion R N u (n + 1) (Fin.snoc (α := fun _ => E) x y) =
      ENNReal.ofReal (1 - (1 - u) / (a + n + 1)) • splicedOpinion R N u n x +
        ENNReal.ofReal ((1 - u) / (a + n + 1)) • Measure.dirac y := by
  rw [splicedOpinion, ite_eq_right h.not_gt, blend_apply, Kernel.comap_apply,
    Kernel.deterministic_apply, Fin.init_snoc, Fin.snoc_last]

 
noncomputable def splicedSmoothing (n : ℕ) : Kernel ((Fin n → E) × E) E :=
  if n < N then R.smoothing n else
    blend (fun _ => u) measurable_const (Kernel.deterministic Prod.snd measurable_snd)
      ((splicedOpinion R N u n).comap Prod.fst measurable_fst)

theorem splicedSmoothing_apply {n : ℕ} (h : N ≤ n) (x : Fin n → E) (y : E) :
    splicedSmoothing R N u n (x, y) = ENNReal.ofReal (1 - u) • Measure.dirac y +
      ENNReal.ofReal u • splicedOpinion R N u n x := by
  rw [splicedSmoothing, ite_eq_right h.not_gt, blend_apply, Kernel.comap_apply,
    Kernel.deterministic_apply]

variable {u} (ha : 0 ≤ a) (h0 : 0 ≤ u) (h1 : u ≤ 1)

include ha h0 h1 in
theorem step_mem (n : ℕ) : 0 ≤ (1 - u) / (a + n + 1) ∧ (1 - u) / (a + n + 1) ≤ 1 := by
  have h : (0 : ℝ) < a + n + 1 := by positivity
  refine ⟨div_nonneg (sub_nonneg.2 h1) h.le, (div_le_one h).2 ?_⟩
  linarith [Nat.cast_nonneg (α := ℝ) n]

include ha h0 h1 in
theorem isMarkovKernel_splicedOpinion : ∀ n, IsMarkovKernel (splicedOpinion R N u n)
  | 0 => R.markov_opinion 0
  | n + 1 => by
    have := isMarkovKernel_splicedOpinion n
    rw [splicedOpinion]
    split_ifs
    · exact R.markov_opinion _
    · exact isMarkovKernel_blend _ (fun _ => (step_mem ha h0 h1 n).1)
        (fun _ => (step_mem ha h0 h1 n).2) _ _

 
noncomputable def splice : HarmonicRule E a where
  opinion := splicedOpinion R N u
  smoothing := splicedSmoothing R N u
  markov_opinion := isMarkovKernel_splicedOpinion R N ha h0 h1
  markov_smoothing n := by
    have := isMarkovKernel_splicedOpinion R N ha h0 h1 n
    rw [splicedSmoothing]
    split_ifs
    · exact R.markov_smoothing _
    · exact isMarkovKernel_blend _ (fun _ => h0) (fun _ => h1) _ _
  invariant n x := by
    have := isMarkovKernel_splicedOpinion R N ha h0 h1 n
    rcases lt_or_ge n N with h | h
    · rw [splicedSmoothing, ite_eq_left h, splicedOpinion_of_le R N u h.le]
      exact R.invariant n x
    · ext s hs
      have h2 : ∫⁻ y, (Measure.dirac y : Measure E) s ∂(splicedOpinion R N u n x) =
          splicedOpinion R N u n x s := by
        simp only [Measure.dirac_apply' _ hs]
        exact lintegral_indicator_one hs
      have h4 : Measurable fun y : E => (Measure.dirac y : Measure E) s :=
        (Measure.measurable_coe hs).comp Measure.measurable_dirac
      rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
      simp only [Kernel.sectR_apply, splicedSmoothing_apply R N u h, add_apply, smul_apply,
        smul_eq_mul]
      rw [lintegral_add_left (h4.const_mul _), lintegral_const_mul _ h4, h2, lintegral_const,
        measure_univ, mul_one, ← add_mul, ofReal_one_sub_add h0 h1, one_mul]
  update n x y := by
    rcases lt_or_ge n N with h | h
    · rw [splicedOpinion_of_le R N u h, splicedOpinion_of_le R N u h.le, splicedSmoothing,
        ite_eq_left h]
      exact R.update n x y
    · have hg : (0 : ℝ) ≤ (a + n + 1)⁻¹ := by positivity
      have hg1 : (a + n + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity))
      have h2 : ENNReal.ofReal (1 - (a + n + 1)⁻¹) + ENNReal.ofReal (a + n + 1)⁻¹ *
          ENNReal.ofReal u = ENNReal.ofReal (1 - (1 - u) / (a + n + 1)) := by
        rw [← ENNReal.ofReal_mul hg, ← ENNReal.ofReal_add (sub_nonneg.2 hg1) (mul_nonneg hg h0)]
        congr 1
        ring
      have h3 : ENNReal.ofReal (a + n + 1)⁻¹ * ENNReal.ofReal (1 - u) =
          ENNReal.ofReal ((1 - u) / (a + n + 1)) := by
        rw [← ENNReal.ofReal_mul hg]
        congr 1
        ring
      rw [splicedOpinion_snoc R N u h, splicedSmoothing_apply R N u h, smul_add, smul_smul,
        smul_smul, h3, add_left_comm, ← add_smul, h2, add_comm]

theorem splice_opinion_of_le {n : ℕ} (h : n ≤ N) :
    (splice R N ha h0 h1).opinion n = R.opinion n :=
  splicedOpinion_of_le R N u h

theorem splice_smoothing_of_lt {n : ℕ} (h : n < N) :
    (splice R N ha h0 h1).smoothing n = R.smoothing n :=
  ite_eq_left h

end Splice

section Laws

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a) (N : ℕ)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] {Φ : E → H}

 
theorem splice_one_opinion (ha : 0 ≤ a) (x : Fin N → E) (y : ℕ → E) (k : ℕ) :
    (splice R N ha zero_le_one le_rfl).opinion (N + k) (joinedHistory x k y) = R.opinion N x := by
  induction k with
  | zero =>
    have h : joinedHistory x 0 y = x := joinedHistory_zero x y
    have h2 : (splice R N ha zero_le_one le_rfl).opinion (N + 0) = R.opinion N :=
      splice_opinion_of_le R N ha zero_le_one le_rfl le_rfl
    rw [h, h2]
  | succ k ih =>
    rw [joinedHistory_succ]
    refine (splicedOpinion_snoc R N 1 (Nat.le_add_right N k) _ _).trans ?_
    rw [sub_self, zero_div, sub_zero, ENNReal.ofReal_one, one_smul, ENNReal.ofReal_zero, zero_smul,
      add_zero]
    exact ih

 
theorem splice_one_terminal (ha : 0 ≤ a) (x : Fin N → E) :
    (continuation ((splice R N ha zero_le_one le_rfl).future N) x).map
        ((splice R N ha zero_le_one le_rfl).terminalFeature Φ N x) =
      Measure.dirac (∫ y, Φ y ∂(R.opinion N x)) := by
  have h : (splice R N ha zero_le_one le_rfl).terminalFeature Φ N x =
      fun _ => ∫ y, Φ y ∂(R.opinion N x) := by
    funext y
    have h2 (k : ℕ) : (splice R N ha zero_le_one le_rfl).future N k (withStart x k y) =
        R.opinion N x := splice_one_opinion R N ha x y k
    rw [HarmonicRule.terminalFeature]
    simp only [h2]
    exact tendsto_const_nhds.limUnder_eq
  rw [h, Measure.map_const, measure_univ, one_smul]

variable [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] [BorelSpace H]
  [SecondCountableTopology H]



theorem splice_zero_terminal (ha : 0 < a) (hN : 0 < N) (x : Fin N → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion N x)) :
    (continuation ((splice R N ha.le le_rfl zero_le_one).future N) x).map
        ((splice R N ha.le le_rfl zero_le_one).terminalFeature Φ N x) =
      (stickLaw (a + N) (by positivity) (R.opinion N x)).map
        (fun p : ProbabilityMeasure E => ∫ y, Φ y ∂(p : Measure E)) := by
  set S := splice R N ha.le le_rfl zero_le_one with hS
  have hq : S.opinion N = R.opinion N := splice_opinion_of_le R N ha.le le_rfl zero_le_one le_rfl
  have hi' : MemLp Φ 2 (S.opinion N x) := by rwa [hq]
  have hK (k : ℕ) (z : History (Fin N → E) E k) (y : E) :
      (S.futureSmoothing N k).sectR z y = Measure.dirac y := by
    refine (splicedSmoothing_apply R N 0 (Nat.le_add_right N k) (Fin.append z.1 z.2) y).trans ?_
    rw [sub_zero, ENNReal.ofReal_one, one_smul, ENNReal.ofReal_zero, zero_smul, add_zero]
  have hloss : S.featureLoss Φ N x = 0 := by
    have h1 (k : ℕ) (z : History (Fin N → E) E k) : S.stepDeficit Φ N k z = 0 := by
      simp only [HarmonicRule.stepDeficit, kernelLoss, hK, featureVariance, integral_dirac,
        sub_self, integral_zero]
    simp only [HarmonicRule.featureLoss, pathLoss, h1, integral_zero, zero_div, tsum_zero, mul_zero]
  have hτ := (S.stronglyMeasurable_terminalFeature hΦ N x).measurable
  have hF : Measurable fun v : H => √(N : ℝ) • (v - ∫ z, Φ z ∂(S.opinion N x)) := by fun_prop
  have hc : Continuous fun v : H => ‖v‖ ^ 2 := continuous_norm.pow 2
  have hd : Continuous fun v : H => ‖v - ∫ z, Φ z ∂(S.opinion N x)‖ ^ 2 :=
    (continuous_id.sub continuous_const).norm.pow 2
  obtain ⟨h1, -⟩ := S.scaledFeature_second ha N x hΦ hi'
  rw [hloss, sub_zero] at h1
  have h2 : (∫ y, ‖√(N : ℝ) • (S.terminalFeature Φ N x y - ∫ z, Φ z ∂(S.opinion N x))‖ ^ 2
      ∂(continuation (S.future N) x)) = N / (a + N + 1) * featureVariance (S.opinion N x) Φ := by
    rw [← h1]
    exact (integral_map (hF.comp hτ).aemeasurable hc.aestronglyMeasurable).symm
  have h3 := S.terminalFeature_eq_stick_of_second ha N x hΦ hi' (by
    rw [integral_map hτ.aemeasurable hd.aestronglyMeasurable]
    simp_rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg N)]
      at h2 ⊢
    rw [integral_const_mul] at h2
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hp : (0 : ℝ) < a + N + 1 := by positivity
    field_simp at h2 ⊢
    linarith)
  rw [h3]
  simp only [hq]

end Laws

end CovarianceLoss.PrintedSteps

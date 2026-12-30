import Probability.Observation
import CovarianceLoss.GaussianInterval.PrefixMartingale
import CovarianceLoss.SpectralCollapse.StepWeights











namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.HilbertCoupling CovarianceLoss.GaussianInterval
open scoped ENNReal Topology RealInnerProductSpace

section PrefixNext

variable {E F : Type*} [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}



theorem integral_prefix_next_of_integrable {G : (Fin n → E) × E → F} (hG : StronglyMeasurable G)
    (hi : Integrable (fun ω => G (samplePrefix n ω, ω n)) (Measure.infinitePi fun _ : ℕ => P)) :
    ∫ ω, G (samplePrefix n ω, ω n) ∂(Measure.infinitePi fun _ : ℕ => P) =
      ∫ ω, ∫ y, G (samplePrefix n ω, y) ∂P ∂(Measure.infinitePi fun _ : ℕ => P) := by
  have hm : Measurable fun ω : ℕ → E => (samplePrefix n ω, ω n) :=
    (measurable_samplePrefix n).prodMk (measurable_pi_apply n)
  have hi' := (integrable_map_measure hG.aestronglyMeasurable hm.aemeasurable).2 hi
  rw [map_prefix_next] at hi'
  rw [← integral_map hm.aemeasurable hG.aestronglyMeasurable, map_prefix_next, integral_prod _ hi',
    ← map_samplePrefix, integral_map (measurable_samplePrefix n).aemeasurable
      hG.integral_prod_right'.aestronglyMeasurable]

end PrefixNext

namespace StepWeights

 
noncomputable def sampleFactor (w : StepWeights) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (1 - w n) ^ 2 * sampleFactor w n + w n ^ 2

theorem sampleFactor_zero (w : StepWeights) : w.sampleFactor 0 = 0 := rfl

theorem sampleFactor_succ (w : StepWeights) (n : ℕ) :
    w.sampleFactor (n + 1) = (1 - w n) ^ 2 * w.sampleFactor n + w n ^ 2 := rfl

 
theorem sampleFactor_mem (w : StepWeights) (n : ℕ) :
    0 ≤ w.sampleFactor n ∧ w.sampleFactor n ≤ 1 := by
  induction n with
  | zero => simp [sampleFactor_zero]
  | succ n ih =>
    have h0 := w.nonneg n
    have h1 := w.le_one n
    rw [sampleFactor_succ]
    exact ⟨add_nonneg (mul_nonneg (sq_nonneg _) ih.1) (sq_nonneg _), by
      nlinarith [mul_le_mul_of_nonneg_left ih.2 (sq_nonneg (1 - w n)),
        mul_nonneg h0 (sub_nonneg.2 h1)]⟩

 
noncomputable def biasFactor (w : StepWeights) (n : ℕ) : ℝ := ∏ i ∈ range n, (1 - w i)

theorem biasFactor_succ (w : StepWeights) (n : ℕ) :
    w.biasFactor (n + 1) = (1 - w n) * w.biasFactor n := by
  rw [biasFactor, prod_range_succ, mul_comm]
  rfl

theorem biasFactor_mem (w : StepWeights) (n : ℕ) : 0 ≤ w.biasFactor n ∧ w.biasFactor n ≤ 1 :=
  ⟨prod_nonneg fun i _ => sub_nonneg.2 (w.le_one i),
    prod_le_one₀ (fun i _ => sub_nonneg.2 (w.le_one i)) fun i _ => sub_le_self _ (w.nonneg i)⟩

universe u

variable {E : Type u} [MeasurableSpace E] (w : StepWeights) (Q₀ : Measure E)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H}

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
 
theorem integrable_opinion (hΦ : StronglyMeasurable Φ) (h0 : Integrable Φ Q₀) :
    ∀ n (x : Fin n → E), Integrable Φ (w.opinion Q₀ n x)
  | 0, _ => h0
  | n + 1, x => by
    rw [← Fin.snoc_init_self (α := fun _ => E) x, opinion_snoc]
    exact integrable_mixDirac hΦ (integrable_opinion hΦ h0 n _) _

 
noncomputable def sampleMean (Φ : E → H) (n : ℕ) (ω : ℕ → E) : H :=
  ∫ z, Φ z ∂(w.opinion Q₀ n (samplePrefix n ω))

omit [CompleteSpace H] in
theorem sampleMean_zero (ω : ℕ → E) : w.sampleMean Q₀ Φ 0 ω = ∫ z, Φ z ∂Q₀ := by
  rw [sampleMean, opinion_zero]

 
theorem sampleMean_succ (hΦ : StronglyMeasurable Φ) (h0 : Integrable Φ Q₀) (n : ℕ) (ω : ℕ → E) :
    w.sampleMean Q₀ Φ (n + 1) ω =
      (1 - w n) • w.sampleMean Q₀ Φ n ω + w n • Φ (ω n) := by
  rw [sampleMean, samplePrefix_succ, opinion_snoc, integral_mixDirac (w.nonneg n) (w.le_one n) hΦ
    (w.integrable_opinion Q₀ hΦ h0 n _), sampleMean]

variable (P : Measure E) [IsProbabilityMeasure P]

omit [CompleteSpace H] [InnerProductSpace ℝ H] in
theorem memLp_next (hi : MemLp Φ 2 P) (n : ℕ) :
    MemLp (fun ω : ℕ → E => Φ (ω n)) 2 (Measure.infinitePi fun _ : ℕ => P) :=
  hi.comp_measurePreserving (measurePreserving_eval_infinitePi (fun _ : ℕ => P) n)

theorem memLp_sampleMean (hΦ : StronglyMeasurable Φ) (h0 : Integrable Φ Q₀) (hi : MemLp Φ 2 P)
    (n : ℕ) : MemLp (w.sampleMean Q₀ Φ n) 2 (Measure.infinitePi fun _ : ℕ => P) := by
  induction n with
  | zero =>
    have h : w.sampleMean Q₀ Φ 0 = fun _ => ∫ z, Φ z ∂Q₀ := funext (w.sampleMean_zero Q₀)
    rw [h]
    exact memLp_const _
  | succ n ih =>
    have h : w.sampleMean Q₀ Φ (n + 1) = fun ω =>
        (1 - w n) • w.sampleMean Q₀ Φ n ω + w n • Φ (ω n) :=
      funext (w.sampleMean_succ Q₀ hΦ h0 n)
    rw [h]
    exact (ih.const_smul _).add ((memLp_next P hi n).const_smul _)

omit [CompleteSpace H] in
theorem integral_next_feature (hi : MemLp Φ 2 P) (n : ℕ) :
    ∫ ω, Φ (ω n) ∂(Measure.infinitePi fun _ : ℕ => P) = ∫ y, Φ y ∂P :=
  Agreement.Probability.integral_comp_eval_infinitePi hi.aestronglyMeasurable

 
theorem integral_sampleMean (hΦ : StronglyMeasurable Φ) (h0 : Integrable Φ Q₀)
    (hi : MemLp Φ 2 P) (n : ℕ) :
    ∫ ω, w.sampleMean Q₀ Φ n ω ∂(Measure.infinitePi fun _ : ℕ => P) =
      ∫ y, Φ y ∂P + w.biasFactor n • (∫ z, Φ z ∂Q₀ - ∫ y, Φ y ∂P) := by
  induction n with
  | zero => simp [sampleMean_zero, biasFactor]
  | succ n ih =>
    have h1 : Integrable (fun ω => (1 - w n) • w.sampleMean Q₀ Φ n ω)
        (Measure.infinitePi fun _ : ℕ => P) :=
      ((w.memLp_sampleMean Q₀ P hΦ h0 hi n).integrable one_le_two).smul _
    have h2 : Integrable (fun ω : ℕ → E => w n • Φ (ω n)) (Measure.infinitePi fun _ : ℕ => P) :=
      ((memLp_next P hi n).integrable one_le_two).smul _
    simp_rw [w.sampleMean_succ Q₀ hΦ h0]
    rw [integral_add h1 h2, integral_smul, integral_smul, ih,
      integral_next_feature P hi, biasFactor_succ]
    module

 
theorem featureVariance_sampleMean (hΦ : StronglyMeasurable Φ) (h0 : Integrable Φ Q₀)
    (hi : MemLp Φ 2 P) (n : ℕ) :
    featureVariance (Measure.infinitePi fun _ : ℕ => P) (w.sampleMean Q₀ Φ n) =
      w.sampleFactor n * featureVariance P Φ := by
  induction n with
  | zero =>
    simp [featureVariance, sampleMean_zero, sampleFactor_zero]
  | succ n ih =>
    have hS (k : ℕ) := w.memLp_sampleMean Q₀ P hΦ h0 hi k
    obtain ⟨m, hm⟩ : ∃ m, m = ∫ ω, w.sampleMean Q₀ Φ n ω ∂(Measure.infinitePi fun _ : ℕ => P) :=
      ⟨_, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p, p = ∫ y, Φ y ∂P := ⟨_, rfl⟩
    have hmean : ∫ ω, w.sampleMean Q₀ Φ (n + 1) ω ∂(Measure.infinitePi fun _ : ℕ => P) =
        (1 - w n) • m + w n • p := by
      rw [integral_sampleMean w Q₀ P hΦ h0 hi, hm, integral_sampleMean w Q₀ P hΦ h0 hi,
        biasFactor_succ, hp]
      module
    have hGm : StronglyMeasurable fun z : (Fin n → E) × E =>
        ‖(1 - w n) • (∫ y, Φ y ∂(w.opinion Q₀ n z.1) - m) + w n • (Φ z.2 - p)‖ ^ 2 :=
      (((((hΦ.integral_kernel (κ := w.opinion Q₀ n)).comp_measurable measurable_fst).sub
        stronglyMeasurable_const).const_smul _).add
          (((hΦ.comp_measurable measurable_snd).sub stronglyMeasurable_const).const_smul _)
            ).norm.pow 2
    have hG (ω : ℕ → E) : ‖w.sampleMean Q₀ Φ (n + 1) ω - ((1 - w n) • m + w n • p)‖ ^ 2 =
        ‖(1 - w n) • (∫ y, Φ y ∂(w.opinion Q₀ n (samplePrefix n ω)) - m) +
          w n • (Φ (ω n) - p)‖ ^ 2 := by
      rw [w.sampleMean_succ Q₀ hΦ h0, sampleMean]
      congr 2
      module
    have hint0 : Integrable (fun ω => ‖w.sampleMean Q₀ Φ (n + 1) ω -
        ((1 - w n) • m + w n • p)‖ ^ 2) (Measure.infinitePi fun _ : ℕ => P) :=
      ((hS (n + 1)).sub (memLp_const _)).norm.integrable_sq
    have hint := hint0.congr (ae_of_all _ hG)
    have hD : MemLp (fun y => Φ y - p) 2 P := hi.sub (memLp_const _)
    have hD0 : ∫ y, (Φ y - p) ∂P = 0 := by
      rw [integral_sub (hi.integrable one_le_two) (integrable_const _), integral_const,
        probReal_univ, one_smul, hp, sub_self]
    have hinner (A : H) : ∫ y, ‖(1 - w n) • A + w n • (Φ y - p)‖ ^ 2 ∂P =
        (1 - w n) ^ 2 * ‖A‖ ^ 2 + w n ^ 2 * featureVariance P Φ := by
      have h1 (y : E) : ‖(1 - w n) • A + w n • (Φ y - p)‖ ^ 2 = (1 - w n) ^ 2 * ‖A‖ ^ 2 +
          (2 * (1 - w n) * w n * ⟪A, Φ y - p⟫ + w n ^ 2 * ‖Φ y - p‖ ^ 2) := by
        rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
          Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
        ring
      have h2 : Integrable (fun y => ⟪A, Φ y - p⟫) P :=
        (hD.integrable one_le_two).const_inner A
      have h2' : Integrable (fun y => 2 * (1 - w n) * w n * ⟪A, Φ y - p⟫) P := h2.const_mul _
      have h3 : Integrable (fun y => w n ^ 2 * ‖Φ y - p‖ ^ 2) P :=
        hD.norm.integrable_sq.const_mul _
      have h4 : Integrable (fun y => 2 * (1 - w n) * w n * ⟪A, Φ y - p⟫ +
          w n ^ 2 * ‖Φ y - p‖ ^ 2) P := h2'.add h3
      simp_rw [h1]
      rw [integral_add (integrable_const _) h4, integral_add h2' h3, integral_const,
        probReal_univ, one_smul, integral_const_mul, integral_const_mul,
        integral_inner (𝕜 := ℝ) (hD.integrable one_le_two), hD0, inner_zero_right, mul_zero,
        zero_add, featureVariance_eq hi, hp]
    rw [featureVariance_eq (hS (n + 1)), hmean]
    simp_rw [hG]
    rw [integral_prefix_next_of_integrable P hGm hint]
    simp_rw [hinner]
    have h3 : Integrable (fun ω => ‖∫ y, Φ y ∂(w.opinion Q₀ n (samplePrefix n ω)) - m‖ ^ 2)
        (Measure.infinitePi fun _ : ℕ => P) :=
      ((hS n).sub (memLp_const m)).norm.integrable_sq
    rw [integral_add (h3.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    have h4 : ∫ ω, ‖∫ y, Φ y ∂(w.opinion Q₀ n (samplePrefix n ω)) - m‖ ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => P) = w.sampleFactor n * featureVariance P Φ := by
      rw [← ih, featureVariance_eq (hS n), ← hm]
      rfl
    rw [h4, sampleFactor_succ]
    ring

 
theorem integral_sampleMean_sub_sq (hΦ : StronglyMeasurable Φ) (h0 : Integrable Φ Q₀)
    (hi : MemLp Φ 2 P) (n : ℕ) :
    ∫ ω, ‖w.sampleMean Q₀ Φ n ω - ∫ y, Φ y ∂P‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) =
      w.biasFactor n ^ 2 * ‖∫ z, Φ z ∂Q₀ - ∫ y, Φ y ∂P‖ ^ 2 +
        w.sampleFactor n * featureVariance P Φ := by
  have hS := w.memLp_sampleMean Q₀ P hΦ h0 hi n
  have h1 := orthogonality_cost (m := ⊥) (U := fun _ => ∫ ω, w.sampleMean Q₀ Φ n ω
    ∂(Measure.infinitePi fun _ : ℕ => P)) bot_le hS (by rw [condExp_bot]) (∫ y, Φ y ∂P)
  rw [← featureVariance_eq hS, featureVariance_sampleMean w Q₀ P hΦ h0 hi, integral_const,
    probReal_univ, one_smul, integral_sampleMean w Q₀ P hΦ h0 hi, add_sub_cancel_left, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs] at h1
  linarith

variable [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

 
theorem featureCovariance_sampleMean (hΦ : StronglyMeasurable Φ) (h0 : Integrable Φ Q₀)
    (hi : MemLp Φ 2 P) (n : ℕ) :
    featureCovariance (Measure.infinitePi fun _ : ℕ => P) (w.sampleMean Q₀ Φ n) =
      w.sampleFactor n • featureCovariance P Φ := by
  have hS := w.memLp_sampleMean Q₀ P hΦ h0 hi n
  have hdiag (u : H) : ⟪featureCovariance (Measure.infinitePi fun _ : ℕ => P)
      (w.sampleMean Q₀ Φ n) u, u⟫ = w.sampleFactor n * ⟪featureCovariance P Φ u, u⟫ := by
    have hs : StronglyMeasurable fun z => ⟪u, Φ z⟫ := stronglyMeasurable_const.inner hΦ
    have h1 := featureVariance_sampleMean w Q₀ P (Φ := fun z => ⟪u, Φ z⟫) hs (h0.const_inner u)
      (hi.const_inner (𝕜 := ℝ) u) n
    have h2 : w.sampleMean Q₀ (fun z => ⟪u, Φ z⟫) n = fun ω => ⟪u, w.sampleMean Q₀ Φ n ω⟫ :=
      funext fun ω => integral_inner (𝕜 := ℝ) (w.integrable_opinion Q₀ hΦ h0 n _) u
    rw [h2] at h1
    exact (featureCovariance_diagonal hS u).trans
      (h1.trans (congrArg (w.sampleFactor n * ·) (featureCovariance_diagonal hi u).symm))
  refine ContinuousLinearMap.ext fun u => ext_inner_right ℝ fun v => ?_
  change _ = ⟪w.sampleFactor n • featureCovariance P Φ u, v⟫
  rw [real_inner_smul_left, real_polarize _ (featureCovariance_positive _ _) u v,
    real_polarize _ (featureCovariance_positive _ Φ) u v, hdiag, hdiag, hdiag]
  ring

end StepWeights

end CovarianceLoss.SpectralCollapse

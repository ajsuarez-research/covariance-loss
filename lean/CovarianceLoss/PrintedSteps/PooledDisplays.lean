import CovarianceLoss.GaussianInterval.PooledResetExample
































namespace CovarianceLoss.GaussianInterval

open MeasureTheory
open scoped ENNReal

 
theorem sq_le_mul_abs_add (y : ℝ) {l : ℝ} (hl : 0 < l) : y ^ 2 ≤ l * |y| + y ^ 4 / l ^ 2 := by
  rcases le_total |y| l with h | h
  · have h1 := mul_le_mul_of_nonneg_right h (abs_nonneg y)
    have h2 : 0 ≤ y ^ 4 / l ^ 2 := by positivity
    rw [← sq, sq_abs] at h1
    linarith
  · have h1 : l ^ 2 ≤ y ^ 2 := by
      rw [← sq_abs y]
      exact pow_le_pow_left₀ hl.le h 2
    have h2 : y ^ 2 ≤ y ^ 4 / l ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg y)]
    have h3 : 0 ≤ l * |y| := by positivity
    linarith

section Coupling

variable (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]




noncomputable def maxMinCoupling : Measure (ℝ × ℝ) :=
  (2⁻¹ : ℝ≥0∞) • ((μ.prod μ).prod (ν.prod ν)).map (fun w => (max w.1.1 w.1.2, max w.2.1 w.2.2)) +
    (2⁻¹ : ℝ≥0∞) • ((μ.prod μ).prod (ν.prod ν)).map
      (fun w => (min w.1.1 w.1.2, min w.2.1 w.2.2))

theorem maxMinCoupling_marginals :
    (maxMinCoupling μ ν).map Prod.fst = μ ∧ (maxMinCoupling μ ν).map Prod.snd = ν := by
  have hF : Measurable fun w : (ℝ × ℝ) × ℝ × ℝ => (max w.1.1 w.1.2, max w.2.1 w.2.2) := by fun_prop
  have hG : Measurable fun w : (ℝ × ℝ) × ℝ × ℝ => (min w.1.1 w.1.2, min w.2.1 w.2.2) := by fun_prop
  have h1 {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
      ((μ.prod μ).prod (ν.prod ν)).map (fun w => g w.1) = (μ.prod μ).map g := by
    rw [← Function.comp_def g, ← Measure.map_map hg measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul]
  have h2 {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
      ((μ.prod μ).prod (ν.prod ν)).map (fun w => g w.2) = (ν.prod ν).map g := by
    rw [← Function.comp_def g, ← Measure.map_map hg measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul]
  have hM : Measurable fun p : ℝ × ℝ => max p.1 p.2 := measurable_fst.max measurable_snd
  have hm : Measurable fun p : ℝ × ℝ => min p.1 p.2 := measurable_fst.min measurable_snd
  constructor
  · rw [maxMinCoupling, Measure.map_add _ _ measurable_fst,
      Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_map measurable_fst hF, Measure.map_map measurable_fst hG]
    refine Eq.trans ?_ (half_max_add_half_min μ)
    rw [← h1 hM, ← h1 hm]
    rfl
  · rw [maxMinCoupling, Measure.map_add _ _ measurable_snd,
      Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_map measurable_snd hF, Measure.map_map measurable_snd hG]
    refine Eq.trans ?_ (half_max_add_half_min ν)
    rw [← h2 hM, ← h2 hm]
    rfl



theorem integral_mul_maxMinCoupling (hμ : Integrable id μ) (hν : Integrable id ν) :
    Integrable (fun z : ℝ × ℝ => z.1 * z.2) (maxMinCoupling μ ν) ∧
      ∫ z, z.1 * z.2 ∂(maxMinCoupling μ ν) = (∫ u, u ∂μ) * (∫ v, v ∂ν) +
        1 / 4 * ((∫ p, |p.1 - p.2| ∂(μ.prod μ)) * ∫ p, |p.1 - p.2| ∂(ν.prod ν)) := by
  have hF : Measurable fun w : (ℝ × ℝ) × ℝ × ℝ => (max w.1.1 w.1.2, max w.2.1 w.2.2) := by fun_prop
  have hG : Measurable fun w : (ℝ × ℝ) × ℝ × ℝ => (min w.1.1 w.1.2, min w.2.1 w.2.2) := by fun_prop
  have hc : Measurable fun z : ℝ × ℝ => z.1 * z.2 := by fun_prop
  have hs {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (h : Integrable id ρ) :
      Integrable (fun p : ℝ × ℝ => p.1) (ρ.prod ρ) ∧ Integrable (fun p : ℝ × ℝ => p.2) (ρ.prod ρ) ∧
        ∫ p, p.1 ∂(ρ.prod ρ) = ∫ u, u ∂ρ ∧ ∫ p, p.2 ∂(ρ.prod ρ) = ∫ u, u ∂ρ := by
    refine ⟨h.comp_fst ρ, h.comp_snd ρ, ?_, ?_⟩
    · rw [integral_fun_fst (fun u : ℝ => u), probReal_univ, one_smul]
    · rw [integral_fun_snd (fun u : ℝ => u), probReal_univ, one_smul]
  obtain ⟨a1, a2, a3, a4⟩ := hs hμ
  obtain ⟨b1, b2, b3, b4⟩ := hs hν
  have iM : Integrable (fun w : (ℝ × ℝ) × ℝ × ℝ => max w.1.1 w.1.2 * max w.2.1 w.2.2)
      ((μ.prod μ).prod (ν.prod ν)) := (a1.sup a2).mul_prod (b1.sup b2)
  have im : Integrable (fun w : (ℝ × ℝ) × ℝ × ℝ => min w.1.1 w.1.2 * min w.2.1 w.2.2)
      ((μ.prod μ).prod (ν.prod ν)) := (a1.inf a2).mul_prod (b1.inf b2)
  have hF' := (integrable_map_measure (g := fun z : ℝ × ℝ => z.1 * z.2)
    (μ := (μ.prod μ).prod (ν.prod ν)) hc.aestronglyMeasurable hF.aemeasurable).2 iM
  have hG' := (integrable_map_measure (g := fun z : ℝ × ℝ => z.1 * z.2)
    (μ := (μ.prod μ).prod (ν.prod ν)) hc.aestronglyMeasurable hG.aemeasurable).2 im
  have h2 : (2⁻¹ : ℝ≥0∞) ≠ ∞ := ENNReal.inv_ne_top.2 two_ne_zero
  refine ⟨(hF'.smul_measure h2).add_measure (hG'.smul_measure h2), ?_⟩
  have key (p q : ℝ × ℝ) : max p.1 p.2 * max q.1 q.2 + min p.1 p.2 * min q.1 q.2 =
      1 / 2 * ((p.1 + p.2) * (q.1 + q.2)) + 1 / 2 * (|p.1 - p.2| * |q.1 - q.2|) := by
    rcases le_total p.1 p.2 with h5 | h5 <;> rcases le_total q.1 q.2 with h6 | h6
    · rw [max_eq_right h5, max_eq_right h6, min_eq_left h5, min_eq_left h6,
        abs_of_nonpos (sub_nonpos.2 h5), abs_of_nonpos (sub_nonpos.2 h6)]
      ring
    · rw [max_eq_right h5, max_eq_left h6, min_eq_left h5, min_eq_right h6,
        abs_of_nonpos (sub_nonpos.2 h5), abs_of_nonneg (sub_nonneg.2 h6)]
      ring
    · rw [max_eq_left h5, max_eq_right h6, min_eq_right h5, min_eq_left h6,
        abs_of_nonneg (sub_nonneg.2 h5), abs_of_nonpos (sub_nonpos.2 h6)]
      ring
    · rw [max_eq_left h5, max_eq_left h6, min_eq_right h5, min_eq_right h6,
        abs_of_nonneg (sub_nonneg.2 h5), abs_of_nonneg (sub_nonneg.2 h6)]
      ring
  have i1 : Integrable (fun w : (ℝ × ℝ) × ℝ × ℝ =>
      1 / 2 * ((w.1.1 + w.1.2) * (w.2.1 + w.2.2))) ((μ.prod μ).prod (ν.prod ν)) :=
    ((a1.add a2).mul_prod (b1.add b2)).const_mul _
  have i2 : Integrable (fun w : (ℝ × ℝ) × ℝ × ℝ =>
      1 / 2 * (|w.1.1 - w.1.2| * |w.2.1 - w.2.2|)) ((μ.prod μ).prod (ν.prod ν)) :=
    ((a1.sub a2).abs.mul_prod (b1.sub b2).abs).const_mul _
  rw [maxMinCoupling, integral_add_measure (hF'.smul_measure h2) (hG'.smul_measure h2),
    integral_smul_measure, integral_smul_measure, integral_map hF.aemeasurable
      hc.aestronglyMeasurable, integral_map hG.aemeasurable hc.aestronglyMeasurable, ← smul_add,
    ← integral_add iM im]
  simp only [key]
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_prod_mul (fun p : ℝ × ℝ => p.1 + p.2) (fun q : ℝ × ℝ => q.1 + q.2),
    integral_prod_mul (fun p : ℝ × ℝ => |p.1 - p.2|) (fun q : ℝ × ℝ => |q.1 - q.2|),
    integral_add a1 a2, integral_add b1 b2, a3, a4, b3, b4, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul]
  ring

end Coupling

end CovarianceLoss.GaussianInterval

namespace CovarianceLoss.GaussianInterval.HarmonicRule

open MeasureTheory ProbabilityTheory Filter Topology Finset
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.TransportRegion CovarianceLoss.PrintedSteps
open CovarianceLoss.TraceClass (pathMeanOf)
open scoped ENNReal RealInnerProductSpace

universe u v

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

section Path

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (T : HarmonicRule E a) {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] {Φ : E → H} {B : ℝ} {n : ℕ} (k : ℕ)
  (x : Fin n → E)

omit [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] in
theorem stronglyMeasurable_pathMeanOf (hΦ : StronglyMeasurable Φ) :
    StronglyMeasurable (pathMeanOf T n x Φ k) :=
  (hΦ.integral_kernel (κ := T.future n k)).comp_measurable (measurable_withStart x k)

omit [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] in
 
theorem integral_pathMeanOf (hΦ : StronglyMeasurable Φ) {g : H → ℝ} (hg : Continuous g) :
    ∫ y, g (pathMeanOf T n x Φ k y) ∂(continuation (T.future n) x) =
      ∫ z, g (∫ e, Φ e ∂(T.opinion (n + k) z)) ∂(historyLaw T n k x) := by
  have h1 : StronglyMeasurable fun z : Fin (n + k) → E => g (∫ e, Φ e ∂(T.opinion (n + k) z)) :=
    hg.comp_stronglyMeasurable (hΦ.integral_kernel (κ := T.opinion (n + k)))
  rw [historyLaw, integral_map (measurable_joinedHistory x k).aemeasurable h1.aestronglyMeasurable]
  rfl



theorem integral_pair_restart (hΦ : StronglyMeasurable Φ) {G : H × H → ℝ}
    (hG : StronglyMeasurable G) (hi : Integrable (fun y =>
      G (pathMeanOf T n x Φ k y, T.terminalFeature Φ n x y)) (continuation (T.future n) x)) :
    ∫ y, G (pathMeanOf T n x Φ k y, T.terminalFeature Φ n x y) ∂(continuation (T.future n) x) =
      ∫ z, ∫ y, G (∫ e, Φ e ∂(T.opinion (n + k) z), T.terminalFeature Φ (n + k) z y)
        ∂(continuation (T.future (n + k)) z) ∂(historyLaw T n k x) := by
  let F : (ℕ → E) → ℝ := fun w =>
    G (∫ e, Φ e ∂(T.opinion (n + k) (samplePrefix (n + k) w)), T.pathFeature Φ w)
  have hF : StronglyMeasurable F := hG.comp_measurable
    (((hΦ.integral_kernel (κ := T.opinion (n + k))).measurable.comp
      (measurable_samplePrefix (n + k))).prodMk (T.stronglyMeasurable_pathFeature hΦ).measurable)
  have hm {N : ℕ} (z : Fin N → E) : Measurable (joinedPath z) :=
    (measurable_joinedPath N).comp measurable_prodMk_left
  have h1 : (fun y => F (joinedPath x y)) = fun y =>
      G (pathMeanOf T n x Φ k y, T.terminalFeature Φ n x y) := funext fun y => by
    simp only [F, prefix_joinedPath, T.terminalFeature_eq_pathFeature]
    rfl
  have h2 (z : Fin (n + k) → E) (y : ℕ → E) : F (joinedPath z y) =
      G (∫ e, Φ e ∂(T.opinion (n + k) z), T.terminalFeature Φ (n + k) z y) := by
    simp only [F, prefix_start, T.terminalFeature_eq_pathFeature]
  have h3 : historyLaw T n k x = (T.specifiedContinuation n x).map (samplePrefix (n + k)) := by
    rw [T.specifiedContinuation_apply, Measure.map_map (measurable_samplePrefix _) (hm x),
      historyLaw]
    exact congrArg (Measure.map · _) (funext fun y => (prefix_joinedPath n k x y).symm)
  have h4 : T.specifiedContinuation (n + k) ∘ₘ historyLaw T n k x =
      T.specifiedContinuation n x := by
    rw [h3]
    exact T.restart_mixture (Nat.le_add_right n k) x
  have h5 : Integrable F (T.specifiedContinuation (n + k) ∘ₘ historyLaw T n k x) := by
    rw [h4, T.specifiedContinuation_apply,
      integrable_map_measure hF.aestronglyMeasurable (hm x).aemeasurable]
    exact hi.congr (ae_of_all _ fun y => (congrFun h1 y).symm)
  have h6 : ∫ y, G (pathMeanOf T n x Φ k y, T.terminalFeature Φ n x y)
      ∂(continuation (T.future n) x) = ∫ w, F w ∂(T.specifiedContinuation n x) := by
    rw [T.specifiedContinuation_apply, integral_map (hm x).aemeasurable hF.aestronglyMeasurable, h1]
  rw [h6, ← h4]
  rw [Measure.comp_eq_comp_const_apply] at h5 ⊢
  rw [Kernel.integral_comp h5, Kernel.const_apply]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [T.specifiedContinuation_apply, integral_map (hm z).aemeasurable hF.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ (h2 z))

variable [SecondCountableTopology H]

 
theorem terminal_fourth_le_second_add (ha : 0 < a) (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    (hn : 0 < n) :
    ∫ y, ‖T.terminalFeature Φ n x y - ∫ e, Φ e ∂(T.opinion n x)‖ ^ 4
        ∂(continuation (T.future n) x) ≤
      44 * B ^ 2 / (a + n) * ∫ y, ‖T.terminalFeature Φ n x y - ∫ e, Φ e ∂(T.opinion n x)‖ ^ 2
        ∂(continuation (T.future n) x) := by
  have hi : MemLp Φ 2 (T.opinion n x) := MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)
  have hb' (p : Measure E) [IsProbabilityMeasure p] : ‖∫ y, Φ y ∂p‖ ≤ B := by
    simpa using norm_integral_le_of_norm_le_const (ae_of_all p hb)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hm, -, -⟩ := T.jointLaw_bounded_increments ha n x hΦ hb
  obtain ⟨-, ht, -⟩ := T.jointLaw_hilbert ha n x hΦ hi
  have hC (k : ℕ) : ∀ᵐ ω ∂T.jointLaw ha n x, ‖√(n : ℝ) •
      ((∫ y, Φ y ∂forecasts n (T.future n) (n + k) ω) - ∫ y, Φ y ∂(T.opinion n x))‖ ≤
        √(n : ℝ) * (B + B) := by
    refine ae_of_all _ fun ω => ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hb' _) (hb' _)))
      (Real.sqrt_nonneg _)
  have h1 := hm.limit_fourth_le_second
    (HarmonicPath.sum_mean_bound_le (B := B * √(n : ℝ)) (by positivity : 0 < a + n)) hC
    (T := fun ω => √(n : ℝ) • (T.terminalFeature Φ n x (observations ω) -
      ∫ y, Φ y ∂(T.opinion n x))) (by
        filter_upwards [ht, T.terminalFeature_eq_joint ha n x hΦ hi] with ω h2 h3
        have h4 : T.terminalFeature Φ n x (observations ω) = _ := h3
        rw [h4]
        exact (h2.sub_const _).const_smul _)
  have h2 (p : ℕ) : ∫ y, ‖T.terminalFeature Φ n x y - ∫ e, Φ e ∂(T.opinion n x)‖ ^ p
      ∂(continuation (T.future n) x) = ∫ ω, ‖T.terminalFeature Φ n x (observations ω) -
        ∫ e, Φ e ∂(T.opinion n x)‖ ^ p ∂(T.jointLaw ha n x) := by
    have h5 : StronglyMeasurable fun y => ‖T.terminalFeature Φ n x y -
        ∫ e, Φ e ∂(T.opinion n x)‖ ^ p :=
      ((T.stronglyMeasurable_terminalFeature hΦ n x).sub stronglyMeasurable_const).norm.pow p
    rw [← T.jointLaw_observations ha n x,
      integral_map measurable_observations.aemeasurable h5.aestronglyMeasurable]
  have h3 : √(n : ℝ) ^ 4 = (n : ℝ) ^ 2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hn'.le]
  simp only [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), h3,
    Real.sq_sqrt hn'.le, integral_const_mul] at h1
  rw [h2 4, h2 2]
  refine le_of_mul_le_mul_left ?_ (pow_pos hn' 2)
  refine h1.trans (le_of_eq ?_)
  field_simp
  ring

section Bounded

variable (ha : 0 < a) (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)

omit [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] in
include hb in
theorem norm_pathMeanOf_le (y : ℕ → E) : ‖pathMeanOf T n x Φ k y‖ ≤ B := by
  have h1 := norm_integral_le_of_norm_le_const (μ := T.future n k (withStart x k y))
    (ae_of_all _ hb)
  rwa [probReal_univ, mul_one] at h1

include ha hΦ hb

 
theorem integrable_distances (c : H) (p : ℕ) :
    Integrable (fun y => ‖T.terminalFeature Φ n x y - pathMeanOf T n x Φ k y‖ ^ p)
        (continuation (T.future n) x) ∧
      Integrable (fun y => ‖T.terminalFeature Φ n x y - c‖ ^ p) (continuation (T.future n) x) ∧
      Integrable (fun y => ‖pathMeanOf T n x Φ k y - c‖ ^ p) (continuation (T.future n) x) := by
  have hT := T.stronglyMeasurable_terminalFeature hΦ n x
  have hX := T.stronglyMeasurable_pathMeanOf k x hΦ
  have hTb := T.ae_norm_terminalFeature_le ha hΦ hb n x
  have hXb := T.norm_pathMeanOf_le k x hb
  refine ⟨Integrable.of_bound ((hT.sub hX).norm.pow p).aestronglyMeasurable ((B + B) ^ p) ?_,
    Integrable.of_bound ((hT.sub stronglyMeasurable_const).norm.pow p).aestronglyMeasurable
      ((B + ‖c‖) ^ p) ?_,
    Integrable.of_bound ((hX.sub stronglyMeasurable_const).norm.pow p).aestronglyMeasurable
      ((B + ‖c‖) ^ p) (ae_of_all _ fun y => ?_)⟩
  · filter_upwards [hTb] with y hy
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add hy (hXb y))) p
  · filter_upwards [hTb] with y hy
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add_left hy _)) p
  · rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add_left (hXb y) _)) p



theorem integral_terminal_sub_sq_eq (c : H) :
    ∫ y, ‖T.terminalFeature Φ n x y - c‖ ^ 2 ∂(continuation (T.future n) x) =
      ∫ y, ‖T.terminalFeature Φ n x y - pathMeanOf T n x Φ k y‖ ^ 2
          ∂(continuation (T.future n) x) +
        ∫ y, ‖pathMeanOf T n x Φ k y - c‖ ^ 2 ∂(continuation (T.future n) x) := by
  obtain ⟨i1, i2, i3⟩ := T.integrable_distances k x ha hΦ hb c 2
  have i21 : Integrable (fun y => ‖T.terminalFeature Φ n x y - c‖ ^ 2 -
      ‖T.terminalFeature Φ n x y - pathMeanOf T n x Φ k y‖ ^ 2) (continuation (T.future n) x) :=
    i2.sub i1
  have h1 : ∫ y, (‖T.terminalFeature Φ n x y - c‖ ^ 2 -
      ‖T.terminalFeature Φ n x y - pathMeanOf T n x Φ k y‖ ^ 2 -
        ‖pathMeanOf T n x Φ k y - c‖ ^ 2) ∂(continuation (T.future n) x) = 0 := by
    have hG : StronglyMeasurable fun q : H × H =>
        ‖q.2 - c‖ ^ 2 - ‖q.2 - q.1‖ ^ 2 - ‖q.1 - c‖ ^ 2 := by fun_prop
    rw [T.integral_pair_restart k x hΦ hG (i21.sub i3)]
    refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
    set p := ∫ e, Φ e ∂(T.opinion (n + k) z)
    have hi : MemLp Φ 2 (T.opinion (n + k) z) :=
      MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)
    have h2 : Integrable (T.terminalFeature Φ (n + k) z) (continuation (T.future (n + k)) z) :=
      (TraceClass.memLp_terminalFeature T ha (n + k) z hΦ hi).integrable one_le_two
    have h3 (u : H) : ‖u - c‖ ^ 2 - ‖u - p‖ ^ 2 - ‖p - c‖ ^ 2 = 2 * ⟪p - c, u - p⟫ := by
      have h4 := norm_add_sq_real (u - p) (p - c)
      rw [sub_add_sub_cancel, real_inner_comm] at h4
      linarith
    refine (integral_congr_ae (ae_of_all _ fun y => h3 (T.terminalFeature Φ (n + k) z y))).trans ?_
    have h4 : Integrable (fun y => T.terminalFeature Φ (n + k) z y - p)
        (continuation (T.future (n + k)) z) := h2.sub (integrable_const p)
    rw [Pi.zero_apply, integral_const_mul, integral_inner h4,
      integral_sub h2 (integrable_const p),
      TraceClass.integral_terminalFeature T ha (n + k) z hΦ hi, integral_const,
      probReal_univ, one_smul, sub_self, inner_zero_right, mul_zero]
  rw [integral_sub i21 i3, integral_sub i2 i1] at h1
  linarith



theorem integral_terminal_sub_pathMean_fourth_le (hN : 0 < n + k) :
    ∫ y, ‖T.terminalFeature Φ n x y - pathMeanOf T n x Φ k y‖ ^ 4
        ∂(continuation (T.future n) x) ≤
      44 * B ^ 2 / (a + (n + k : ℕ)) *
        ∫ y, ‖T.terminalFeature Φ n x y - pathMeanOf T n x Φ k y‖ ^ 2
          ∂(continuation (T.future n) x) := by
  have i4 := (T.integrable_distances k x ha hΦ hb 0 4).1
  have i2 := (T.integrable_distances k x ha hΦ hb 0 2).1
  have h1 : 0 ≤ ∫ y, (44 * B ^ 2 / (a + (n + k : ℕ)) *
      ‖T.terminalFeature Φ n x y - pathMeanOf T n x Φ k y‖ ^ 2 -
        ‖T.terminalFeature Φ n x y - pathMeanOf T n x Φ k y‖ ^ 4)
          ∂(continuation (T.future n) x) := by
    have hG : StronglyMeasurable fun q : H × H =>
        44 * B ^ 2 / (a + (n + k : ℕ)) * ‖q.2 - q.1‖ ^ 2 - ‖q.2 - q.1‖ ^ 4 := by fun_prop
    rw [T.integral_pair_restart k x hΦ hG ((i2.const_mul _).sub i4)]
    refine integral_nonneg fun z => ?_
    obtain ⟨-, j2, -⟩ := T.integrable_distances 0 z ha hΦ hb (∫ e, Φ e ∂(T.opinion (n + k) z)) 2
    obtain ⟨-, j4, -⟩ := T.integrable_distances 0 z ha hΦ hb (∫ e, Φ e ∂(T.opinion (n + k) z)) 4
    simp only [Pi.zero_apply]
    rw [integral_sub (j2.const_mul _) j4, integral_const_mul]
    exact sub_nonneg.2 (T.terminal_fourth_le_second_add z ha hΦ hb hN)
  rw [integral_sub (i2.const_mul _) i4, integral_const_mul] at h1
  exact sub_nonneg.1 h1



theorem integral_norm_terminal_sub_pathMean_le (c : H) :
    ∫ y, ‖pathMeanOf T n x Φ k y - c‖ ∂(continuation (T.future n) x) ≤
        ∫ y, ‖T.terminalFeature Φ n x y - c‖ ∂(continuation (T.future n) x) ∧
      ∫ y, ‖T.terminalFeature Φ n x y - pathMeanOf T n x Φ k y‖ ∂(continuation (T.future n) x) ≤
        2 * ∫ y, ‖T.terminalFeature Φ n x y - c‖ ∂(continuation (T.future n) x) := by
  obtain ⟨i1, i2, i3⟩ := T.integrable_distances k x ha hΦ hb c 1
  simp only [pow_one] at i1 i2 i3
  have h1 : 0 ≤ ∫ y, (‖T.terminalFeature Φ n x y - c‖ - ‖pathMeanOf T n x Φ k y - c‖)
      ∂(continuation (T.future n) x) := by
    have hG : StronglyMeasurable fun q : H × H => ‖q.2 - c‖ - ‖q.1 - c‖ := by fun_prop
    rw [T.integral_pair_restart k x hΦ hG (i2.sub i3)]
    refine integral_nonneg fun z => ?_
    have hi : MemLp Φ 2 (T.opinion (n + k) z) :=
      MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)
    have h2 : Integrable (T.terminalFeature Φ (n + k) z) (continuation (T.future (n + k)) z) :=
      (TraceClass.memLp_terminalFeature T ha (n + k) z hΦ hi).integrable one_le_two
    have h3 : Integrable (fun y => ‖T.terminalFeature Φ (n + k) z y - c‖)
        (continuation (T.future (n + k)) z) := (h2.sub (integrable_const c)).norm
    simp only [Pi.zero_apply]
    rw [integral_sub h3 (integrable_const _), integral_const, probReal_univ, one_smul]
    refine sub_nonneg.2 (le_trans (le_of_eq ?_) (norm_integral_le_integral_norm _))
    rw [integral_sub h2 (integrable_const c),
      TraceClass.integral_terminalFeature T ha (n + k) z hΦ hi, integral_const, probReal_univ,
      one_smul]
  rw [integral_sub i2 i3] at h1
  refine ⟨sub_nonneg.1 h1, ?_⟩
  have h2 : ∫ y, ‖T.terminalFeature Φ n x y - pathMeanOf T n x Φ k y‖
      ∂(continuation (T.future n) x) ≤ ∫ y, (‖T.terminalFeature Φ n x y - c‖ +
        ‖pathMeanOf T n x Φ k y - c‖) ∂(continuation (T.future n) x) := by
    refine integral_mono i1 (i2.add i3) fun y => ?_
    have h3 := norm_sub_le (T.terminalFeature Φ n x y - c) (pathMeanOf T n x Φ k y - c)
    rwa [sub_sub_sub_cancel_right] at h3
  rw [integral_add i2 i3] at h2
  linarith



theorem integral_terminal_sub_pathMean_sq_le (hB : 0 < B) (hN : 0 < n + k) (c : H) :
    ∫ y, ‖T.terminalFeature Φ n x y - pathMeanOf T n x Φ k y‖ ^ 2
        ∂(continuation (T.future n) x) ≤
      2 * √(88 * B ^ 2 / (a + (n + k : ℕ))) *
        ∫ y, ‖T.terminalFeature Φ n x y - pathMeanOf T n x Φ k y‖ ∂(continuation (T.future n) x) ∧
    2 * √(88 * B ^ 2 / (a + (n + k : ℕ))) *
        ∫ y, ‖T.terminalFeature Φ n x y - pathMeanOf T n x Φ k y‖ ∂(continuation (T.future n) x) ≤
      4 * √(88 * B ^ 2 / (a + (n + k : ℕ))) *
        ∫ y, ‖T.terminalFeature Φ n x y - c‖ ∂(continuation (T.future n) x) := by
  have hs : (0 : ℝ) < a + (n + k : ℕ) := by positivity
  have hY := (T.stronglyMeasurable_terminalFeature hΦ n x).sub
    (T.stronglyMeasurable_pathMeanOf k x hΦ)
  constructor
  · refine second_moment_le_first (κ := 44 * B ^ 2 / (a + (n + k : ℕ))) ?_ (by positivity) ?_
      (T.integral_terminal_sub_pathMean_fourth_le k x ha hΦ hb hN)
    · refine MemLp.of_bound hY.aestronglyMeasurable (B + B) ?_
      filter_upwards [T.ae_norm_terminalFeature_le ha hΦ hb n x] with y hy
      exact (norm_sub_le _ _).trans (add_le_add hy (T.norm_pathMeanOf_le k x hb y))
    · rw [Real.sq_sqrt (by positivity)]
      exact le_of_eq (by ring)
  · have h1 := mul_le_mul_of_nonneg_left (T.integral_norm_terminal_sub_pathMean_le k x ha hΦ hb c).2
      (by positivity : 0 ≤ 2 * √(88 * B ^ 2 / (a + (n + k : ℕ))))
    refine h1.trans (le_of_eq (by ring))

end Bounded

end Path

section Transport

variable {E : Type u} [Fintype E] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (T : HarmonicRule E a) (f : E → ℝ) (n k : ℕ) (x : Fin n → E)

 
noncomputable def midpointValue : ℝ :=
  (∫ z, featureVariance (T.opinion (n + k) z) f ∂(historyLaw T n k x)) /
    (4 * (a + (n + k : ℕ) + 1))



noncomputable def displacementMoment (p : ℕ) : ℝ :=
  ∫ z, ‖∫ y, f y ∂(T.opinion (n + k) z) - ∫ y, f y ∂(T.opinion n x)‖ ^ p ∂(historyLaw T n k x)

 
noncomputable def lateMoment : ℝ :=
  ∫ y, ‖T.terminalFeature f n x y - pathMeanOf T n x f k y‖ ^ 2 ∂(continuation (T.future n) x)

 
noncomputable def terminalMoment (p : ℕ) : ℝ :=
  ∫ y, ‖T.terminalFeature f n x y - ∫ y, f y ∂(T.opinion n x)‖ ^ p ∂(continuation (T.future n) x)

variable {T f n k x} (ha : 0 < a)

include ha

omit [Nonempty E] in
theorem midpointValue_nonneg : 0 ≤ T.midpointValue f n k x := by
  obtain ⟨B, hB⟩ := exists_norm_le_of_fintype f
  exact div_nonneg (integral_nonneg fun z => featureVariance_nonneg .of_discrete hB _)
    (by positivity)

 
theorem terminalMoment_two_eq :
    T.terminalMoment f n x 2 = T.lateMoment f n k x + T.displacementMoment f n k x 2 := by
  have hf : StronglyMeasurable f := .of_discrete
  obtain ⟨B, hB⟩ := exists_norm_le_of_fintype f
  refine (T.integral_terminal_sub_sq_eq k x ha hf hB _).trans (congrArg _ ?_)
  exact T.integral_pathMeanOf k x hf (g := fun u => ‖u - ∫ y, f y ∂(T.opinion n x)‖ ^ 2)
    (by fun_prop)

omit ha [Nonempty E] in
theorem integral_terminalFeatureLaw {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ v, g v ∂(terminalFeatureLaw f T n x : Measure ℝ) =
      ∫ y, g (T.terminalFeature f n x y) ∂(continuation (T.future n) x) :=
  integral_map (T.stronglyMeasurable_terminalFeature .of_discrete n x).measurable.aemeasurable
    hg.aestronglyMeasurable

omit ha [Nonempty E] in
 
theorem terminalMoment_eq : ∫ v, |v - ∫ y, f y ∂(T.opinion n x)|
      ∂(terminalFeatureLaw f T n x : Measure ℝ) = T.terminalMoment f n x 1 ∧
    ∫ v, (v - ∫ y, f y ∂(T.opinion n x)) ^ 2 ∂(terminalFeatureLaw f T n x : Measure ℝ) =
      T.terminalMoment f n x 2 := by
  constructor
  · rw [integral_terminalFeatureLaw (by fun_prop)]
    simp only [terminalMoment, Real.norm_eq_abs, pow_one]
  · rw [integral_terminalFeatureLaw (by fun_prop)]
    simp only [terminalMoment, Real.norm_eq_abs, sq_abs]

 
theorem integral_id_terminalFeatureLaw :
    ∫ v, v ∂(terminalFeatureLaw f T n x : Measure ℝ) = ∫ y, f y ∂(T.opinion n x) := by
  rw [integral_terminalFeatureLaw measurable_id']
  exact TraceClass.integral_terminalFeature T ha n x .of_discrete MemLp.of_discrete

theorem memLp_terminalFeatureLaw : MemLp id 2 (terminalFeatureLaw f T n x : Measure ℝ) := by
  obtain ⟨B, hB⟩ := exists_norm_le_of_fintype f
  exact MemLp.of_bound measurable_id.aestronglyMeasurable B
    (ae_norm_le_terminalFeatureLaw f ha T hB n x)



theorem transport_stretch_pooled_le {s w : ℝ} (hs : 0 ≤ s) (hw : 0 ≤ w)
    (h : quadraticTransportSq (pooledMidpointLaw T ha f n k x : Measure ℝ)
      (terminalFeatureLaw f T n x : Measure ℝ) ≤ ENNReal.ofReal w) :
    quadraticTransportSq ((pooledMidpointLaw T ha f n k x : Measure ℝ).map fun u =>
        ∫ y, f y ∂(T.opinion n x) + (1 + s) • (u - ∫ y, f y ∂(T.opinion n x)))
        (terminalFeatureLaw f T n x : Measure ℝ) ≤
      ENNReal.ofReal ((1 + s) * w + s * (T.midpointValue f n k x - T.lateMoment f n k x) +
        s ^ 2 * (T.midpointValue f n k x + T.displacementMoment f n k x 2)) := by
  set m := ∫ y, f y ∂(T.opinion n x) with hm
  have h1 : ∫ u, (u - m) ^ 2 ∂(pooledMidpointLaw T ha f n k x : Measure ℝ) =
      T.midpointValue f n k x + T.displacementMoment f n k x 2 :=
    T.integral_sq_pooledMidpointLaw f ha x m
  have h2 : ∫ v, (v - m) ^ 2 ∂(terminalFeatureLaw f T n x : Measure ℝ) =
      T.lateMoment f n k x + T.displacementMoment f n k x 2 :=
    T.terminalMoment_eq.2.trans (T.terminalMoment_two_eq ha)
  refine (transport_stretch_le (T.memLp_pooledMidpointLaw f ha x) (T.memLp_terminalFeatureLaw ha)
    m hs hw h).trans_eq (congrArg _ ?_)
  rw [h1, h2]
  ring



theorem transport_stretch_pooled_le_of_spread {s : ℝ} (hs : 0 ≤ s)
    (hr : 3 * T.midpointValue f n k x ≤ T.lateMoment f n k x) :
    quadraticTransportSq ((pooledMidpointLaw T ha f n k x : Measure ℝ).map fun u =>
        ∫ y, f y ∂(T.opinion n x) + (1 + s) • (u - ∫ y, f y ∂(T.opinion n x)))
        (terminalFeatureLaw f T n x : Measure ℝ) ≤
      ENNReal.ofReal (T.midpointValue f n k x - s * T.midpointValue f n k x +
        s ^ 2 * (T.midpointValue f n k x + T.displacementMoment f n k x 2)) := by
  have h1 := T.pooled_transport_le ha (n := n) (k := k) x (.of_discrete : StronglyMeasurable f)
    MemLp.of_discrete (R' := T) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  refine (T.transport_stretch_pooled_le ha hs (T.midpointValue_nonneg ha) h1).trans
    (ENNReal.ofReal_le_ofReal ?_)
  nlinarith [mul_le_mul_of_nonneg_left hr hs]

section Gain

variable {B : ℝ} (hB : ∀ y, |f y - ∫ y, f y ∂(T.opinion n x)| ≤ B)

include hB

 
theorem integral_sq_pooled_le : ∫ u, (u - ∫ y, f y ∂(T.opinion n x)) ^ 2
      ∂(pooledMidpointLaw T ha f n k x : Measure ℝ) ≤
    B * ∫ u, |u - ∫ y, f y ∂(T.opinion n x)| ∂(pooledMidpointLaw T ha f n k x : Measure ℝ) := by
  set m := ∫ y, f y ∂(T.opinion n x) with hm
  have hM := (T.memLp_pooledMidpointLaw f ha (n := n) (k := k) x).sub (memLp_const m)
  have i2 : Integrable (fun u : ℝ => (u - m) ^ 2) (pooledMidpointLaw T ha f n k x : Measure ℝ) :=
    hM.integrable_sq
  have i1 : Integrable (fun u : ℝ => |u - m|) (pooledMidpointLaw T ha f n k x : Measure ℝ) :=
    (hM.integrable one_le_two).abs
  have hp (p : Measure E) [IsProbabilityMeasure p] : |∫ y, f y ∂p - m| ≤ B := by
    have h1 := norm_integral_le_of_norm_le_const (μ := p) (f := fun y => f y - m) (ae_of_all _ hB)
    rwa [integral_sub Integrable.of_finite (integrable_const m), integral_const, probReal_univ,
      one_smul, mul_one] at h1
  have i3 : Integrable (fun u : ℝ => B * |u - m| - (u - m) ^ 2)
      (pooledMidpointLaw T ha f n k x : Measure ℝ) := (i1.const_mul B).sub i2
  have h1 : 0 ≤ ∫ u, (B * |u - m| - (u - m) ^ 2)
      ∂(pooledMidpointLaw T ha f n k x : Measure ℝ) := by
    rw [T.integral_pooledMidpointLaw_eq f ha x (by fun_prop) i3]
    refine integral_nonneg fun z => integral_nonneg fun p => ?_
    simp only [Pi.zero_apply]
    set u := (1 / 2 : ℝ) • (∫ y, f y ∂(T.opinion (n + k) z) + ∫ y, f y ∂(p : Measure E)) with hu
    have h2 : |u - m| ≤ B := by
      have h3 : u - m = 1 / 2 * (∫ y, f y ∂(T.opinion (n + k) z) - m) +
          1 / 2 * (∫ y, f y ∂(p : Measure E) - m) := by
        rw [hu, smul_eq_mul]
        ring
      rw [h3]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [hp (T.opinion (n + k) z), hp (p : Measure E)]
    rw [← sq_abs, sq, ← sub_mul]
    exact mul_nonneg (sub_nonneg.2 h2) (abs_nonneg _)
  rw [integral_sub (i1.const_mul B) i2, integral_const_mul] at h1
  exact sub_nonneg.1 h1

 
theorem midpointValue_div_le (hB0 : 0 < B) : T.midpointValue f n k x / B ≤
    ∫ u, |u - ∫ y, f y ∂(T.opinion n x)| ∂(pooledMidpointLaw T ha f n k x : Measure ℝ) := by
  rw [div_le_iff₀' hB0]
  refine le_trans ?_ (T.integral_sq_pooled_le (k := k) ha hB)
  rw [T.integral_sq_pooledMidpointLaw f ha x]
  exact le_add_of_nonneg_right (integral_nonneg fun z => by positivity)



theorem value_mul_le_spreads (hB0 : 0 < B) :
    T.midpointValue f n k x / (4 * B) * T.terminalMoment f n x 1 ≤
      1 / 4 * ((∫ p, |p.1 - p.2| ∂((pooledMidpointLaw T ha f n k x : Measure ℝ).prod
        (pooledMidpointLaw T ha f n k x : Measure ℝ))) *
          ∫ p, |p.1 - p.2| ∂((terminalFeatureLaw f T n x : Measure ℝ).prod
            (terminalFeatureLaw f T n x : Measure ℝ))) := by
  have h1 := (T.midpointValue_div_le (k := k) ha hB hB0).trans (integral_abs_sub_mean_le _
    (T.memLp_pooledMidpointLaw f ha x) (T.integral_id_pooledMidpointLaw f ha x))
  have h2 := integral_abs_sub_mean_le _ (T.memLp_terminalFeatureLaw (f := f) (n := n) (x := x) ha)
    (T.integral_id_terminalFeatureLaw ha)
  rw [T.terminalMoment_eq.1] at h2
  have h3 : 0 ≤ T.terminalMoment f n x 1 := integral_nonneg fun y => by positivity
  have h4 := mul_le_mul h1 h2 h3 ((div_nonneg (T.midpointValue_nonneg ha) hB0.le).trans h1)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 1 / 4))
  field_simp



theorem transport_pooled_le_value_sub (hB0 : 0 < B) :
    quadraticTransportSq (pooledMidpointLaw T ha f n k x : Measure ℝ)
        (terminalFeatureLaw f T n x : Measure ℝ) ≤
      ENNReal.ofReal (T.midpointValue f n k x - (T.midpointValue f n k x / (2 * B) *
        T.terminalMoment f n x 1 - 2 * T.terminalMoment f n x 2)) := by
  refine (quadraticTransportSq_le_of_common_mean _ _ (T.memLp_pooledMidpointLaw f ha x)
    (T.memLp_terminalFeatureLaw ha) (T.integral_id_pooledMidpointLaw f ha x)
      (T.integral_id_terminalFeatureLaw ha)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [T.terminalMoment_eq.1, T.terminalMoment_eq.2, T.integral_sq_pooledMidpointLaw f ha x]
  change T.midpointValue f n k x + T.displacementMoment f n k x 2 + _ - _ ≤ _
  have hA : 0 ≤ T.terminalMoment f n x 1 := integral_nonneg fun y => by positivity
  have h1 := mul_le_mul_of_nonneg_right (T.midpointValue_div_le (k := k) ha hB hB0) hA
  have h2 : T.displacementMoment f n k x 2 ≤ T.terminalMoment f n x 2 :=
    T.pow_displacement_le f ha x _ 2
  have h3 : T.midpointValue f n k x / (2 * B) * T.terminalMoment f n x 1 =
      1 / 2 * (T.midpointValue f n k x / B * T.terminalMoment f n x 1) := by
    field_simp
  linarith



theorem transport_pooled_le_value_sub_displacement (hB0 : 0 < B)
    (hS : T.terminalMoment f n x 2 ≤ T.midpointValue f n k x / (8 * B) * T.terminalMoment f n x 1) :
    quadraticTransportSq (pooledMidpointLaw T ha f n k x : Measure ℝ)
        (terminalFeatureLaw f T n x : Measure ℝ) ≤
      ENNReal.ofReal (T.midpointValue f n k x - T.midpointValue f n k x / (4 * B) *
        T.displacementMoment f n k x 1) := by
  refine (T.transport_pooled_le_value_sub ha hB hB0).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : T.displacementMoment f n k x 1 ≤ T.terminalMoment f n x 1 :=
    T.pow_displacement_le f ha x _ 1
  have h2 := mul_le_mul_of_nonneg_left h1
    (div_nonneg (T.midpointValue_nonneg (f := f) (k := k) (x := x) ha) (by positivity) :
      0 ≤ T.midpointValue f n k x / (4 * B))
  have h3 : T.midpointValue f n k x / (2 * B) * T.terminalMoment f n x 1 -
      2 * (T.midpointValue f n k x / (8 * B) * T.terminalMoment f n x 1) =
        T.midpointValue f n k x / (4 * B) * T.terminalMoment f n x 1 := by
    field_simp
    ring
  linarith

end Gain

end Transport

end CovarianceLoss.GaussianInterval.HarmonicRule

namespace CovarianceLoss.GaussianInterval.BinaryPrefix

open MeasureTheory CovarianceLoss.Intervention CovarianceLoss.PrintedSteps
open CovarianceLoss.GaussianInterval.HarmonicRule



theorem IsBinaryPrefix.displacement_persistence {R : HarmonicRule Bool 1} (h : IsBinaryPrefix R)
    (x : Fin 1 → Bool) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    ∫ z, ‖∫ y, coinValue y ∂((splice R 1 zero_le_one (sub_nonneg.2 h1)
          (sub_le_self 1 h0)).opinion (1 + 1) z) - ∫ y, coinValue y ∂(R.opinion 1 x)‖
        ∂(historyLaw (splice R 1 zero_le_one (sub_nonneg.2 h1) (sub_le_self 1 h0)) 1 1 x) =
      ρ / 6 := by
  rw [displacement_splice coinValue R x zero_le_one (sub_nonneg.2 h1) (sub_le_self 1 h0),
    h.opinion_one, integral_coinValue]
  have h2 (y : Bool) : ‖coinValue y - 1 / 2‖ = 1 / 2 := by cases y <;> norm_num [coinValue]
  simp only [h2, integral_const, probReal_univ, one_smul]
  push_cast
  ring

end CovarianceLoss.GaussianInterval.BinaryPrefix

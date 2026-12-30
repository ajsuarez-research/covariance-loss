import CovarianceLoss.GaussianInterval.PooledMidpoint
import CovarianceLoss.GaussianInterval.SmallMoves















namespace CovarianceLoss.GaussianInterval.HarmonicRule

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.TransportRegion CovarianceLoss.PrintedSteps
open scoped ENNReal NNReal RealInnerProductSpace

universe u

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

variable {E : Type u} [Fintype E] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}

section Dichotomy

variable (T : HarmonicRule E a) (ha : 0 < a) {f : E → ℝ} {n k : ℕ} (x : Fin n → E)

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem exists_mean_lt_of_variance_pos [MeasurableSingletonClass E] (q : Measure E)
    [IsProbabilityMeasure q] (hq : 0 < featureVariance q f) :
    ∃ e, q {e} ≠ 0 ∧ ∫ y, f y ∂q < f e := by
  by_contra h
  push Not at h
  have h1 : ∀ᵐ y ∂q, 0 ≤ ∫ y, f y ∂q - f y :=
    ae_iff_of_countable.2 fun e he => sub_nonneg.2 (h e he)
  have h2 : ∫ y, (∫ y, f y ∂q - f y) ∂q = 0 := by
    rw [integral_sub (integrable_const _) Integrable.of_finite, integral_const, probReal_univ,
      one_smul, sub_self]
  have h3 := (integral_eq_zero_iff_of_nonneg_ae h1 Integrable.of_finite).1 h2
  have h4 : featureVariance q f = 0 := by
    rw [featureVariance_eq MemLp.of_discrete]
    refine integral_eq_zero_of_ae (h3.mono fun y hy => ?_)
    have h5 : ∫ y, f y ∂q - f y = 0 := hy
    have h6 : f y - ∫ y, f y ∂q = 0 := by linarith
    simp only [h6, norm_zero, Pi.zero_apply]
    norm_num
  exact hq.ne' h4

 
theorem frozen_or_copying_of_pooled_equality (hN : 1 ≤ n + k)
    (hq : 0 < featureVariance (T.opinion n x) f)
    (hm : ∀ z, historyLaw T n k x {z} ≠ 0 →
      ∫ y, f y ∂(T.opinion (n + k) z) = ∫ y, f y ∂(T.opinion n x))
    (h : ENNReal.ofReal ((∫ z, featureVariance (T.opinion (n + k) z) f ∂(historyLaw T n k x)) /
        (4 * (a + (n + k : ℕ) + 1))) ≤
      quadraticTransportSq (midpointKernel T ha (n + k) f ∘ₘ historyLaw T n k x)
        ((continuation (T.future n) x).map (T.terminalFeature f n x))) :
    (∀ z, historyLaw T n k x {z} ≠ 0 →
        ∀ᵐ ω ∂T.jointLaw ha (n + k) z, centeredTerminal T ha f (n + k) z ω = 0) ∨
      ∀ z, historyLaw T n k x {z} ≠ 0 →
        ∀ᵐ ω ∂T.jointLaw ha (n + k) z,
          centeredTerminal T ha f (n + k) z ω = centeredInitial T f (n + k) z ω := by
  obtain ⟨B, hB⟩ := exists_norm_le_of_fintype f
  have hf : StronglyMeasurable f := .of_discrete
  have hc := T.lintegral_pooledCoupling ha f n k x
  have hπ : MonotonePairs (T.pooledCoupling ha f n k x).support := by
    refine monotonePairs_support_of_optimal ?_ ?_
    · rw [hc]
      exact ENNReal.ofReal_ne_top
    · rw [hc, map_fst_pooledCoupling, map_snd_pooledCoupling]
      exact h
  have hbranch (z : Fin (n + k) → E) (hz : historyLaw T n k x {z} ≠ 0) :=
    T.frozen_or_dirichlet_of_monotonePairs ha (n + k) z hN hf hB fun p hp p' hp' =>
      hπ p (T.support_branchCoupling_subset ha f n k x hz hp) p'
        (T.support_branchCoupling_subset ha f n k x hz hp')
  obtain ⟨e, he, hme⟩ := exists_mean_lt_of_variance_pos (T.opinion n x) hq
  have hpos (z : Fin (n + k) → E) (hz : historyLaw T n k x {z} ≠ 0) :
      T.opinion (n + k) z {e} ≠ 0 := by
    obtain ⟨y, hy⟩ := ae_iff_of_countable.1 (T.ae_exists_joinedHistory k x) z hz
    have h1 := T.smul_opinion_le ha k x y {e}
    rw [hy, smul_apply, smul_eq_mul] at h1
    have h2 : 0 < (a + n) / (a + n + k) := by positivity
    exact ((ENNReal.mul_pos (ENNReal.ofReal_pos.2 h2).ne' he).trans_le h1).ne'
  by_contra hne
  rw [not_or] at hne
  simp only [not_forall] at hne
  obtain ⟨⟨z₁, hz₁, h₁⟩, z₀, hz₀, h₀⟩ := hne
  have hd := (hbranch z₁ hz₁).resolve_left h₁
  have hfr := (hbranch z₀ hz₀).resolve_right h₀
  set m := ∫ y, f y ∂(T.opinion n x) with hmdef
  have p₀ := T.support_branchCoupling_subset ha f n k x hz₀
    (T.mem_support_branchCoupling_of_frozen ha (n + k) z₀ hf hB hfr (u := f e)
      (uIcc_subset_closure_convexHull (hpos z₀ hz₀) Set.right_mem_uIcc))
  have h2 : (m + f e) / 2 ∈ Set.uIcc (∫ y, f y ∂(T.opinion (n + k) z₁)) (f e) := by
    rw [hm z₁ hz₁]
    exact Set.mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
  have p₁ := T.support_branchCoupling_subset ha f n k x hz₁
    (T.mem_support_branchCoupling_of_dirichlet ha (n + k) z₁ hf hB hd
      (uIcc_subset_closure_convexHull (hpos z₁ hz₁) h2))
  have h3 := hπ _ p₀ _ p₁
  rw [hm z₀ hz₀, hm z₁ hz₁] at h3
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial] at h3
  nlinarith

 
theorem terminal_dichotomy (hN : 1 ≤ n + k) (hq : 0 < featureVariance (T.opinion n x) f)
    (hm : ∀ z, historyLaw T n k x {z} ≠ 0 →
      ∫ y, f y ∂(T.opinion (n + k) z) = ∫ y, f y ∂(T.opinion n x))
    (h : ENNReal.ofReal ((∫ z, featureVariance (T.opinion (n + k) z) f ∂(historyLaw T n k x)) /
        (4 * (a + (n + k : ℕ) + 1))) ≤
      quadraticTransportSq (midpointKernel T ha (n + k) f ∘ₘ historyLaw T n k x)
        ((continuation (T.future n) x).map (T.terminalFeature f n x))) :
    ∫ y, ‖T.terminalFeature f n x y - ∫ e, f e ∂(T.opinion n x)‖
          ∂(continuation (T.future n) x) = 0 ∨
      ∫ y, ‖T.terminalFeature f n x y - ∫ e, f e ∂(T.opinion n x)‖ ^ 2
          ∂(continuation (T.future n) x) =
        (∫ z, featureVariance (T.opinion (n + k) z) f ∂(historyLaw T n k x)) /
          (a + (n + k : ℕ) + 1) := by
  obtain ⟨B, hB⟩ := exists_norm_le_of_fintype f
  have hf : StronglyMeasurable f := .of_discrete
  set m := ∫ e, f e ∂(T.opinion n x) with hmdef
  have hbd (r : ℕ) : Integrable (fun y => ‖T.terminalFeature f n x y - m‖ ^ r)
      (continuation (T.future n) x) := by
    have h1 := (T.stronglyMeasurable_terminalFeature hf n x).sub (stronglyMeasurable_const (b := m))
    refine Integrable.of_bound (h1.norm.pow r).aestronglyMeasurable ((B + ‖m‖) ^ r) ?_
    filter_upwards [T.ae_norm_terminalFeature_le ha hf hB n x] with y hy
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add_left hy _)) r
  have hmove (z : Fin (n + k) → E) (r : ℕ) :
      ∫ y, ‖T.terminalFeature f (n + k) z y - ∫ e, f e ∂(T.opinion (n + k) z)‖ ^ r
          ∂(continuation (T.future (n + k)) z) =
        ∫ ω, ‖centeredTerminal T ha f (n + k) z ω‖ ^ r ∂T.jointLaw ha (n + k) z := by
    have h1 : StronglyMeasurable fun y =>
        ‖T.terminalFeature f (n + k) z y - ∫ e, f e ∂(T.opinion (n + k) z)‖ ^ r :=
      ((T.stronglyMeasurable_terminalFeature hf (n + k) z).sub
        stronglyMeasurable_const).norm.pow r
    rw [← T.jointLaw_observations ha (n + k) z, integral_map measurable_observations.aemeasurable
      h1.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [centeredTerminal_ae_eq T ha (n + k) z hf MemLp.of_discrete] with ω hω
    rw [hω]
  have hc (r : ℕ) : Continuous fun u : ℝ => ‖u - m‖ ^ r := by fun_prop
  have hr (r : ℕ) := T.integral_terminal_restart hf n k x (hc r).stronglyMeasurable (hbd r)
  refine (T.frozen_or_copying_of_pooled_equality ha x hN hq hm h).imp (fun h1 => ?_) fun h1 => ?_
  · have h2 := hr 1
    simp only [pow_one] at h2
    rw [h2]
    refine integral_eq_zero_of_ae (ae_iff_of_countable.2 fun z hz => ?_)
    have h3 := hmove z 1
    simp only [pow_one, hm z hz] at h3
    exact h3.trans
      (integral_eq_zero_of_ae ((h1 z hz).mono fun ω hω => by
        simp only [hω, norm_zero, Pi.zero_apply]))
  · rw [hr 2, ← integral_div]
    refine integral_congr_ae (ae_iff_of_countable.2 fun z hz => ?_)
    have h3 := hmove z 2
    rw [hm z hz] at h3
    refine h3.trans (Eq.trans ?_ (variance_of_beta (by positivity)
      (T.jointLaw_initial_beta ha (n + k) z) hf MemLp.of_discrete))
    refine integral_congr_ae ((h1 z hz).mono fun ω hω => ?_)
    simp only [hω, centeredInitial]

end Dichotomy

end CovarianceLoss.GaussianInterval.HarmonicRule

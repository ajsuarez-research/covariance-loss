import CovarianceLoss.Interior.Calibration
import CovarianceLoss.PersistentCoverage.RefreshFamily
















namespace CovarianceLoss.PersistentCoverage

open MeasureTheory ProbabilityTheory Filter Matrix Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.Interior CovarianceLoss.JointPath
open PersistentSmoother
open scoped Topology ENNReal

universe u

section Probability

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]

 
theorem converges_zero_of_boundedInProbability
    {X : ∀ n, (Fin n → E) → ℝ} (h : BoundedInProbability P fun n x => √n * X n x) :
    ConvergesInProbability P X 0 := by
  rw [convergesInProbability_iff, tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  refine tendsto_order.2 ⟨fun u hu => Eventually.of_forall fun n => hu.trans_le measureReal_nonneg,
    fun u hu => ?_⟩
  obtain ⟨M, hM⟩ := h (u / 2) (half_pos hu)
  have h1 : Tendsto (fun n : ℕ => √(n : ℝ) * ε) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const hε
  filter_upwards [hM, h1.eventually_gt_atTop M] with n h2 h3
  refine lt_of_le_of_lt ((measureReal_mono fun ω hω => ?_).trans h2) (half_lt_self hu)
  simp only [sub_zero, Real.norm_eq_abs, Set.mem_ofPred_eq] at hω ⊢
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact h3.trans_le (mul_le_mul_of_nonneg_left hω (Real.sqrt_nonneg _))

end Probability

section Gap

variable {E : Type u} [Fintype E] [DecidableEq E] (S : PersistentSmoother E)

 
noncomputable def gapAt (q : openSimplex E) : ℝ :=
  ∑ i, ∑ j, (S.kernel q i j - (1 : Matrix E E ℝ) i j) ^ 2

theorem gapAt_nonneg (q : openSimplex E) : 0 ≤ gapAt S q :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem gapAt_eq_zero_iff (q : openSimplex E) : gapAt S q = 0 ↔ S.kernel q = 1 := by
  constructor
  · intro h
    ext i j
    have h1 := (sum_eq_zero_iff_of_nonneg fun i _ =>
      sum_nonneg fun j _ => sq_nonneg (S.kernel q i j - (1 : Matrix E E ℝ) i j)).1 h i (mem_univ i)
    have h2 := (sum_eq_zero_iff_of_nonneg fun j _ =>
      sq_nonneg (S.kernel q i j - (1 : Matrix E E ℝ) i j)).1 h1 j (mem_univ j)
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
  · intro h
    simp [gapAt, h]

theorem continuousAt_gapAt {p : openSimplex E} (h : ContinuousAt S.kernel p) :
    ContinuousAt (gapAt S) p := by
  have h1 (i j : E) : ContinuousAt (fun q => S.kernel q i j) p :=
    continuousAt_pi.1 (continuousAt_pi.1 h i) j
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    ((h1 i j).sub continuousAt_const).pow 2

variable [MeasurableSpace E] [MeasurableSingletonClass E] {a : ℝ}

theorem kernelGap_rule (ha : 0 < a) (q₀ : openSimplex E) (n : ℕ) (x : Fin n → E) :
    kernelGap (S.rule ha q₀) n x = gapAt S (S.state ha q₀ n x) := by
  rw [kernelGap, kernelMatrix_rule, gapAt]

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem gapAt_le (q : openSimplex E) : gapAt S q ≤ 2 * Fintype.card E := by
  let _ : MeasurableSpace E := ⊤
  have _ : MeasurableSingletonClass E := ⟨fun _ => trivial⟩
  have _ := SpectralCollapse.nonempty_of_openSimplex q
  have h := kernelGap_le_card (S.rule one_pos q) 0 Fin.elim0
  rwa [kernelGap_rule] at h

variable (ha : 0 < a) (q₀ p : openSimplex E)



theorem tendsto_integral_kernelGap (hcont : ContinuousAt S.kernel p)
    (hq : ConvergesInProbability (vecLaw (p : EuclideanSpace ℝ E))
      (fun n x => ‖(S.rule ha q₀).stateVec n x - massVec (vecLaw (p : EuclideanSpace ℝ E))‖) 0) :
    Tendsto (fun n : ℕ => ∫ ω, kernelGap (S.rule ha q₀) n (samplePrefix n ω)
      ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))) atTop
      (𝓝 (gapAt S p)) := by
  have _ := SpectralCollapse.nonempty_of_openSimplex p
  set μ := Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E) with hμ
  set d : ℝ := 2 * Fintype.card E with hd
  have hm (n : ℕ) : Measurable fun ω : ℕ → E => kernelGap (S.rule ha q₀) n (samplePrefix n ω) :=
    (measurable_kernelGap n).comp (measurable_samplePrefix n)
  have hle (n : ℕ) (ω : ℕ → E) :
      |kernelGap (S.rule ha q₀) n (samplePrefix n ω) - gapAt S p| ≤ d := by
    rw [kernelGap_rule, abs_le]
    constructor <;>
      linarith [gapAt_nonneg S p, gapAt_le S p, gapAt_nonneg S (S.state ha q₀ n (samplePrefix n ω)),
        gapAt_le S (S.state ha q₀ n (samplePrefix n ω))]
  have h1 : TendstoInMeasure μ (fun (n : ℕ) ω =>
      |kernelGap (S.rule ha q₀) n (samplePrefix n ω) - gapAt S p|) atTop 0 := by
    rw [convergesInProbability_iff, tendstoInMeasure_iff_norm] at hq
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    obtain ⟨δ, hδ, h2⟩ := Metric.continuousAt_iff.1 (continuousAt_gapAt S hcont) ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hq δ hδ)
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, norm_abs_eq_norm, norm_norm] at hω ⊢
    rw [stateVec_rule, massVec_vecLaw fun j => (p.2.1 j).le]
    by_contra h3
    have h4 := h2 (x := S.state ha q₀ n (samplePrefix n ω)) (by
      rw [Subtype.dist_eq, dist_eq_norm]
      exact not_le.1 h3)
    rw [kernelGap_rule] at hω
    exact absurd h4 (not_lt.2 hω)
  have h2 := (tendstoInMeasure_zero_iff_integral (C := d)
    (fun n => (continuous_abs.measurable.comp ((hm n).sub_const _)).aestronglyMeasurable) (fun _ _ => abs_nonneg _) hle).1 h1
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h2)
  have h3 : ∫ ω, kernelGap (S.rule ha q₀) n (samplePrefix n ω) ∂μ - gapAt S p =
      ∫ ω, (kernelGap (S.rule ha q₀) n (samplePrefix n ω) - gapAt S p) ∂μ := by
    rw [integral_sub (integrable_kernelGap μ n) (integrable_const _)]
    simp
  rw [h3]
  exact norm_integral_le_integral_norm _





theorem not_localCoverage [Nontrivial E] (hcont : ContinuousAt S.kernel p) (hK : S.kernel p ≠ 1)
    {D : Set ℝ} (hD : D ⊆ Set.Ioo 0 1) (hdense : Set.Ioo 0 1 ⊆ closure D) :
    ¬ ∀ y : E, LocalCoverage (vecLaw (p : EuclideanSpace ℝ E))
      (({y} : Set E).indicator fun _ => (1 : ℝ))
      ((S.rule ha q₀).terminalLaw (({y} : Set E).indicator fun _ => (1 : ℝ))) D := by
  intro h
  have hP (y : E) : 0 < (vecLaw (p : EuclideanSpace ℝ E)).real {y} := by
    rw [measureReal_def, vecLaw_singleton, ENNReal.toReal_ofReal (p.2.1 y).le]
    exact p.2.1 y
  have h1 := calibration_tfae (R := S.rule ha q₀) ha hP hD hdense
  have h2 := (h1.out 1 2).1 h
  have h3 := (h1.out 1 3).1 h
  have h4 := average_kernelGap_of_tracking ha hP h2
  have h5 := (tendsto_integral_kernelGap S ha q₀ p hcont
    (converges_zero_of_boundedInProbability h3.1)).cesaro
  exact hK ((gapAt_eq_zero_iff S p).1 (tendsto_nhds_unique h5 h4))



theorem exists_liminf_coverageProb_lt [Nontrivial E] (hcont : ContinuousAt S.kernel p)
    (hK : S.kernel p ≠ 1) {D : Set ℝ} (hD : D ⊆ Set.Ioo 0 1) (hdense : Set.Ioo 0 1 ⊆ closure D) :
    ∃ y : E, ∃ h : ℝ, ∃ α ∈ D, liminf (fun n => coverageProb (vecLaw (p : EuclideanSpace ℝ E))
      (({y} : Set E).indicator fun _ => (1 : ℝ))
      ((S.rule ha q₀).terminalLaw (({y} : Set E).indicator fun _ => (1 : ℝ))) n h α) atTop <
        ENNReal.ofReal (1 - α) := by
  have h := not_localCoverage S ha q₀ p hcont hK hD hdense
  simpa only [LocalCoverage, not_forall, not_le, exists_prop] using h

end Gap

section CompleteRefresh

 
theorem equalTailed_dirac (z : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    equalTailed (Measure.dirac z) α = {z} := by
  have h1 (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) : lawQuantile (Measure.dirac z) p = z := by
    refine eq_of_forall_ge_iff fun c => ?_
    rw [lawQuantile_le_iff _ hp.1 hp.2, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
    by_cases h : z ≤ c
    · simp [h, hp.2.le]
    · simp [h, hp.1]
  rw [equalTailed, h1 _ ⟨by linarith [hα.1], by linarith [hα.2]⟩,
    h1 _ ⟨by linarith [hα.2], by linarith [hα.1]⟩, Set.Icc_self]

variable {E : Type u} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {a : ℝ} (ha : 0 < a) (p : openSimplex E)

 
theorem opinion_completeRefresh (n : ℕ) (x : Fin n → E) :
    ((refresh (0 : ℝ) le_rfl zero_le_one).rule ha p).opinion n x =
      vecLaw (p : EuclideanSpace ℝ E) := by
  change vecLaw ((refresh (0 : ℝ) le_rfl zero_le_one).state ha p n x : EuclideanSpace ℝ E) = _
  rw [state_refresh_zero]

 
theorem terminalLaw_completeRefresh [Nonempty E] (f : E → ℝ) (n : ℕ) (x : Fin n → E) :
    ((refresh (0 : ℝ) le_rfl zero_le_one).rule ha p).terminalLaw f n x =
      Measure.dirac (∫ y, f y ∂(vecLaw (p : EuclideanSpace ℝ E))) := by
  set R := (refresh (0 : ℝ) le_rfl zero_le_one).rule ha p with hR
  have h1 : pathTerminal (R.future n) f x = fun _ => ∫ y, f y ∂(vecLaw (p : EuclideanSpace ℝ E)) := by
    funext y
    have h2 (k : ℕ) : pathMean (R.future n) f x k y =
        ∫ y, f y ∂(vecLaw (p : EuclideanSpace ℝ E)) := by
      change ∫ z, f z ∂(R.opinion (n + k) _) = _
      rw [hR, opinion_completeRefresh]
    simp only [pathTerminal, h2]
    exact limsup_const _
  rw [R.terminalLaw_apply (measurable_of_countable f), h1, Measure.map_const, measure_univ,
    one_smul]

 
theorem mem_equalTailed_completeRefresh [Nonempty E] (f : E → ℝ) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) (x : Fin n → E) :
    ∫ y, f y ∂(vecLaw (p : EuclideanSpace ℝ E)) ∈
      equalTailed (((refresh (0 : ℝ) le_rfl zero_le_one).rule ha p).terminalLaw f n x) α := by
  rw [terminalLaw_completeRefresh, equalTailed_dirac _ hα]
  rfl



theorem eventually_coverageProb_completeRefresh_eq_zero [Nonempty E] {f : E → ℝ}
    (hf : 0 < Var[f; vecLaw (p : EuclideanSpace ℝ E)]) {h : ℝ} (hh : h ≠ 0) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ n : ℕ in atTop, coverageProb (vecLaw (p : EuclideanSpace ℝ E)) f
      (((refresh (0 : ℝ) le_rfl zero_le_one).rule ha p).terminalLaw f) n h α = 0 := by
  obtain ⟨B, hB⟩ := exists_abs_le f
  have h1 := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually_ge_atTop
    (h ^ 2 * (2 * B / √Var[f; vecLaw (p : EuclideanSpace ℝ E)]) ^ 2)
  filter_upwards [h1, eventually_gt_atTop 0] with n h2 h3
  have h4 : ∫ y, f y ∂(localTilt (vecLaw (p : EuclideanSpace ℝ E))
      (score (vecLaw (p : EuclideanSpace ℝ E)) f) n h) ≠
        ∫ y, f y ∂(vecLaw (p : EuclideanSpace ℝ E)) := by
    rw [integral_localTilt (measurable_of_countable f) hB hf h2]
    have h5 : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast h3)
    have h6 := mul_ne_zero (mul_ne_zero hh (Real.sqrt_pos.2 hf).ne') (inv_pos.2 h5).ne'
    intro h7
    exact h6 (by linarith)
  have h5 : {x : Fin n → E | ∫ y, f y ∂(localTilt (vecLaw (p : EuclideanSpace ℝ E))
      (score (vecLaw (p : EuclideanSpace ℝ E)) f) n h) ∈
        equalTailed (((refresh (0 : ℝ) le_rfl zero_le_one).rule ha p).terminalLaw f n x) α} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun x hx => h4 ?_
    rw [Set.mem_ofPred_eq, terminalLaw_completeRefresh, equalTailed_dirac _ hα] at hx
    exact hx
  rw [coverageProb, h5, measure_empty]

omit [MeasurableSpace E] [MeasurableSingletonClass E] in


theorem kernel_completeRefresh_ne_one [Nontrivial E] :
    (refresh (E := E) (0 : ℝ) le_rfl zero_le_one).kernel p ≠ 1 := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne E
  intro h
  have h1 := congrFun (congrFun h i) j
  rw [kernel_refresh, refreshMatrix_apply, Matrix.one_apply_ne hij] at h1
  simp only [zero_mul, sub_zero, one_mul, zero_add] at h1
  exact (p.2.1 j).ne' h1

end CompleteRefresh

end CovarianceLoss.PersistentCoverage

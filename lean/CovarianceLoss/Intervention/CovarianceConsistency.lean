import CovarianceLoss.GaussianInterval.EmpiricalCoverage
import CovarianceLoss.RankOneLimit











namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset InnerProductSpace
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology RealInnerProductSpace

section Calculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {A D : H →L[ℝ] H} {b c : ℝ}

theorem traceNormLE_mono (h : TraceNormLE A b) (hbc : b ≤ c) : TraceNormLE A c :=
  fun d u v hu hv => (h d u v hu hv).trans hbc

theorem traceNormLE_smul_abs (h : TraceNormLE A b) (r : ℝ) : TraceNormLE (r • A) (|r| * b) := by
  intro d u v hu hv
  change ∑ i, ‖⟪r • A (u i), v i⟫‖ ≤ |r| * b
  simp only [real_inner_smul_left, norm_mul, Real.norm_eq_abs r, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (h d u v hu hv) (abs_nonneg r)

theorem traceNormLE_sub (hA : TraceNormLE A b) (hD : TraceNormLE D c) :
    TraceNormLE (A - D) (b + c) := by
  have h := hA.add (traceNormLE_smul_abs hD (-1))
  rwa [neg_one_smul, ← sub_eq_add_neg, abs_neg, abs_one, one_mul] at h

theorem traceNormLE_sum {ι : Type*} (s : Finset ι) {A : ι → H →L[ℝ] H} {b : ι → ℝ}
    (h : ∀ i ∈ s, TraceNormLE (A i) (b i)) : TraceNormLE (∑ i ∈ s, A i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro d u v _ _
    simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem inner_rankOne (x z w : H) : ⟪rankOne ℝ x x z, w⟫ = ⟪x, z⟫ * ⟪x, w⟫ := by
  rw [rankOne_apply, real_inner_smul_left]

theorem traceNorm_eq_traceENorm (A : H →L[ℝ] H) : traceNorm A = traceENorm A := by
  simp only [traceNorm, traceENorm]
  refine iSup_congr fun d => iSup_congr fun u => iSup_congr fun v => iSup_congr fun _ =>
    iSup_congr fun _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => norm_nonneg _]
  simp only [ofReal_norm]

end Calculus

section Representation

variable {E H : Type*} [MeasurableSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}
  {B : ℝ} {q : Measure E} [IsProbabilityMeasure q]

 
theorem inner_featureCovariance (hi : MemLp Φ 2 q) (x y : H) :
    ⟪featureCovariance q Φ x, y⟫ =
      ∫ z, ⟪Φ z, x⟫ * ⟪Φ z, y⟫ ∂q - ⟪∫ z, Φ z ∂q, x⟫ * ⟪∫ z, Φ z ∂q, y⟫ := by
  have ha := hi.aestronglyMeasurable.aemeasurable
  have hm : MemLp id 2 (q.map Φ) :=
    (memLp_map_measure_iff measurable_id.stronglyMeasurable.aestronglyMeasurable ha).2 hi
  have hf (u : H) : Measurable fun x : H => ⟪u, x⟫ := by fun_prop
  have h1 := hi.integrable one_le_two
  rw [featureCovariance, continuousLinearMapOfBilin_apply, covarianceBilin_apply_eq_cov hm,
    covariance_map (hf x).aestronglyMeasurable (hf y).aestronglyMeasurable ha]
  change cov[fun z => ⟪x, Φ z⟫, fun z => ⟪y, Φ z⟫; q] = _
  rw [covariance_eq_sub (hi.const_inner x) (hi.const_inner y), integral_inner h1, integral_inner h1,
    real_inner_comm x, real_inner_comm y]
  simp only [Pi.mul_apply, fun z => real_inner_comm x (Φ z), fun z => real_inner_comm y (Φ z)]

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem stronglyMeasurable_rankOne (hΦ : StronglyMeasurable Φ) :
    StronglyMeasurable fun y => rankOne ℝ (Φ y) (Φ y) := by
  have h : Continuous fun z : H => rankOne ℝ z z :=
    (rankOne ℝ (E := H) (F := H)).continuous.clm_apply continuous_id
  exact h.comp_stronglyMeasurable hΦ

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem integrable_rankOne (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) :
    Integrable (fun y => rankOne ℝ (Φ y) (Φ y)) q := by
  refine Integrable.of_bound (stronglyMeasurable_rankOne hΦ).aestronglyMeasurable (B ^ 2)
    (ae_of_all _ fun y => ?_)
  rw [norm_rankOne, ← pow_two]
  exact pow_le_pow_left₀ (norm_nonneg _) (hB y) 2

 
theorem featureCovariance_eq_integral_sub (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) :
    featureCovariance q Φ = ∫ y, rankOne ℝ (Φ y) (Φ y) ∂q -
      rankOne ℝ (∫ y, Φ y ∂q) (∫ y, Φ y ∂q) := by
  have h1 : Integrable (fun y => rankOne ℝ (Φ y) (Φ y)) q := integrable_rankOne hΦ hB
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
  rw [inner_featureCovariance (memLp_two_of_norm_le hΦ hB q), sub_apply,
    inner_sub_left, inner_rankOne, ContinuousLinearMap.integral_apply h1,
    ← real_inner_comm (∫ z, rankOne ℝ (Φ z) (Φ z) x ∂q) y,
    ← integral_inner (h1.apply_continuousLinearMap x)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  beta_reduce
  rw [real_inner_comm (rankOne ℝ (Φ z) (Φ z) x) y, inner_rankOne]

variable {X : Type*} [MeasurableSpace X]

 
theorem stronglyMeasurable_featureCovariance (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (κ : Kernel X E) [IsMarkovKernel κ] :
    StronglyMeasurable fun x => featureCovariance (κ x) Φ := by
  have h : Continuous fun z : H => rankOne ℝ z z :=
    (rankOne ℝ (E := H) (F := H)).continuous.clm_apply continuous_id
  simp only [featureCovariance_eq_integral_sub hΦ hB]
  exact ((stronglyMeasurable_rankOne hΦ).integral_kernel (κ := κ)).sub
    (h.comp_stronglyMeasurable (hΦ.integral_kernel (κ := κ)))

 
theorem measurable_traceNorm_sub (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (κ : Kernel X E) [IsMarkovKernel κ] (A : H →L[ℝ] H) :
    Measurable fun x => traceNorm (featureCovariance (κ x) Φ - A) := by
  let := borel (H →L[ℝ] H)
  have : BorelSpace (H →L[ℝ] H) := ⟨rfl⟩
  simp only [traceNorm_eq_traceENorm]
  exact traceENorm_lsc.measurable.comp
    ((stronglyMeasurable_featureCovariance hΦ hB κ).sub stronglyMeasurable_const).measurable

end Representation

section Approximation

variable {E H : Type*} [MeasurableSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {Φ : E → H} {B : ℝ} {p q : Measure E} [IsProbabilityMeasure p] [IsProbabilityMeasure q]

 
noncomputable def cellChange (s : SimpleFunc E H) (q p : Measure E) : ℝ :=
  ∑ w ∈ s.range, |q.real (s ⁻¹' {w}) - p.real (s ⁻¹' {w})|

omit [InnerProductSpace ℝ H] in
theorem integral_comp_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (s : SimpleFunc E H) {g : H → F} (hg : g 0 = 0) :
    ∫ y, g (s y) ∂q - ∫ y, g (s y) ∂p =
      ∑ w ∈ s.range, (q.real (s ⁻¹' {w}) - p.real (s ⁻¹' {w})) • g w := by
  have h (r : Measure E) [IsProbabilityMeasure r] :
      ∫ y, g (s y) ∂r = ∑ w ∈ s.range, r.real (s ⁻¹' {w}) • g w := by
    rw [← SimpleFunc.map_integral s g s.integrable_of_isFiniteMeasure hg]
    exact ((s.map g).integral_eq_integral (s.map g).integrable_of_isFiniteMeasure).symm
  rw [h, h, ← sum_sub_distrib]
  simp only [sub_smul]

variable [CompleteSpace H]

omit [IsProbabilityMeasure q] in
 
theorem traceNormLE_integral {D : E → H →L[ℝ] H} {b : E → ℝ} (hD : Integrable D q)
    (hb : Integrable b q) (h : ∀ y, TraceNormLE (D y) (b y)) :
    TraceNormLE (∫ y, D y ∂q) (∫ y, b y ∂q) := by
  obtain ⟨A, hA, hT⟩ := weak_integral_trace_bound hb (ae_of_all _ h)
    fun x y => (hD.apply_continuousLinearMap x).inner_const y
  have he : A = ∫ y, D y ∂q := by
    refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
    rw [hA, ContinuousLinearMap.integral_apply hD,
      ← real_inner_comm (∫ z, D z x ∂q) y, ← integral_inner (hD.apply_continuousLinearMap x)]
    exact integral_congr_ae (ae_of_all _ fun z => real_inner_comm _ _)
  rwa [← he]

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] in
theorem integrable_norm_sub (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (s : SimpleFunc E H) : Integrable (fun y => ‖Φ y - s y‖) q :=
  ((integrable_of_norm_le hΦ hB q).sub s.integrable_of_isFiniteMeasure).norm

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
 
theorem norm_integral_sub_le (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (s : SimpleFunc E H) (hs : ∀ y, ‖s y‖ ≤ B) :
    ‖∫ y, Φ y ∂q - ∫ y, Φ y ∂p‖ ≤
      ∫ y, ‖Φ y - s y‖ ∂q + ∫ y, ‖Φ y - s y‖ ∂p + B * cellChange s q p := by
  have hd (r : Measure E) [IsProbabilityMeasure r] :
      ‖∫ y, Φ y ∂r - ∫ y, s y ∂r‖ ≤ ∫ y, ‖Φ y - s y‖ ∂r := by
    rw [← integral_sub (integrable_of_norm_le hΦ hB r) s.integrable_of_isFiniteMeasure]
    exact norm_integral_le_integral_norm _
  have hc : ‖∫ y, s y ∂q - ∫ y, s y ∂p‖ ≤ B * cellChange s q p := by
    rw [integral_comp_sub s (g := fun w => w) rfl, cellChange, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun w hw => ?_)
    obtain ⟨y, rfl⟩ := SimpleFunc.mem_range.1 hw
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hs y) (abs_nonneg _)
  have he : ∫ y, Φ y ∂q - ∫ y, Φ y ∂p = (∫ y, Φ y ∂q - ∫ y, s y ∂q) -
      (∫ y, Φ y ∂p - ∫ y, s y ∂p) + (∫ y, s y ∂q - ∫ y, s y ∂p) := by abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) hc)
  exact add_le_add (hd q) (hd p)




theorem traceNormLE_featureCovariance_sub (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (s : SimpleFunc E H) (hs : ∀ y, ‖s y‖ ≤ B) :
    TraceNormLE (featureCovariance q Φ - featureCovariance p Φ)
      (4 * B * (∫ y, ‖Φ y - s y‖ ∂q + ∫ y, ‖Φ y - s y‖ ∂p) + 3 * B ^ 2 * cellChange s q p) := by
  obtain ⟨y₀⟩ := nonempty_of_isProbabilityMeasure q
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB y₀)
  have hr (r : Measure E) [IsProbabilityMeasure r] :
      Integrable (fun y => rankOne ℝ (Φ y) (Φ y)) r := integrable_rankOne hΦ hB
  have hrs (r : Measure E) [IsProbabilityMeasure r] :
      Integrable (fun y => rankOne ℝ (s y) (s y)) r := integrable_rankOne s.stronglyMeasurable hs
  have h1 (r : Measure E) [IsProbabilityMeasure r] :
      TraceNormLE (∫ y, rankOne ℝ (Φ y) (Φ y) ∂r - ∫ y, rankOne ℝ (s y) (s y) ∂r)
        (2 * B * ∫ y, ‖Φ y - s y‖ ∂r) := by
    rw [← integral_sub (hr r) (hrs r), ← integral_const_mul]
    refine traceNormLE_integral ((hr r).sub (hrs r)) ((integrable_norm_sub hΦ hB s).const_mul _)
      fun y => traceNormLE_mono (traceNormLE_rankOne_sub _ _) ?_
    exact mul_le_mul_of_nonneg_right (by linarith [hB y, hs y]) (norm_nonneg _)
  have h2 : TraceNormLE (∫ y, rankOne ℝ (s y) (s y) ∂q - ∫ y, rankOne ℝ (s y) (s y) ∂p)
      (B ^ 2 * cellChange s q p) := by
    rw [integral_comp_sub s (g := fun w => rankOne ℝ w w) (by simp), cellChange, mul_sum]
    refine traceNormLE_sum _ fun w hw => ?_
    obtain ⟨y, rfl⟩ := SimpleFunc.mem_range.1 hw
    refine traceNormLE_mono (traceNormLE_smul_abs (traceNormLE_rankOne _ _) _) ?_
    rw [mul_comm, pow_two]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hs y) (hs y) (norm_nonneg _) hB0) (abs_nonneg _)
  have hn (r : Measure E) [IsProbabilityMeasure r] : ‖∫ y, Φ y ∂r‖ ≤ B := by
    have h := norm_integral_le_of_norm_le_const (μ := r) (ae_of_all _ hB)
    rwa [probReal_univ, mul_one] at h
  have h3 : TraceNormLE (rankOne ℝ (∫ y, Φ y ∂q) (∫ y, Φ y ∂q) -
      rankOne ℝ (∫ y, Φ y ∂p) (∫ y, Φ y ∂p)) (2 * B * (∫ y, ‖Φ y - s y‖ ∂q +
        ∫ y, ‖Φ y - s y‖ ∂p + B * cellChange s q p)) :=
    traceNormLE_mono (traceNormLE_rankOne_sub _ _) (mul_le_mul (by linarith [hn q, hn p])
      (norm_integral_sub_le hΦ hB s hs) (norm_nonneg _) (by positivity))
  have he : featureCovariance q Φ - featureCovariance p Φ =
      ((∫ y, rankOne ℝ (Φ y) (Φ y) ∂q - ∫ y, rankOne ℝ (s y) (s y) ∂q) -
        (∫ y, rankOne ℝ (Φ y) (Φ y) ∂p - ∫ y, rankOne ℝ (s y) (s y) ∂p)) +
      (∫ y, rankOne ℝ (s y) (s y) ∂q - ∫ y, rankOne ℝ (s y) (s y) ∂p) -
      (rankOne ℝ (∫ y, Φ y ∂q) (∫ y, Φ y ∂q) - rankOne ℝ (∫ y, Φ y ∂p) (∫ y, Φ y ∂p)) := by
    rw [featureCovariance_eq_integral_sub hΦ hB, featureCovariance_eq_integral_sub hΦ hB]
    abel
  rw [he]
  refine traceNormLE_mono (traceNormLE_sub ((traceNormLE_sub (h1 q) (h1 p)).add h2) h3) ?_
  exact le_of_eq (by ring)

end Approximation

section Consistency

variable {E H : Type*} [MeasurableSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {Φ : E → H} {B : ℝ}



noncomputable def covarianceTests (hΦ : StronglyMeasurable Φ) (B : ℝ) : Set (E → ℝ) :=
  (Set.range fun (j : ℕ) (y : E) => ‖Φ y - hΦ.approxBounded B j y‖) ∪
    ⋃ (j : ℕ) (w ∈ (hΦ.approxBounded B j).range),
      {(hΦ.approxBounded B j ⁻¹' {w}).indicator fun _ => 1}

theorem countable_covarianceTests (hΦ : StronglyMeasurable Φ) (B : ℝ) :
    (covarianceTests hΦ B).Countable :=
  (Set.countable_range _).union (Set.countable_iUnion fun _ =>
    (Finset.countable_toSet _).biUnion fun _ _ => Set.countable_singleton _)

theorem of_mem_covarianceTests {hΦ : StronglyMeasurable Φ} (hB : ∀ y, ‖Φ y‖ ≤ B) {g : E → ℝ}
    (hg : g ∈ covarianceTests hΦ B) : Measurable g ∧ ∀ y, |g y| ≤ max 1 (2 * B) := by
  rcases hg with ⟨j, rfl⟩ | hg
  · refine ⟨(hΦ.sub (hΦ.approxBounded B j).stronglyMeasurable).norm.measurable, fun y => ?_⟩
    have h := hΦ.norm_approxBounded_le ((norm_nonneg _).trans (hB y)) j y
    rw [abs_norm]
    exact le_max_of_le_right ((norm_sub_le _ _).trans (by linarith [hB y]))
  · simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hg
    obtain ⟨j, w, _, rfl⟩ := hg
    refine ⟨measurable_const.indicator (SimpleFunc.measurableSet_fiber _ _), fun y => ?_⟩
    refine le_max_of_le_left ?_
    by_cases hy : y ∈ hΦ.approxBounded B j ⁻¹' {w}
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem hy]

variable [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {p : Measure E} [IsProbabilityMeasure p]

 
theorem tendsto_traceNorm_featureCovariance {ι : Type*} {l : Filter ι} {q : ι → Measure E}
    [∀ i, IsProbabilityMeasure (q i)] (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (h : ∀ g ∈ covarianceTests hΦ B, Tendsto (fun i => ∫ y, g y ∂(q i)) l (𝓝 (∫ y, g y ∂p))) :
    Tendsto (fun i => traceNorm (featureCovariance (q i) Φ - featureCovariance p Φ)) l (𝓝 0) := by
  obtain ⟨y₀⟩ := nonempty_of_isProbabilityMeasure p
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB y₀)
  let s (j : ℕ) : SimpleFunc E H := hΦ.approxBounded B j
  have hs (j : ℕ) (y : E) : ‖s j y‖ ≤ B := hΦ.norm_approxBounded_le hB0 j y
  have hlim : Tendsto (fun j => ∫ y, ‖Φ y - s j y‖ ∂p) atTop (𝓝 0) := by
    have h1 := tendsto_integral_of_dominated_convergence (μ := p) (F := fun j y => ‖Φ y - s j y‖)
      (f := fun _ => 0) (fun _ => 2 * B)
      (fun j => (hΦ.sub (s j).stronglyMeasurable).norm.aestronglyMeasurable) (integrable_const _)
      (fun j => ae_of_all _ fun y => by
        rw [norm_norm]
        exact (norm_sub_le _ _).trans (by linarith [hB y, hs j y]))
      (ae_of_all _ fun y => by
        have h2 := (hΦ.tendsto_approxBounded_of_norm_le (hB y)).const_sub (Φ y)
        rw [sub_self] at h2
        simpa using h2.norm)
    simpa using h1
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
    rcases eq_or_ne ε ∞ with rfl | ht
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' ht, ENNReal.ofReal_toReal_le⟩
  have hj : Tendsto (fun j => 4 * B * (∫ y, ‖Φ y - s j y‖ ∂p + ∫ y, ‖Φ y - s j y‖ ∂p) +
      3 * B ^ 2 * 0) atTop (𝓝 0) := by
    simpa using (hlim.add hlim).const_mul (4 * B)
  obtain ⟨j, hj⟩ := (hj.eventually_lt_const hδ).exists
  have hc : Tendsto (fun i => cellChange (s j) (q i) p) l (𝓝 0) := by
    have h1 : Tendsto (fun i => cellChange (s j) (q i) p) l (𝓝 (∑ _w ∈ (s j).range, 0)) := by
      refine tendsto_finsetSum _ fun w hw => ?_
      have hm := (s j).measurableSet_fiber w
      have h2 : Tendsto (fun i => ∫ y, (s j ⁻¹' {w}).indicator (fun _ => (1 : ℝ)) y ∂(q i)) l
          (𝓝 (∫ y, (s j ⁻¹' {w}).indicator (fun _ => 1) y ∂p)) :=
        h _ (Or.inr (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion₂.2 ⟨w, hw, rfl⟩⟩))
      simp only [integral_indicator_const _ hm, smul_eq_mul, mul_one] at h2
      simpa using (h2.sub_const (p.real (s j ⁻¹' {w}))).abs
    simpa using h1
  have hi : Tendsto (fun i => 4 * B * (∫ y, ‖Φ y - s j y‖ ∂(q i) + ∫ y, ‖Φ y - s j y‖ ∂p) +
      3 * B ^ 2 * cellChange (s j) (q i) p) l
      (𝓝 (4 * B * (∫ y, ‖Φ y - s j y‖ ∂p + ∫ y, ‖Φ y - s j y‖ ∂p) + 3 * B ^ 2 * 0)) :=
    (((h _ (Or.inl ⟨j, rfl⟩)).add_const _).const_mul _).add (hc.const_mul _)
  filter_upwards [hi.eventually_lt_const hj] with i hi
  exact ((traceNorm_le_ofReal_iff hδ.le).2 (traceNormLE_mono
    (traceNormLE_featureCovariance_sub hΦ hB (s j) (hs j)) hi.le)).trans hδε




theorem ae_tendsto_traceNorm_featureCovariance {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {q : ℕ → Ω → Measure E} [∀ n ω, IsProbabilityMeasure (q n ω)]
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (h : ∀ g : E → ℝ, Measurable g → (∃ C, ∀ y, |g y| ≤ C) →
      ∀ᵐ ω ∂μ, Tendsto (fun n => ∫ y, g y ∂(q n ω)) atTop (𝓝 (∫ y, g y ∂p))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => traceNorm (featureCovariance (q n ω) Φ - featureCovariance p Φ))
      atTop (𝓝 0) := by
  filter_upwards [(ae_ball_iff (countable_covarianceTests hΦ B)).2 fun g hg =>
    h g (of_mem_covarianceTests hB hg).1 ⟨_, (of_mem_covarianceTests hB hg).2⟩] with ω hω
  exact tendsto_traceNorm_featureCovariance hΦ hB hω

end Consistency

section InProbability

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]

 
theorem vanishesInProbability_of_ae {X : ∀ n, (Fin n → E) → ℝ≥0∞} (hX : ∀ n, Measurable (X n))
    (h : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => X n (samplePrefix n ω)) atTop (𝓝 0)) : VanishesInProbability P X :=
  CovarianceLoss.GaussianInterval.vanishesInProbability_of_ae_prefix hX h

end InProbability

end CovarianceLoss.Intervention

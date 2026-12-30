import CovarianceLoss.BergerCorollary.RowTerms














namespace CovarianceLoss.BergerCorollary

open MeasureTheory ProbabilityTheory Filter Finset LocalizedSampling StatLean.TimeSeries
open scoped Topology ENNReal RealInnerProductSpace

variable {Ω J H : Type*} [Fintype J] {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ℱ : Filtration ℕ m₀} {V : ℕ → Ω → H}
  {S : H →L[ℝ] H} {τ : ℝ} {x : J → H} {t : J → ℝ}

 
@[instance_reducible]
def rowFiltration (ℱ : Filtration ℕ m₀) (n : ℕ) (i : Fin (n + 1)) : MeasurableSpace Ω := ℱ i

variable [IsFiniteMeasure μ]

 
theorem isMDSArray_rowTerm [CompleteSpace H] (h : LocalDifferences μ ℱ V) :
    IsMDSArray (fun n => n) (fun n (i : Fin n) => rowTerm μ ℱ V τ x t n i) (rowFiltration ℱ) μ where
  le_ambient n i := ℱ.le i
  mono n i j hij := ℱ.mono hij
  adapted n i := by
    have h1 := ((h.adapted_cutNoise (rowLevel τ n) i).inner
      (stronglyMeasurable_const (b := stepDir x t n i))).const_mul (√n)⁻¹
    exact h1.measurable
  memLp n i := memLp_rowTerm h n i
  condexp_zero n i := by
    have h1 : Integrable (cutNoise μ ℱ V (rowLevel τ n) i) μ :=
      (h.memLp_cutNoise _ _).integrable one_le_two
    have h2 := ((√n)⁻¹ • innerSL ℝ (stepDir x t n i)).comp_condExp_comm (m := ℱ i) h1
    have e : (((√n)⁻¹ • innerSL ℝ (stepDir x t n i) : H →L[ℝ] ℝ) : H → ℝ) ∘
        cutNoise μ ℱ V (rowLevel τ n) i = rowTerm μ ℱ V τ x t n i := by
      funext ω
      simp only [Function.comp_apply, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
        smul_eq_mul, rowTerm]
      rw [real_inner_comm]
    rw [e] at h2
    change μ[rowTerm μ ℱ V τ x t n i | ℱ i] =ᵐ[μ] 0
    refine h2.symm.trans ?_
    filter_upwards [h.condExp_cutNoise (rowLevel τ n) i] with ω hω
    rw [Function.comp_apply, hω, Pi.zero_apply, map_zero, Pi.zero_apply]

theorem mdsCondVariance_rowTerm (h : LocalDifferences μ ℱ V) (n : ℕ) :
    ∀ᵐ ω ∂μ, ∑ i ∈ range n, condSq μ ℱ V i ω ≤ (τ + 1) * n →
      mdsCondVariance (fun n => n) (fun n (i : Fin n) => rowTerm μ ℱ V τ x t n i)
        (rowFiltration ℱ) μ n ω = ∑ a : J × J × Bool, polCoef a *
          ((n : ℝ)⁻¹ * ∑ i ∈ range (min n ⌊(n : ℝ) * polTime t a⌋₊),
            condInner μ ℱ V (polDir x a) i ω) := by
  filter_upwards [ae_all_iff.2 fun k => condExp_rowTerm_sq (τ := τ) (x := x) (t := t) h n k]
    with ω h1 h2
  have h3 : mdsCondVariance (fun n => n) (fun n (i : Fin n) => rowTerm μ ℱ V τ x t n i)
      (rowFiltration ℱ) μ n ω =
        ∑ k ∈ range n, (μ[fun ω => rowTerm μ ℱ V τ x t n k ω ^ 2 | ℱ k]) ω :=
    (Finset.sum_range fun k => (μ[fun ω => rowTerm μ ℱ V τ x t n k ω ^ 2 | ℱ k]) ω).symm
  have h4 (k : ℕ) (hk : k ∈ range n) : (μ[fun ω => rowTerm μ ℱ V τ x t n k ω ^ 2 | ℱ k]) ω =
      ∑ a : J × J × Bool, polCoef a * ((n : ℝ)⁻¹ * if k < min n ⌊(n : ℝ) * polTime t a⌋₊ then
        condInner μ ℱ V (polDir x a) k ω else 0) := by
    rw [h1 k, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [Set.indicator_of_mem (mem_levelSet_of_sum_le (mem_range.1 hk) h2)]
    simp only [lt_min_iff, mem_range.1 hk, true_and]
    ring
  rw [h3, sum_congr rfl h4, sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_sum, ← mul_sum, sum_range_ite_lt (min_le_left _ _)]

 
theorem NoiseArray.tendsto_mdsCondVariance (h : NoiseArray μ ℱ V S τ)
    (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => (μ {ω | δ ≤ |mdsCondVariance (fun n => n)
      (fun n (i : Fin n) => rowTerm μ ℱ V τ x t n i) (rowFiltration ℱ) μ n ω -
        ∑ a : J × J × Bool, polCoef a * (polTime t a * ⟪S (polDir x a), polDir x a⟫)|}).toReal)
      atTop (𝓝 0) := by
  have hT (a : J × J × Bool) : polTime t a ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min (ht _).1 (ht _).1, (min_le_left _ _).trans (ht _).2⟩
  have h1 := tendstoInMeasure_iff_norm.1 (tendstoInMeasure_sum_const_mul polCoef fun a =>
    h.tendsto_projection (polDir x a) (hT a)) δ hδ
  have h2 := h1.add h.tendsto_measure_cut
  rw [add_zero] at h2
  rw [← ENNReal.toReal_zero]
  refine (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun n => ?_)
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [mdsCondVariance_rowTerm (τ := τ) (x := x) (t := t) h.toLocalDifferences n]
    with ω h3 h4
  by_cases h5 : ∑ i ∈ range n, condSq μ ℱ V i ω ≤ (τ + 1) * n
  · refine Or.inl ?_
    have h6 : δ ≤ |mdsCondVariance (fun n => n) (fun n (i : Fin n) => rowTerm μ ℱ V τ x t n i)
      (rowFiltration ℱ) μ n ω -
        ∑ a : J × J × Bool, polCoef a * (polTime t a * ⟪S (polDir x a), polDir x a⟫)| := h4
    rw [h3 h5] at h6
    have h7 (a : J × J × Bool) : min n ⌊(n : ℝ) * polTime t a⌋₊ = ⌊(n : ℝ) * polTime t a⌋₊ :=
      min_eq_right (Nat.floor_le_of_le (mul_le_of_le_one_right n.cast_nonneg (hT a).2))
    simp only [h7] at h6
    exact h6
  · exact Or.inr (not_le.1 h5)

 
noncomputable def largePart (V : ℕ → Ω → H) (n k : ℕ) (ε : ℝ) (z : H) : Ω → ℝ :=
  {ω | ε ≤ |⟪(√n)⁻¹ • V (k + 1) ω, z⟫|}.indicator fun ω => ⟪(√n)⁻¹ • V (k + 1) ω, z⟫ ^ 2

omit m₀ in
theorem largePart_nonneg (n k : ℕ) (ε : ℝ) (z : H) (ω : Ω) : 0 ≤ largePart V n k ε z ω :=
  Set.indicator_nonneg (fun _ _ => sq_nonneg _) ω

omit m₀ in
theorem largePart_le (n k : ℕ) (ε : ℝ) (z : H) (ω : Ω) :
    largePart V n k ε z ω ≤ ((n : ℝ)⁻¹ * ‖z‖ ^ 2) * ‖V (k + 1) ω‖ ^ 2 := by
  refine (Set.indicator_le_self' (fun _ _ => sq_nonneg _) ω).trans ?_
  rw [real_inner_smul_left, mul_pow, inv_pow, Real.sq_sqrt n.cast_nonneg, mul_assoc]
  exact mul_le_mul_of_nonneg_left (inner_sq_le _ _) (by positivity)

omit [IsFiniteMeasure μ] in
theorem aestronglyMeasurable_largePart (h : LocalDifferences μ ℱ V) (n k : ℕ) (ε : ℝ) (z : H) :
    AEStronglyMeasurable (largePart V n k ε z) μ := by
  have h1 : StronglyMeasurable fun ω => ⟪(√n)⁻¹ • V (k + 1) ω, z⟫ :=
    ((h.stronglyMeasurable k).const_smul (√n)⁻¹).inner stronglyMeasurable_const
  exact ((h1.pow 2).indicator
    (measurableSet_le measurable_const h1.measurable.abs)).aestronglyMeasurable

 
theorem setIntegral_rowTerm_sq_le (h : LocalDifferences μ ℱ V) (n k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∫ ω in {ω | ε ≤ |rowTerm μ ℱ V τ x t n k ω|}, rowTerm μ ℱ V τ x t n k ω ^ 2 ∂μ ≤
      ∑ T : Finset J, ∫ ω, (levelSet (condSq μ ℱ V) (rowLevel τ n) k).indicator
        (condMean μ (ℱ k) (largePart V n k ε (∑ j ∈ T, x j))) ω ∂μ := by
  set B := levelSet (condSq μ ℱ V) (rowLevel τ n) k with hB
  have hm : MeasurableSet {ω | ε ≤ |rowTerm μ ℱ V τ x t n k ω|} := by
    have h1 : StronglyMeasurable (rowTerm μ ℱ V τ x t n k) :=
      ((((h.adapted_cutNoise (rowLevel τ n) k).mono (ℱ.le _)).inner
        stronglyMeasurable_const).const_mul _)
    exact measurableSet_le measurable_const h1.measurable.abs
  have e : {ω | ε ≤ |rowTerm μ ℱ V τ x t n k ω|}.indicator
      (fun ω => rowTerm μ ℱ V τ x t n k ω ^ 2) = B.indicator (largePart V n k ε
        (∑ j ∈ univ.filter fun j => k < ⌊(n : ℝ) * t j⌋₊, x j)) := by
    funext ω
    rw [← stepDir_eq_sum_filter]
    by_cases hω : ω ∈ B
    · have h1 : rowTerm μ ℱ V τ x t n k ω = ⟪(√n)⁻¹ • V (k + 1) ω, stepDir x t n k⟫ := by
        rw [rowTerm, cutNoise, Set.indicator_of_mem hω, real_inner_smul_left]
      rw [Set.indicator_of_mem hω, largePart]
      by_cases h2 : ε ≤ |rowTerm μ ℱ V τ x t n k ω|
      · rw [Set.indicator_of_mem (by exact h2), Set.indicator_of_mem (by
          rw [Set.mem_ofPred_eq, ← h1]; exact h2), h1]
      · rw [Set.indicator_of_notMem (by exact h2), Set.indicator_of_notMem (by
          rw [Set.mem_ofPred_eq, ← h1]; exact h2)]
    · have h1 : rowTerm μ ℱ V τ x t n k ω = 0 := by
        rw [rowTerm, cutNoise, Set.indicator_of_notMem hω, inner_zero_left, mul_zero]
      rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (by
        rw [Set.mem_ofPred_eq, h1, abs_zero, not_le]; exact hε)]
  rw [← integral_indicator hm, e, h.integral_cut (by positivity)
    (aestronglyMeasurable_largePart h n k ε _) (largePart_nonneg n k ε _)
    (largePart_le n k ε _)]
  exact single_le_sum (f := fun T : Finset J => ∫ ω, B.indicator
    (condMean μ (ℱ k) (largePart V n k ε (∑ j ∈ T, x j))) ω ∂μ)
    (fun T _ => integral_nonneg fun ω => Set.indicator_nonneg (fun _ _ => condMean_nonneg _ _) ω)
    (mem_univ _)

variable [IsProbabilityMeasure μ]

 
theorem NoiseArray.tendsto_sum_largePart (h : NoiseArray μ ℱ V S τ) (z : H) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ∑ k ∈ range n, ∫ ω, (levelSet (condSq μ ℱ V) (rowLevel τ n) k).indicator
      (condMean μ (ℱ k) (largePart V n k ε z)) ω ∂μ) atTop (𝓝 0) := by
  have hτ := h.trace_nonneg
  set L : ℕ → Ω → ℝ := fun n ω => ∑ k ∈ range n,
    (levelSet (condSq μ ℱ V) (rowLevel τ n) k).indicator
      (condMean μ (ℱ k) (largePart V n k ε z)) ω with hL
  have hb : ∀ᵐ ω ∂μ, ∀ n k, condMean μ (ℱ k) (largePart V n k ε z) ω ≤
      (n : ℝ)⁻¹ * ‖z‖ ^ 2 * condSq μ ℱ V k ω :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun k =>
      (h.condMean_le (by positivity) (largePart_le n k ε z)).2
  have hLm (n k : ℕ) : StronglyMeasurable ((levelSet (condSq μ ℱ V) (rowLevel τ n) k).indicator
      (condMean μ (ℱ k) (largePart V n k ε z))) :=
    ((stronglyMeasurable_condMean _).indicator (measurableSet_level _ k)).mono (ℱ.le k)
  have hL0 (n : ℕ) (ω : Ω) : 0 ≤ L n ω :=
    sum_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => condMean_nonneg _ _) ω
  have hLb (n : ℕ) : ∀ᵐ ω ∂μ, |L n ω| ≤ ‖z‖ ^ 2 * (τ + 1) := by
    filter_upwards [hb] with ω hω
    rw [abs_of_nonneg (hL0 n ω)]
    have h1 : L n ω ≤ (n : ℝ)⁻¹ * ‖z‖ ^ 2 * ∑ k ∈ range n,
        (levelSet (condSq μ ℱ V) (rowLevel τ n) k).indicator (condSq μ ℱ V k) ω := by
      rw [mul_sum]
      refine sum_le_sum fun k _ => ?_
      by_cases h2 : ω ∈ levelSet (condSq μ ℱ V) (rowLevel τ n) k
      · rw [Set.indicator_of_mem h2, Set.indicator_of_mem h2]
        exact hω n k
      · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem h2, mul_zero]
    have h3 : ∑ k ∈ range n, (levelSet (condSq μ ℱ V) (rowLevel τ n) k).indicator
        (condSq μ ℱ V k) ω ≤ (τ + 1) * n :=
      sum_indicator_levelSet_le (mul_nonneg (by linarith) n.cast_nonneg) (fun _ _ => le_rfl) ω
    refine (h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))).trans ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, mul_zero]
      positivity
    · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      refine le_of_eq ?_
      field_simp
  have hLt (δ : ℝ) (hδ : 0 < δ) : Tendsto (fun n => μ {ω | δ ≤ |L n ω|}) atTop (𝓝 0) := by
    have h1 := tendstoInMeasure_iff_norm.1 (h.lindeberg z ε hε) δ hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => measure_mono fun ω hω => ?_
    rw [Set.mem_ofPred_eq] at hω ⊢
    rw [abs_of_nonneg (hL0 n ω)] at hω
    rw [sub_zero, Real.norm_eq_abs]
    refine (hω.trans (sum_le_sum fun k _ => ?_)).trans (le_abs_self _)
    exact Set.indicator_le_self' (fun _ _ => condMean_nonneg _ _) ω
  have h1 := GaussianInterval.tendsto_integral_abs_of_tendsto_measure (μ := fun _ : ℕ => μ)
    (X := L) (fun n => (Finset.stronglyMeasurable_fun_sum _
      fun k _ => hLm n k).aestronglyMeasurable) hLb hLt
  refine h1.congr fun n => ?_
  simp only [abs_of_nonneg (hL0 n _)]
  refine integral_finsetSum _ fun k _ => ?_
  exact (integrable_condExp (m := ℱ k)).congr (h.condExp_cut (by positivity)
    (aestronglyMeasurable_largePart h.toLocalDifferences n k ε z) (largePart_nonneg n k ε z)
    (largePart_le n k ε z) (rowLevel τ n))

 
theorem NoiseArray.tendsto_lindeberg (h : NoiseArray μ ℱ V S τ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ∑ i : Fin n, ∫ ω in {ω | ε ≤ |rowTerm μ ℱ V τ x t n i ω|},
      rowTerm μ ℱ V τ x t n i ω ^ 2 ∂μ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ∑ T : Finset J, ∑ k ∈ range n,
      ∫ ω, (levelSet (condSq μ ℱ V) (rowLevel τ n) k).indicator
        (condMean μ (ℱ k) (largePart V n k ε (∑ j ∈ T, x j))) ω ∂μ) atTop (𝓝 0) := by
    have := tendsto_finsetSum univ fun (T : Finset J) _ =>
      h.tendsto_sum_largePart (∑ j ∈ T, x j) hε
    simpa using this
  refine squeeze_zero (fun n => sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _)
    (fun n => ?_) h1
  rw [sum_comm, ← Finset.sum_range fun k => ∫ ω in {ω | ε ≤ |rowTerm μ ℱ V τ x t n k ω|},
      rowTerm μ ℱ V τ x t n k ω ^ 2 ∂μ]
  exact sum_le_sum fun k _ => setIntegral_rowTerm_sq_le h.toLocalDifferences n k hε

variable {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
  {W : ℝ → Ω' → H}

omit [IsFiniteMeasure μ] [IsProbabilityMeasure μ] in
theorem stronglyMeasurable_partialPath (h : LocalDifferences μ ℱ V) (n : ℕ) (t : ℝ) :
    StronglyMeasurable (partialPath V n t) :=
  (Finset.stronglyMeasurable_fun_sum _ fun i _ => h.stronglyMeasurable i).const_smul _




theorem NoiseArray.tendstoInDistribution_sum_inner [CompleteSpace H] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H] (h : NoiseArray μ ℱ V S τ)
    (hW : BrownianMoments P S W) (hG : IsGaussianProcess (fun s : Set.Ioc (0 : ℝ) 1 => W s) P)
    (x : J → H) (t : J → Set.Ioc (0 : ℝ) 1) :
    TendstoInDistribution (fun (n : ℕ) ω => ∑ j, ⟪x j, partialPath V n (t j) ω⟫) atTop
      (fun ω => ∑ j, ⟪x j, W (t j) ω⟫) (fun _ => μ) P := by
  have ht (j : J) : (t j : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨(t j).2.1.le, (t j).2.2⟩
  set Z : Ω' → ℝ := fun ω => ∑ j, ⟪x j, W (t j) ω⟫ with hZ
  have hZG : HasGaussianLaw Z P := ((hG.comp_right t).comp_left
    fun j => innerSL ℝ (x j)).hasGaussianLaw_fun_sum (I := univ)
  have hZ0 : ∫ ω, Z ω ∂P = 0 := by
    rw [hZ, integral_finsetSum _ fun j _ => (hW.memLp _ (t j).2 _).integrable one_le_two]
    exact sum_eq_zero fun j _ => hW.centred _ (t j).2 _
  set v := ∑ a : J × J × Bool, polCoef a *
    (polTime (fun j => (t j : ℝ)) a * ⟪S (polDir x a), polDir x a⟫) with hv
  have hv' : ∫ ω, Z ω ^ 2 ∂P = v := integral_sum_inner_sq hW x t
  have hv0 : 0 ≤ v := by
    rw [← hv']
    exact integral_nonneg fun ω => sq_nonneg _
  have hlaw : P.map Z = gaussianReal 0 v.toNNReal := by
    rw [hZG.map_eq_gaussianReal, hZ0, variance_eq_integral hZG.aemeasurable, hZ0]
    simp only [sub_zero]
    rw [hv']
  set R : ℕ → Ω → ℝ := fun n =>
    mdsRowSum (fun n => n) (fun n (i : Fin n) => rowTerm μ ℱ V τ x (fun j => (t j : ℝ)) n i) n
    with hR
  have hRm (n : ℕ) : AEMeasurable (R n) μ :=
    (memLp_finsetSum univ fun (i : Fin n) _ => memLp_rowTerm (τ := τ) (x := x)
      (t := fun j => (t j : ℝ)) h.toLocalDifferences n i).aestronglyMeasurable.aemeasurable
  have hRlim : TendstoInDistribution R atTop Z (fun _ => μ) P := by
    refine TendstoInDistribution.of_tendsto_charFun hRm hZG.aemeasurable fun u => ?_
    rw [hlaw]
    exact mds_clt (isMDSArray_rowTerm h.toLocalDifferences) hv0
      (fun δ hδ => h.tendsto_mdsCondVariance ht hδ) (fun ε hε => h.tendsto_lindeberg hε) u
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ Z hRlim ?_ fun n => ?_
  · rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.tendsto_measure_cut
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    rw [Set.mem_ofPred_eq, ← not_le]
    intro h1
    have h2 : R n ω = ∑ j, ⟪x j, partialPath V n (t j) ω⟫ := by
      rw [← sum_rowTerm_eq (fun j => (ht j).2) h1]
      exact (Finset.sum_range fun k => rowTerm μ ℱ V τ x (fun j => (t j : ℝ)) n k ω).symm
    rw [Set.mem_ofPred_eq, Pi.sub_apply, Pi.sub_apply, h2, sub_self, Pi.zero_apply, sub_zero,
      norm_zero] at hω
    exact absurd hω (not_le.2 hε)
  · refine (Finset.stronglyMeasurable_fun_sum _ fun j _ => ?_).measurable.aemeasurable
    exact stronglyMeasurable_const.inner (stronglyMeasurable_partialPath h.toLocalDifferences n _)

end CovarianceLoss.BergerCorollary

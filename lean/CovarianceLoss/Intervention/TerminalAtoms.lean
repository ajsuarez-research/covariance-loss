import CovarianceLoss.Intervention.GridDichotomy
















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath
open scoped ENNReal NNReal Topology

universe u

section Path

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {X Y D : ℕ → Ω → ℝ} {s B c w : ℝ} {Θ : Ω → ℝ}

 
theorem integral_square_eq (h : HarmonicPath μ ℱ X Y D s B c w) (k : ℕ) :
    ∫ ω, Y k ω ∂μ = w := by
  induction k with
  | zero => rw [integral_congr_ae h.square_start, integral_const, probReal_univ, one_smul]
  | succ k ih =>
    have h1 : ∫ ω, (Y (k + 1) ω - Y k ω) ∂μ = 0 := by
      rw [← integral_condExp (ℱ.le k), integral_congr_ae (h.square_centred k)]
      simp
    rw [integral_sub (h.integrable_square (k + 1)) (h.integrable_square k), ih] at h1
    linarith

 
theorem integral_sq_mean_succ (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s) (k : ℕ) :
    ∫ ω, X k ω ^ 2 ∂μ ≤ ∫ ω, X (k + 1) ω ^ 2 ∂μ ∧
      ∫ ω, X (k + 1) ω ^ 2 ∂μ ≤ ∫ ω, X k ω ^ 2 ∂μ + w * ((s + k + 1) ^ 2)⁻¹ := by
  have h0 : ∫ ω, X k ω * (X (k + 1) ω - X k ω) ∂μ = 0 := by
    have h1 := h.meanMartingale.integral_inner_increment k (h.mean_adapted k)
      (by simpa only [Real.norm_eq_abs] using h.mean_bound k)
    simp only [sub_sub_sub_cancel_right] at h1
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp [mul_comm]
  have hi1 : Integrable (fun ω => X k ω ^ 2) μ := (h.memLp_mean k 2).integrable_sq
  have hd : MemLp (fun ω => X (k + 1) ω - X k ω) 2 μ :=
    (h.memLp_mean (k + 1) 2).sub (h.memLp_mean k 2)
  have hi2 : Integrable (fun ω => (X (k + 1) ω - X k ω) ^ 2) μ := hd.integrable_sq
  have hi3 : Integrable (fun ω => 2 * (X k ω * (X (k + 1) ω - X k ω))) μ :=
    ((h.memLp_mean k 2).integrable_mul hd).const_mul 2
  have hi4 : Integrable (fun ω => X k ω ^ 2 + 2 * (X k ω * (X (k + 1) ω - X k ω))) μ := hi1.add hi3
  have h1 : ∫ ω, X (k + 1) ω ^ 2 ∂μ =
      ∫ ω, X k ω ^ 2 ∂μ + ∫ ω, (X (k + 1) ω - X k ω) ^ 2 ∂μ := by
    have h2 : (fun ω => X (k + 1) ω ^ 2) = fun ω =>
        (X k ω ^ 2 + 2 * (X k ω * (X (k + 1) ω - X k ω))) + (X (k + 1) ω - X k ω) ^ 2 := by
      funext ω
      ring
    rw [h2, integral_add hi4 hi2, integral_add hi1 hi3, integral_const_mul, h0, mul_zero, add_zero]
  have hp : (0 : ℝ) < (s + k + 1) ^ 2 := by positivity
  have h3 : ∫ ω, (X (k + 1) ω - X k ω) ^ 2 ∂μ ≤ w * ((s + k + 1) ^ 2)⁻¹ := by
    rw [← integral_condExp (ℱ.le k), ← integral_square_eq h k, ← integral_mul_const]
    refine integral_mono_ae integrable_condExp ((h.integrable_square k).mul_const _) ?_
    filter_upwards [h.variance k, h.loss_nonneg k] with ω h4 h5
    rw [h4, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (X k ω)]) hp.le
  rw [h1]
  exact ⟨le_add_of_nonneg_right (integral_nonneg fun ω => sq_nonneg _), by linarith⟩



theorem integral_sq_terminal_bounds (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s)
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (Θ ω))) (k : ℕ) :
    ∫ ω, X k ω ^ 2 ∂μ ≤ ∫ ω, Θ ω ^ 2 ∂μ ∧
      ∫ ω, Θ ω ^ 2 ∂μ ≤ ∫ ω, X k ω ^ 2 ∂μ + w * (s + k)⁻¹ := by
  have hw := h.second_moment_mem.1
  have h1 (K : ℕ) : ∫ ω, X k ω ^ 2 ∂μ ≤ ∫ ω, X (k + K) ω ^ 2 ∂μ ∧
      ∫ ω, X (k + K) ω ^ 2 ∂μ ≤
        ∫ ω, X k ω ^ 2 ∂μ + w * ∑ j ∈ range K, ((s + k + j + 1) ^ 2)⁻¹ := by
    induction K with
    | zero => simp
    | succ K ih =>
      have h2 := integral_sq_mean_succ h hs (k + K)
      rw [Nat.cast_add, ← add_assoc] at h2
      rw [sum_range_succ, mul_add]
      exact ⟨ih.1.trans h2.1, h2.2.trans (by linarith [ih.2])⟩
  have h2 : Tendsto (fun K => ∫ ω, X (k + K) ω ^ 2 ∂μ) atTop (𝓝 (∫ ω, Θ ω ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B ^ 2)
      (fun K => (h.memLp_mean (k + K) 2).aestronglyMeasurable.pow 2) (integrable_const _)
      (fun K => ?_) ?_
    · filter_upwards [h.mean_bound (k + K)] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hω 2
    · filter_upwards [hΘ] with ω hω
      have h3 : Tendsto (fun K => k + K) atTop atTop :=
        tendsto_atTop_mono (fun K => Nat.le_add_left K k) tendsto_id
      exact (hω.comp h3).pow 2
  refine ⟨ge_of_tendsto' h2 fun K => (h1 K).1, le_of_tendsto' h2 fun K => (h1 K).2.trans ?_⟩
  have h3 : (0 : ℝ) < s + k := by positivity
  have h4 : (0 : ℝ) ≤ (s + k + K)⁻¹ := by positivity
  have h5 := mul_le_mul_of_nonneg_left ((sum_inv_sq_le h3 K).trans (sub_le_self _ h4)) hw
  linarith

end Path

section Collision

variable {E : Type*} [MeasurableSpace E]

 
noncomputable def collision (Q : Measure E) : ℝ≥0∞ :=
  (Q.prod Q) (Set.diagonal E)

 
theorem collision_eq_zero_iff [MeasurableEq E] (Q : Measure E) [SFinite Q] :
    collision Q = 0 ↔ ∀ z, Q {z} = 0 := by
  have h1 (y : E) : Prod.mk y ⁻¹' Set.diagonal E = {y} := by
    ext z
    simp [eq_comm]
  rw [collision, Measure.measure_prod_null measurableSet_diagonal]
  simp only [h1]
  refine ⟨fun h z => ?_, fun h => ae_of_all _ h⟩
  by_contra hz
  exact hz (measure_mono_null (Set.singleton_subset_iff.2 (by simpa using hz)) (ae_iff.1 h))

 
theorem prod_setOf_eq {ι : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (Q : Measure E) [SFinite Q] {c : E → ι} (hc : Measurable c) :
    (Q.prod Q) {p | c p.1 = c p.2} = ∑' j, Q (c ⁻¹' {j}) ^ 2 := by
  have hj (j : ι) : MeasurableSet (c ⁻¹' {j}) := hc (measurableSet_singleton j)
  have h1 : {p : E × E | c p.1 = c p.2} = ⋃ j, (c ⁻¹' {j}) ×ˢ (c ⁻¹' {j}) := by
    ext p
    simp [eq_comm]
  have h2 : Pairwise (Function.onFun Disjoint fun j => (c ⁻¹' {j}) ×ˢ (c ⁻¹' {j})) :=
    fun i j hij => Set.disjoint_left.2 fun p hp hq => hij (hp.1.symm.trans hq.1)
  rw [h1, measure_iUnion h2 fun j => (hj j).prod (hj j)]
  exact tsum_congr fun j => by rw [Measure.prod_prod, sq]



theorem lintegral_collision_le [StandardBorelSpace E] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (Q Q' : Kernel Ω E) [IsMarkovKernel Q] [IsMarkovKernel Q']
    (ν : Measure E) [IsProbabilityMeasure ν] (t : ℝ≥0∞)
    (h : ∀ A, MeasurableSet A → ∫⁻ ω, Q ω A ^ 2 ∂μ ≤ ∫⁻ ω, Q' ω A ^ 2 ∂μ + t * ν A) :
    ∫⁻ ω, collision (Q ω) ∂μ ≤ ∫⁻ ω, collision (Q' ω) ∂μ + t := by
  set c : ℕ → E → ℤ := fun m y => dyadicIndex m (embeddingReal E y) with hcdef
  have hc (m : ℕ) : Measurable (c m) :=
    (measurable_dyadicIndex m).comp (measurableEmbedding_embeddingReal E).measurable
  have hcj (m : ℕ) (j : ℤ) : MeasurableSet (c m ⁻¹' {j}) := hc m (measurableSet_singleton j)
  have hD (m : ℕ) : MeasurableSet {p : E × E | c m p.1 = c m p.2} :=
    measurableSet_eq_fun ((hc m).comp measurable_fst) ((hc m).comp measurable_snd)
  have hanti : Antitone fun m => {p : E × E | c m p.1 = c m p.2} :=
    fun i m him p hp => dyadicIndex_eq_of_le him hp
  have hinter : ⋂ m, {p : E × E | c m p.1 = c m p.2} = Set.diagonal E := by
    ext p
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_diagonal_iff]
    refine ⟨fun hp => (measurableEmbedding_embeddingReal E).injective ?_, fun hp m => by rw [hp]⟩
    have h1 : Tendsto (fun m : ℕ => ((2 : ℝ) ^ m)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    have h2 := ge_of_tendsto' h1 fun m => abs_sub_le_of_dyadicIndex_eq (hp m)
    exact (sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h2 (abs_nonneg _)))).symm
  have hlim (P : Kernel Ω E) [IsMarkovKernel P] :
      Tendsto (fun m => ∫⁻ ω, ((P ω).prod (P ω)) {p | c m p.1 = c m p.2} ∂μ) atTop
        (𝓝 (∫⁻ ω, collision (P ω) ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun m => ?_)
      (fun m => ae_of_all _ fun ω => prob_le_one) (by simp) (ae_of_all _ fun ω => ?_)
    · simpa only [Kernel.prod_apply] using (P ×ₖ P).measurable_coe (hD m)
    · have h1 := tendsto_measure_iInter_atTop (μ := (P ω).prod (P ω))
        (fun m => (hD m).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
      rwa [hinter] at h1
  refine le_of_tendsto_of_tendsto' (hlim Q) ((hlim Q').add_const t) fun m => ?_
  have hν : ∑' j, ν (c m ⁻¹' {j}) = 1 := by
    have h1 : Pairwise (Function.onFun Disjoint fun j => c m ⁻¹' {j}) :=
      fun i j hij => Set.disjoint_left.2 fun p hp hq => hij (hp.symm.trans hq)
    rw [← measure_iUnion h1 (hcj m), ← Set.preimage_iUnion, Set.iUnion_of_singleton,
      Set.preimage_univ, measure_univ]
  have hm (P : Kernel Ω E) (j : ℤ) : AEMeasurable (fun ω => P ω (c m ⁻¹' {j}) ^ 2) μ :=
    ((P.measurable_coe (hcj m j)).pow_const 2).aemeasurable
  simp only [prod_setOf_eq _ (hc m)]
  rw [lintegral_tsum (hm Q), lintegral_tsum (hm Q')]
  calc ∑' j, ∫⁻ ω, Q ω (c m ⁻¹' {j}) ^ 2 ∂μ
      ≤ ∑' j, (∫⁻ ω, Q' ω (c m ⁻¹' {j}) ^ 2 ∂μ + t * ν (c m ⁻¹' {j})) :=
        tsum_le_tsum fun j => h _ (hcj m j)
    _ = ∑' j, ∫⁻ ω, Q' ω (c m ⁻¹' {j}) ^ 2 ∂μ + t := by
        rw [tsum_add, ENNReal.tsum_mul_left, hν, mul_one]

theorem lintegral_sq_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (Q : Kernel Ω E) [IsMarkovKernel Q] {A : Set E} (hA : MeasurableSet A) :
    ∫⁻ ω, Q ω A ^ 2 ∂μ = ENNReal.ofReal (∫ ω, (Q ω).real A ^ 2 ∂μ) := by
  have hi : Integrable (fun ω => (Q ω).real A ^ 2) μ := by
    refine Integrable.of_bound
      ((Q.measurable_coe hA).ennreal_toReal.pow_const 2).aestronglyMeasurable 1
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ measureReal_nonneg measureReal_le_one
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => sq_nonneg _)]
  refine lintegral_congr fun ω => ?_
  rw [ENNReal.ofReal_pow measureReal_nonneg, ofReal_measureReal (measure_ne_top _ _)]

end Collision

section Harmonic

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a)



theorem integral_sq_posteriorMean_bounds (n : ℕ) (x : Fin n → E) {A : Set E}
    (hA : MeasurableSet A) (k : ℕ) :
    ∫ ω, (R.future n k (withStart x k ω)).real A ^ 2 ∂(continuation (R.future n) x) ≤
        ∫ ω, (R.posteriorMean ha n x ω).real A ^ 2 ∂(continuation (R.future n) x) ∧
      ∫ ω, (R.posteriorMean ha n x ω).real A ^ 2 ∂(continuation (R.future n) x) ≤
        ∫ ω, (R.future n k (withStart x k ω)).real A ^ 2 ∂(continuation (R.future n) x) +
          (R.opinion n x).real A * (a + n + k)⁻¹ := by
  set f : E → ℝ := A.indicator fun _ => 1 with hf
  have hfm : Measurable f := measurable_const.indicator hA
  have hB (y : E) : |f y| ≤ 1 := by
    by_cases hy : y ∈ A <;> simp [hf, hy]
  have hf2 : (fun y => f y ^ 2) = f := by
    funext y
    by_cases hy : y ∈ A <;> simp [hf, hy]
  have hX (k : ℕ) (ω : ℕ → E) :
      pathMean (R.future n) f x k ω = (R.future n k (withStart x k ω)).real A :=
    integral_indicator_one hA
  have hw : ∫ y, f y ^ 2 ∂(R.future n 0 (start x)) = (R.opinion n x).real A := by
    rw [R.future_zero, hf2]
    exact integral_indicator_one hA
  have hT : ∀ᵐ ω ∂(continuation (R.future n) x),
      Tendsto (fun k => pathMean (R.future n) f x k ω) atTop
        (𝓝 ((R.posteriorMean ha n x ω).real A)) := by
    filter_upwards [R.ae_posteriorMean_mass ha n x hA] with ω hω
    simpa only [hX] using hω.1
  have h1 := integral_sq_terminal_bounds
    ((R.harmonicSteps n).harmonicPath (by positivity) hfm hB x) (by positivity) hT k
  simp only [hX] at h1
  rwa [hw] at h1



theorem lintegral_collision_bounds (n : ℕ) (x : Fin n → E) (k : ℕ) :
    ∫⁻ ω, collision (R.future n k (withStart x k ω)) ∂(continuation (R.future n) x) ≤
        ∫⁻ ω, collision (R.posteriorMean ha n x ω) ∂(continuation (R.future n) x) ∧
      ∫⁻ ω, collision (R.posteriorMean ha n x ω) ∂(continuation (R.future n) x) ≤
        ∫⁻ ω, collision (R.future n k (withStart x k ω)) ∂(continuation (R.future n) x) +
          ENNReal.ofReal (a + n + k)⁻¹ := by
  set Q : Kernel (ℕ → E) E := (R.future n k).comap (withStart x k) (measurable_withStart x k)
    with hQ
  have h0 (A : Set E) (hA : MeasurableSet A) := integral_sq_posteriorMean_bounds R ha n x hA k
  constructor
  · have h1 := lintegral_collision_le (μ := continuation (R.future n) x) Q (R.posteriorMean ha n x)
      (R.opinion n x) 0 fun A hA => by
        rw [lintegral_sq_apply Q hA, lintegral_sq_apply (R.posteriorMean ha n x) hA, zero_mul,
          add_zero]
        exact ENNReal.ofReal_le_ofReal (h0 A hA).1
    rwa [add_zero] at h1
  · refine lintegral_collision_le (μ := continuation (R.future n) x) (R.posteriorMean ha n x) Q
      (R.opinion n x) (ENNReal.ofReal (a + n + k)⁻¹) fun A hA => ?_
    have hp : (0 : ℝ) ≤ (a + n + k)⁻¹ := by positivity
    rw [lintegral_sq_apply Q hA, lintegral_sq_apply (R.posteriorMean ha n x) hA,
      ← ofReal_measureReal (measure_ne_top (R.opinion n x) A), ← ENNReal.ofReal_mul hp,
      ← ENNReal.ofReal_add (integral_nonneg fun ω => sq_nonneg _) (by positivity), mul_comm]
    exact ENNReal.ofReal_le_ofReal (h0 A hA).2

omit [Nonempty E] in
theorem measurable_collision_future (n : ℕ) (x : Fin n → E) (k : ℕ) :
    Measurable fun ω => collision (R.future n k (withStart x k ω)) := by
  set Q : Kernel (ℕ → E) E := (R.future n k).comap (withStart x k) (measurable_withStart x k)
  have h1 := (Q ×ₖ Q).measurable_coe (measurableSet_diagonal (α := E))
  simp only [Kernel.prod_apply] at h1
  exact h1

theorem measurable_collision_posteriorMean (n : ℕ) (x : Fin n → E) :
    Measurable fun ω => collision (R.posteriorMean ha n x ω) := by
  have h1 := (R.posteriorMean ha n x ×ₖ R.posteriorMean ha n x).measurable_coe
    (measurableSet_diagonal (α := E))
  simp only [Kernel.prod_apply] at h1
  exact h1



theorem ae_posteriorMean_singleton_iff (n : ℕ) (x : Fin n → E) :
    (∀ᵐ ω ∂(continuation (R.future n) x), ∀ z, R.posteriorMean ha n x ω {z} = 0) ↔
      ∀ k, ∀ᵐ ω ∂(continuation (R.future n) x), ∀ z, R.future n k (withStart x k ω) {z} = 0 := by
  have h1 : (∀ᵐ ω ∂(continuation (R.future n) x), ∀ z, R.posteriorMean ha n x ω {z} = 0) ↔
      ∫⁻ ω, collision (R.posteriorMean ha n x ω) ∂(continuation (R.future n) x) = 0 := by
    rw [lintegral_eq_zero_iff (measurable_collision_posteriorMean R ha n x)]
    exact eventually_congr (ae_of_all _ fun ω => (collision_eq_zero_iff _).symm)
  have h2 (k : ℕ) : (∀ᵐ ω ∂(continuation (R.future n) x),
      ∀ z, R.future n k (withStart x k ω) {z} = 0) ↔
        ∫⁻ ω, collision (R.future n k (withStart x k ω)) ∂(continuation (R.future n) x) = 0 := by
    rw [lintegral_eq_zero_iff (measurable_collision_future R n x k)]
    exact eventually_congr (ae_of_all _ fun ω => (collision_eq_zero_iff _).symm)
  rw [h1]
  simp only [h2]
  refine ⟨fun h k => le_antisymm ((lintegral_collision_bounds R ha n x k).1.trans h.le) zero_le,
    fun h => le_antisymm ?_ zero_le⟩
  have h3 : Tendsto (fun k : ℕ => ENNReal.ofReal (a + n + k)⁻¹) atTop (𝓝 0) := by
    have h4 : Tendsto (fun k : ℕ => (a + n + k)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
    have h5 := (ENNReal.continuous_ofReal.tendsto 0).comp h4
    rwa [ENNReal.ofReal_zero] at h5
  refine ge_of_tendsto' h3 fun k => (lintegral_collision_bounds R ha n x k).2.trans_eq ?_
  rw [h k, zero_add]




theorem ae_posteriorMean_singleton_iff_smoothing (n : ℕ) (x : Fin n → E) :
    (∀ᵐ ω ∂(continuation (R.future n) x), ∀ z, R.posteriorMean ha n x ω {z} = 0) ↔
      (∀ z, R.opinion n x {z} = 0) ∧ ∀ k, ∀ᵐ ω ∂(continuation (R.future n) x),
        ∀ z, R.futureSmoothing n k (withStart x k ω, ω k) {z} = 0 := by
  have h0 (ω : ℕ → E) : R.future n 0 (withStart x 0 ω) = R.opinion n x := by
    rw [← R.future_zero]
    exact congrArg _ (Prod.ext rfl (Subsingleton.elim _ _))
  have hstep (k : ℕ) (ω : ℕ → E) (z : E) : R.future n (k + 1) (withStart x (k + 1) ω) {z} = 0 ↔
      R.future n k (withStart x k ω) {z} = 0 ∧
        R.futureSmoothing n k (withStart x k ω, ω k) {z} = 0 := by
    have hp : (1 : ℝ) < a + n + k + 1 := by
      have h1 : (0 : ℝ) < a + n + k := by positivity
      linarith
    have h1 : (a + n + k + 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
    have h2 : (0 : ℝ) < (a + n + k + 1)⁻¹ := by positivity
    rw [withStart_succ, (R.harmonicSteps n).update, add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, add_eq_zero, mul_eq_zero, mul_eq_zero,
      ENNReal.ofReal_eq_zero, ENNReal.ofReal_eq_zero, or_iff_right (by linarith),
      or_iff_right (by linarith)]
  rw [ae_posteriorMean_singleton_iff]
  constructor
  · intro h
    refine ⟨?_, fun k => ?_⟩
    · obtain ⟨ω, hω⟩ := (h 0).exists
      rwa [h0] at hω
    · filter_upwards [h (k + 1)] with ω hω z
      exact ((hstep k ω z).1 (hω z)).2
  · rintro ⟨h1, h2⟩ k
    induction k with
    | zero => exact ae_of_all _ fun ω => by rwa [h0]
    | succ k ih =>
      filter_upwards [ih, h2 k] with ω h3 h4 z
      exact (hstep k ω z).2 ⟨h3 z, h4 z⟩

end Harmonic



theorem RefiningPartition.ae_posteriorMean_singleton {E : Type u} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {J : Type*} [Countable J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {Q₀ : Measure E} [IsProbabilityMeasure Q₀]
    (𝒜 : RefiningPartition Q₀ J) {a : ℝ} (ha : 0 < a) (hQ : ∀ z, Q₀ {z} = 0) (n : ℕ)
    (x : Fin n → E) :
    ∀ᵐ ω ∂(continuation ((𝒜.rule ha).future n) x),
      ∀ z, (𝒜.rule ha).posteriorMean ha n x ω {z} = 0 := by
  refine (ae_posteriorMean_singleton_iff (𝒜.rule ha) ha n x).2 fun k => ae_of_all _ fun ω z => ?_
  rw [𝒜.future_eq_withDensity ha]
  exact withDensity_absolutelyContinuous _ _ (hQ z)

section Grid

variable {Q₀ : Measure ℝ} [IsProbabilityMeasure Q₀] {J : ℕ → ℕ} {a : ℝ}

 
theorem refining_grid_terminal_singleton (ha : 0 < a) (hQ : volume ≪ Q₀) (hQ' : Q₀ ≪ volume)
    (hJ : Monotone J) (n : ℕ) (x : Fin n → ℝ) :
    ∀ᵐ ω ∂(continuation (((dyadicGrid hQ hJ).rule ha).future n) x),
      ∀ z, (((dyadicGrid hQ hJ).rule ha).occupation (joinedPath x ω) : Measure ℝ) {z} = 0 := by
  filter_upwards [((dyadicGrid hQ hJ).rule ha).occupation_eq_posteriorMean ha n x,
    (dyadicGrid hQ hJ).ae_posteriorMean_singleton ha (fun z => hQ' Real.volume_singleton) n x]
    with ω h1 h2
  rwa [h1]




theorem refining_grid_terminal_type (ha : 0 < a) (hQ : volume ≪ Q₀) (hQ' : Q₀ ≪ volume)
    (hJ : Monotone J) (n : ℕ) (x : Fin n → ℝ) :
    ((Summable fun i : ℕ => (cellWidth J i * (a + i + 1) ^ 2)⁻¹) ∧
      ∀ᵐ ω ∂(continuation (((dyadicGrid hQ hJ).rule ha).future n) x),
        (((dyadicGrid hQ hJ).rule ha).occupation (joinedPath x ω) : Measure ℝ) ≪ volume) ∨
    ((¬ Summable fun i : ℕ => (cellWidth J i * (a + i + 1) ^ 2)⁻¹) ∧
      ∀ᵐ ω ∂(continuation (((dyadicGrid hQ hJ).rule ha).future n) x),
        (((dyadicGrid hQ hJ).rule ha).occupation (joinedPath x ω) : Measure ℝ) ⟂ₘ volume ∧
          ∀ z, (((dyadicGrid hQ hJ).rule ha).occupation (joinedPath x ω) : Measure ℝ) {z} = 0) := by
  by_cases hs : Summable fun i : ℕ => (cellWidth J i * (a + i + 1) ^ 2)⁻¹
  · exact Or.inl ⟨hs, (refining_grid_terminal_density_iff ha hQ hQ' hJ n x).2 hs⟩
  · refine Or.inr ⟨hs, ?_⟩
    filter_upwards [refining_grid_terminal_singular ha hQ hQ' hJ hs n x,
      refining_grid_terminal_singleton ha hQ hQ' hJ n x] with ω h1 h2
    exact ⟨h1.1, h2⟩

end Grid

end CovarianceLoss.Intervention

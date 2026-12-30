import CovarianceLoss.Intervention.Coverage
import CovarianceLoss.Intervention.FrozenForecast
import CovarianceLoss.Intervention.HilbertCoverage
import CovarianceLoss.Intervention.ProjectionTail
import CovarianceLoss.SpectralCollapse.GainRecursion


















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling CovarianceLoss.JointPath
open scoped ENNReal Topology RealInnerProductSpace

universe u

section Variance

variable {E H : Type*} [MeasurableSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {q : Measure E} [IsProbabilityMeasure q] {Φ : E → H}

 
theorem featureVariance_add_norm_sq (hΦ : MemLp Φ 2 q) (c : H) :
    featureVariance q Φ + ‖∫ y, Φ y ∂q - c‖ ^ 2 = ∫ y, ‖Φ y - c‖ ^ 2 ∂q := by
  have hi : Integrable Φ q := hΦ.integrable (by norm_num)
  have h1 (y : E) : ‖Φ y - c‖ ^ 2 = ‖Φ y‖ ^ 2 - 2 * ⟪c, Φ y⟫ + ‖c‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have h2 : Integrable (fun y => ‖Φ y‖ ^ 2) q := hΦ.norm.integrable_sq
  have h3 : Integrable (fun y => 2 * ⟪c, Φ y⟫) q := (hi.const_inner c).const_mul 2
  have h4 : Integrable (fun y => ‖Φ y‖ ^ 2 - 2 * ⟪c, Φ y⟫) q := h2.sub h3
  simp only [h1]
  rw [integral_add h4 (integrable_const _), integral_sub h2 h3, integral_const_mul,
    integral_inner hi, integral_const, probReal_univ, one_smul, featureVariance,
    norm_sub_sq_real, real_inner_comm]
  ring

end Variance

section Moves

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {R : HarmonicRule E a} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ : E → H} {B : ℝ} {w : ℕ → ℝ}



def MovesAtMost (R : HarmonicRule E a) (Φ : E → H) (w : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → E) (y : E), ∫ z, ‖Φ z - Φ y‖ ^ 2 ∂(R.smoothing n (x, y)) ≤ w n ^ 2

omit [InnerProductSpace ℝ H] in
 
theorem MovesAtMost.of_le (h : MovesAtMost R Φ w) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {g : E → F}
    {C : ℝ} (hg : ∀ y z, ‖g z - g y‖ ≤ C * ‖Φ z - Φ y‖) :
    MovesAtMost R g fun n => C * w n := fun n x y => by
  have hi : Integrable (fun z => ‖Φ z - Φ y‖ ^ 2) (R.smoothing n (x, y)) :=
    ((memLp_two_of_norm_le hΦ hB _).sub (memLp_const _)).norm.integrable_sq
  calc ∫ z, ‖g z - g y‖ ^ 2 ∂(R.smoothing n (x, y))
      ≤ ∫ z, C ^ 2 * ‖Φ z - Φ y‖ ^ 2 ∂(R.smoothing n (x, y)) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _) (hi.const_mul _)
          (ae_of_all _ fun z => ?_)
        beta_reduce
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hg y z) 2
    _ ≤ (C * w n) ^ 2 := by
        rw [integral_const_mul, mul_pow]
        exact mul_le_mul_of_nonneg_left (h n x y) (sq_nonneg C)

variable [CompleteSpace H]

 
theorem MovesAtMost.featureVariance_le (h : MovesAtMost R Φ w) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (n : ℕ) (x : Fin n → E) (y : E) :
    featureVariance (R.smoothing n (x, y)) Φ ≤ w n ^ 2 := by
  have h1 := featureVariance_add_norm_sq (memLp_two_of_norm_le hΦ hB (R.smoothing n (x, y))) (Φ y)
  linarith [h n x y, sq_nonneg ‖∫ z, Φ z ∂(R.smoothing n (x, y)) - Φ y‖]

 
theorem MovesAtMost.norm_displacement_le (h : MovesAtMost R Φ w) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (hw : ∀ n, 0 ≤ w n) (n : ℕ) (x : Fin n → E) (y : E) :
    ‖R.displacement Φ n x y‖ ≤ w n := by
  have h1 := featureVariance_add_norm_sq (memLp_two_of_norm_le hΦ hB (R.smoothing n (x, y))) (Φ y)
  have h2 := featureVariance_nonneg hΦ hB (R.smoothing n (x, y))
  refine le_of_sq_le_sq ?_ (hw n)
  change ‖∫ z, Φ z ∂(R.smoothing n (x, y)) - Φ y‖ ^ 2 ≤ _
  linarith [h n x y]

 
theorem MovesAtMost.stepDeficit_le (h : MovesAtMost R Φ w) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (n k : ℕ) (z : History (Fin n → E) E k) :
    R.stepDeficit Φ n k z ≤ w (n + k) ^ 2 := by
  have h1 : R.stepDeficit Φ n k z ≤ ∫ _y, w (n + k) ^ 2 ∂(R.future n k z) :=
    integral_mono_of_nonneg (ae_of_all _ fun y => featureVariance_nonneg hΦ hB _)
      (integrable_const _) (ae_of_all _ fun y => h.featureVariance_le hΦ hB (n + k) _ y)
  rwa [integral_const, probReal_univ, one_smul] at h1



theorem MovesAtMost.featureLoss_le (h : MovesAtMost R Φ w) (ha : 0 ≤ a)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) {n : ℕ} {v : ℝ}
    (hv : ∀ i, n ≤ i → w i ^ 2 ≤ v) (x : Fin n → E) :
    R.featureLoss Φ n x ≤ n * v / (a + n + 1) := by
  have hv0 : 0 ≤ v := (sq_nonneg _).trans (hv n le_rfl)
  set μ := continuation (R.future n) x with hμ
  set d : ℕ → ℝ := fun k => ∫ y, R.stepDeficit Φ n k (withStart x k y) ∂μ with hd
  have hd0 (k : ℕ) : 0 ≤ d k := integral_nonneg fun y => stepDeficit_nonneg R hΦ hB n k _
  have hd1 (k : ℕ) : d k ≤ v := by
    have h1 : d k ≤ ∫ _y, v ∂μ := integral_mono_of_nonneg
      (ae_of_all _ fun y => stepDeficit_nonneg R hΦ hB n k _) (integrable_const _)
      (ae_of_all _ fun y => (h.stepDeficit_le hΦ hB n k _).trans (hv _ (Nat.le_add_right n k)))
    rwa [integral_const, probReal_univ, one_smul] at h1
  have h3 : R.featureLoss Φ n x = n * ∑' k : ℕ, d k / ((a + n + k + 1) * (a + n + k + 2)) := rfl
  have h4 (K : ℕ) : ∑ k ∈ range K, d k / ((a + n + k + 1) * (a + n + k + 2)) ≤
      v / (a + n + 1) := by
    calc ∑ k ∈ range K, d k / ((a + n + k + 1) * (a + n + k + 2))
        ≤ ∑ k ∈ range K, v * (1 / ((a + n + k + 1) * (a + n + k + 2))) := by
          refine sum_le_sum fun k _ => ?_
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (hd1 k) (by positivity)
      _ = v * (1 / (a + n + 1) - 1 / (a + n + K + 1)) := by
          rw [← mul_sum, sum_range_inv_mul (by positivity)]
      _ ≤ v * (1 / (a + n + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ hv0
          have h5 : 0 ≤ 1 / (a + n + K + 1) := by positivity
          linarith
      _ = v / (a + n + 1) := mul_one_div _ _
  rw [h3, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_range_le
    (fun k => div_nonneg (hd0 k) (by positivity)) h4) n.cast_nonneg

 
theorem MovesAtMost.eventually_featureLoss_le (h : MovesAtMost R Φ w) (ha : 0 ≤ a)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (hw : Tendsto w atTop (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → E, R.featureLoss Φ n x ≤ ε := by
  have h1 : Tendsto (fun n => w n ^ 2) atTop (𝓝 0) := by simpa using hw.pow 2
  filter_upwards [eventually_forall_ge_atTop.2 (h1.eventually_le_const hε)] with n hn x
  refine (h.featureLoss_le ha hΦ hB hn x).trans ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hε.le ha]

theorem MovesAtMost.tendsto_featureLoss (h : MovesAtMost R Φ w) (ha : 0 ≤ a)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (hw : Tendsto w atTop (𝓝 0)) (ω : ℕ → E) :
    Tendsto (fun n => R.featureLoss Φ n (samplePrefix n ω)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [h.eventually_featureLoss_le ha hΦ hB hw (half_pos hε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Mixture.featureLoss_nonneg R ha hΦ hB n _)]
  linarith [hn (samplePrefix n ω)]



theorem MovesAtMost.norm_centering_le (h : MovesAtMost R Φ w) (ha : 0 ≤ a)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (hw : ∀ n, 0 ≤ w n) {n : ℕ} (hn : 0 < n)
    (ω : ℕ → E) :
    ‖∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) - empiricalMean Φ n (samplePrefix n ω)‖ ≤
      (2 * a * B + ∑ i ∈ range n, w i) / (a + n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have han : 0 < a + n := by positivity
  have h1 := R.telescoped_centering ha hΦ hB n ω
  have h2 : ‖∫ y, Φ y ∂(R.opinion 0 (samplePrefix 0 ω)) - empiricalMean Φ n (samplePrefix n ω)‖ ≤
      2 * B := by
    have h3 := norm_integral_le_of_norm_le_const (μ := R.opinion 0 (samplePrefix 0 ω))
      (ae_of_all _ hB)
    rw [probReal_univ, mul_one] at h3
    exact (norm_sub_le _ _).trans (by linarith [norm_empiricalMean_le hB hn (samplePrefix n ω)])
  rw [le_div_iff₀ han, mul_comm, ← Real.norm_of_nonneg han.le, ← norm_smul, h1]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg ha]
    nlinarith
  · exact (norm_sum_le _ _).trans
      (sum_le_sum fun i _ => h.norm_displacement_le hΦ hB hw i _ _)

 
theorem MovesAtMost.tendsto_centering (h : MovesAtMost R Φ w) (ha : 0 ≤ a)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (hw : ∀ n, 0 ≤ w n)
    (hs : Tendsto (fun n : ℕ => (∑ i ∈ range n, w i) / n) atTop (𝓝 0)) (ω : ℕ → E) :
    Tendsto (fun n : ℕ => ∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
      empiricalMean Φ n (samplePrefix n ω)) atTop (𝓝 0) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (ω 0))
  have h1 : Tendsto (fun n : ℕ => 2 * a * B / n + (∑ i ∈ range n, w i) / n) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 * a * B)).add hs
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine (h.norm_centering_le ha hΦ hB hw hn ω).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_left
    (add_nonneg (by positivity) (sum_nonneg fun i _ => hw i)) hn' (by linarith)

omit [MeasurableSpace E] [CompleteSpace H] [InnerProductSpace ℝ H] [NormedAddCommGroup H] in
 
theorem exists_samplePrefix_eq {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    ∃ ω : ℕ → E, samplePrefix n ω = x :=
  ⟨fun i => if h : i < n then x ⟨i, h⟩ else x ⟨0, hn⟩, funext fun i => dite_eq_left i.2⟩



theorem MovesAtMost.eventually_sqrt_centering_le (h : MovesAtMost R Φ w) (ha : 0 ≤ a)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (hw : ∀ n, 0 ≤ w n)
    (hs : Tendsto (fun n : ℕ => (∑ i ∈ range n, w i) / √n) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → E,
      √n * ‖∫ y, Φ y ∂(R.opinion n x) - empiricalMean Φ n x‖ ≤ ε := by
  have h1 : Tendsto (fun n : ℕ => 2 * a * |B| / √n + (∑ i ∈ range n, w i) / √n) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => 2 * a * |B| / √n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using h2.add hs
  filter_upwards [h1.eventually_le_const hε, eventually_gt_atTop 0] with n hn hn0 x
  obtain ⟨ω, rfl⟩ := exists_samplePrefix_eq hn0 x
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have h3 := h.norm_centering_le ha hΦ (fun y => (hB y).trans (le_abs_self B)) hw hn0 ω
  refine le_trans ?_ hn
  refine (mul_le_mul_of_nonneg_left h3 hsn.le).trans ?_
  rw [← add_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hsn]
  have h4 : 0 ≤ 2 * a * |B| + ∑ i ∈ range n, w i :=
    add_nonneg (by positivity) (sum_nonneg fun i _ => hw i)
  have h5 : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn'.le
  nlinarith [mul_nonneg h4 ha]

end Moves

section Consistency

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {R : HarmonicRule E a} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ : E → H} {B : ℝ} {w : ℕ → ℝ}
  (P : Measure E) [IsProbabilityMeasure P]

 
theorem MovesAtMost.ae_tendsto_opinion {g : E → ℝ} (h : MovesAtMost R g w) (ha : 0 ≤ a)
    (hg : Measurable g) {C : ℝ} (hC : ∀ y, |g y| ≤ C) (hw : ∀ n, 0 ≤ w n)
    (hs : Tendsto (fun n : ℕ => (∑ i ∈ range n, w i) / n) atTop (𝓝 0)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => ∫ y, g y ∂(R.opinion n (samplePrefix n ω))) atTop (𝓝 (∫ y, g y ∂P)) := by
  filter_upwards [empiricalFeature_iid P hg
    (Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hC))] with ω hω
  have h1 := (h.tendsto_centering ha hg.stronglyMeasurable hC hw hs ω).add hω.1
  rw [zero_add] at h1
  refine h1.congr fun n => ?_
  have h2 : empiricalMean g n (samplePrefix n ω) = (n : ℝ)⁻¹ • ∑ i ∈ range n, g (ω i) := by
    rw [empiricalMean, sum_range]
    rfl
  rw [h2, sub_add_cancel]

omit [MeasurableSpace E] in
 
theorem exists_le_of_mem_coordinateTests (hB : ∀ y, ‖Φ y‖ ≤ B) {U : ℕ → Submodule ℝ H}
    [∀ j, FiniteDimensional ℝ (U j)] {g : E → ℝ} (hg : g ∈ coordinateTests Φ U) :
    ∃ C, 0 ≤ C ∧ ∀ y z, ‖g z - g y‖ ≤ C * ‖Φ z - Φ y‖ := by
  have hin (x : H) (hx : ‖x‖ = 1) (y z : E) : |⟪Φ z, x⟫ - ⟪Φ y, x⟫| ≤ ‖Φ z - Φ y‖ := by
    rw [← inner_sub_left]
    simpa only [hx, mul_one] using abs_real_inner_le_norm (Φ z - Φ y) x
  have hle (x : H) (hx : ‖x‖ = 1) (y : E) : |⟪Φ y, x⟫| ≤ B := by
    have h := abs_real_inner_le_norm (Φ y) x
    rw [hx, mul_one] at h
    exact h.trans (hB y)
  rcases hg with ⟨j, rfl⟩ | hg | hg
  · refine ⟨2 * |B|, by positivity, fun y z => ?_⟩
    beta_reduce
    set S : E → H := fun y => Φ y - (U j).starProjection (Φ y) with hS
    have h1 (y : E) : ‖S y‖ ≤ |B| :=
      (norm_sub_starProjection_le (U j) (Φ y)).trans ((hB y).trans (le_abs_self B))
    have h2 : ‖S z - S y‖ ≤ ‖Φ z - Φ y‖ := by
      have h3 : S z - S y = (Φ z - Φ y) - (U j).starProjection (Φ z - Φ y) := by
        rw [hS, map_sub]
        exact sub_sub_sub_comm _ _ _ _
      rw [h3]
      exact norm_sub_starProjection_le (U j) _
    change |‖S z‖ ^ 2 - ‖S y‖ ^ 2| ≤ _
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith [h1 y, h1 z]) ((abs_norm_sub_norm_le _ _).trans h2)
      (abs_nonneg _) (by positivity)
  · obtain ⟨j, k, rfl⟩ := Set.mem_iUnion.1 hg
    exact ⟨1, one_pos.le, fun y z => by
      rw [one_mul]
      exact hin _ ((stdOrthonormalBasis ℝ (U j)).orthonormal.1 k) y z⟩
  · obtain ⟨j, k, rfl⟩ := Set.mem_iUnion.1 hg
    refine ⟨2 * |B|, by positivity, fun y z => ?_⟩
    beta_reduce
    set e : H := (stdOrthonormalBasis ℝ (U j) k.1 : H)
    set f : H := (stdOrthonormalBasis ℝ (U j) k.2 : H)
    have he : ‖e‖ = 1 := (stdOrthonormalBasis ℝ (U j)).orthonormal.1 k.1
    have hf : ‖f‖ = 1 := (stdOrthonormalBasis ℝ (U j)).orthonormal.1 k.2
    have h1 : ⟪Φ z, e⟫ * ⟪Φ z, f⟫ - ⟪Φ y, e⟫ * ⟪Φ y, f⟫ =
        (⟪Φ z, e⟫ - ⟪Φ y, e⟫) * ⟪Φ z, f⟫ + ⟪Φ y, e⟫ * (⟪Φ z, f⟫ - ⟪Φ y, f⟫) := by ring
    rw [h1, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h2 := mul_le_mul (hin e he y z) ((hle f hf z).trans (le_abs_self B)) (abs_nonneg _)
      (norm_nonneg _)
    have h3 := mul_le_mul ((hle e he y).trans (le_abs_self B)) (hin f hf y z) (abs_nonneg _)
      (abs_nonneg _)
    linarith

variable [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

 
theorem MovesAtMost.ae_tendsto_traceNorm (h : MovesAtMost R Φ w) (ha : 0 ≤ a)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (hw : ∀ n, 0 ≤ w n)
    (hs : Tendsto (fun n : ℕ => (∑ i ∈ range n, w i) / n) atTop (𝓝 0)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n => traceNorm
      (featureCovariance (R.opinion n (samplePrefix n ω)) Φ - featureCovariance P Φ))
        atTop (𝓝 0) := by
  obtain ⟨U, -, hfin, hU⟩ := exists_projections H
  filter_upwards [(ae_ball_iff (countable_coordinateTests Φ U)).2 fun g hg => by
    obtain ⟨hgm, G, hG⟩ := of_mem_coordinateTests hΦ hB hg
    obtain ⟨C, hC0, hC⟩ := exists_le_of_mem_coordinateTests hB hg
    refine (h.of_le hΦ hB hC).ae_tendsto_opinion P ha hgm hG (fun n => mul_nonneg hC0 (hw n)) ?_
    simpa only [← mul_sum, mul_div_assoc, mul_zero] using hs.const_mul C] with ω hω
  exact tendsto_traceNorm_of_coordinates hΦ hB U hU hω

end Consistency

section Calibration

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  {R : HarmonicRule E a} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}
  {B : ℝ} {w : ℕ → ℝ} (P : Measure E) [IsProbabilityMeasure P]




theorem MovesAtMost.calibrated (h : MovesAtMost R Φ w) (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (hw : ∀ n, 0 ≤ w n) (hw0 : Tendsto w atTop (𝓝 0))
    (hs : Tendsto (fun n : ℕ => (∑ i ∈ range n, w i) / √n) atTop (𝓝 0)) : Calibrated R P Φ := by
  have hces : Tendsto (fun n : ℕ => (∑ i ∈ range n, w i) / n) atTop (𝓝 0) :=
    hw0.cesaro.congr fun n => by rw [div_eq_inv_mul]
  refine calibrated_of_ae R ha hΦ hB (h.ae_tendsto_traceNorm P ha.le hΦ hB hw hces)
    (ae_of_all _ (h.tendsto_featureLoss ha.le hΦ hB hw0))
    (tendstoInMeasure_of_tendsto_ae
      (fun n => (Mixture.memLp_centering R hΦ hB n).aestronglyMeasurable)
      (ae_of_all _ fun ω => ?_))
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [h.eventually_sqrt_centering_le ha.le hΦ hB hw hs (half_pos hε)] with n hn
  rw [Pi.zero_apply, dist_zero_right, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  linarith [hn (samplePrefix n ω)]

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
 
theorem MovesAtMost.integral_sq_centredSum_le (h : MovesAtMost R Φ w) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (hw : ∀ n, 0 ≤ w n) (n : ℕ) :
    ∫ ω, ‖centredSum P (R.displacement Φ) n ω‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      ∑ i ∈ range n, w i ^ 2 := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (Classical.arbitrary E))
  refine (SpectralCollapse.integral_sq_centredSum_le (c := fun i => min (w i) (2 * B))
    (R.stronglyMeasurable_displacement hΦ) (fun i => min_le_right _ _)
    (fun i x y => le_min (h.norm_displacement_le hΦ hB hw i x y)
      (R.norm_displacement_le hB i x y)) n).trans (sum_le_sum fun i _ => ?_)
  exact pow_le_pow_left₀ (le_min (hw i) (by positivity)) (min_le_left _ _) 2

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in


theorem MovesAtMost.integral_sq_centering_le (h : MovesAtMost R Φ w) (ha : 0 ≤ a)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (hw : ∀ n, 0 ≤ w n) {b : ℕ → ℝ}
    (hb : ∀ (n : ℕ) (x : Fin n → E), ‖nextMean P (R.displacement Φ) n x‖ ≤ b n) {n : ℕ}
    (hn : 0 < n) :
    ∫ ω, ‖√n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean Φ n (samplePrefix n ω))‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      2 * ((2 * a * B + ∑ i ∈ range n, b i) / √n) ^ 2 + 2 * ((∑ i ∈ range n, w i ^ 2) / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hSi : Integrable (fun ω => ‖centredSum P (R.displacement Φ) n ω‖ ^ 2)
      (Measure.infinitePi fun _ : ℕ => P) :=
    ((boundedMartingale_centredSum (R.stronglyMeasurable_displacement hΦ)
      (R.norm_displacement_le hB)).memLp n 2).norm.integrable_sq
  have hpt (ω : ℕ → E) : ‖√n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
      empiricalMean Φ n (samplePrefix n ω))‖ ^ 2 ≤
        2 * ((2 * a * B + ∑ i ∈ range n, b i) / √n) ^ 2 +
          2 / n * ‖centredSum P (R.displacement Φ) n ω‖ ^ 2 := by
    have h1 := R.norm_centering_le (P := P) ha hΦ hB hn ω
    have h2 : ‖∑ i ∈ range n, nextMean P (R.displacement Φ) i (samplePrefix i ω)‖ ≤
        ∑ i ∈ range n, b i :=
      (norm_sum_le _ _).trans (sum_le_sum fun i _ => hb i _)
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hsn.le) (norm_nonneg _)), ← mul_add,
      norm_smul (√(n : ℝ))⁻¹, Real.norm_of_nonneg (inv_nonneg.2 hsn.le)] at h1
    have h3 := h1.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (add_le_add_right h2 (a * (2 * B))) (inv_nonneg.2 hsn.le)) _)
    have h4 : (√(n : ℝ))⁻¹ ^ 2 = (n : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hn'.le]
    generalize ‖centredSum P (R.displacement Φ) n ω‖ = s at h3 ⊢
    generalize ∑ i ∈ range n, b i = d at h3 ⊢
    refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans ?_
    have h5 : ((2 * a * B + d) / √(n : ℝ)) ^ 2 = (n : ℝ)⁻¹ * (a * (2 * B) + d) ^ 2 := by
      rw [div_eq_inv_mul, mul_pow, h4]
      ring
    have h6 : 2 / (n : ℝ) * s ^ 2 = 2 * ((√(n : ℝ))⁻¹ * s) ^ 2 := by
      rw [mul_pow, h4]
      ring
    have h7 : (n : ℝ)⁻¹ * (a * (2 * B) + d) ^ 2 = ((√(n : ℝ))⁻¹ * (a * (2 * B) + d)) ^ 2 := by
      rw [mul_pow, h4]
    rw [h5, h6, h7]
    nlinarith [sq_nonneg ((√(n : ℝ))⁻¹ * (a * (2 * B) + d) - (√(n : ℝ))⁻¹ * s)]
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _)
    ((integrable_const _).add (hSi.const_mul _)) (ae_of_all _ hpt)).trans ?_
  rw [integral_add' (integrable_const _) (hSi.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul]
  have h8 := mul_le_mul_of_nonneg_left (h.integral_sq_centredSum_le P hΦ hB hw n)
    (by positivity : (0 : ℝ) ≤ 2 / n)
  have h9 : 2 / (n : ℝ) * ∑ i ∈ range n, w i ^ 2 = 2 * ((∑ i ∈ range n, w i ^ 2) / n) := by ring
  linarith

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in


theorem MovesAtMost.tendsto_integral_sq_centering (h : MovesAtMost R Φ w) (ha : 0 ≤ a)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (hw : ∀ n, 0 ≤ w n)
    (hw0 : Tendsto w atTop (𝓝 0)) {b : ℕ → ℝ}
    (hb : ∀ (n : ℕ) (x : Fin n → E), ‖nextMean P (R.displacement Φ) n x‖ ≤ b n)
    (hs : Tendsto (fun n : ℕ => (∑ i ∈ range n, b i) / √n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ∫ ω, ‖√n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
      empiricalMean Φ n (samplePrefix n ω))‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P))
        atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (2 * a * B + ∑ i ∈ range n, b i) / √n) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => 2 * a * B / √n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [add_div, add_zero] using h2.add hs
  have h3 : Tendsto (fun n : ℕ => (∑ i ∈ range n, w i ^ 2) / n) atTop (𝓝 0) := by
    have h4 : Tendsto (fun n => w n ^ 2) atTop (𝓝 0) := by simpa using hw0.pow 2
    exact h4.cesaro.congr fun n => by rw [div_eq_inv_mul]
  have h5 : Tendsto (fun n : ℕ => 2 * ((2 * a * B + ∑ i ∈ range n, b i) / √n) ^ 2 +
      2 * ((∑ i ∈ range n, w i ^ 2) / n)) atTop (𝓝 0) := by
    simpa using ((h1.pow 2).const_mul 2).add (h3.const_mul 2)
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun ω => sq_nonneg _) ?_ h5
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact h.integral_sq_centering_le P ha hΦ hB hw hb hn




theorem MovesAtMost.calibrated_of_drift (h : MovesAtMost R Φ w) (ha : 0 < a)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (hw : ∀ n, 0 ≤ w n)
    (hw0 : Tendsto w atTop (𝓝 0)) {b : ℕ → ℝ}
    (hb : ∀ (n : ℕ) (x : Fin n → E), ‖nextMean P (R.displacement Φ) n x‖ ≤ b n)
    (hs : Tendsto (fun n : ℕ => (∑ i ∈ range n, b i) / √n) atTop (𝓝 0)) : Calibrated R P Φ := by
  have hces : Tendsto (fun n : ℕ => (∑ i ∈ range n, w i) / n) atTop (𝓝 0) :=
    hw0.cesaro.congr fun n => by rw [div_eq_inv_mul]
  exact calibrated_of_ae R ha hΦ hB (h.ae_tendsto_traceNorm P ha.le hΦ hB hw hces)
    (ae_of_all _ (h.tendsto_featureLoss ha.le hΦ hB hw0))
    (tendstoInMeasure_of_tendsto_integral_sq (Mixture.memLp_centering R hΦ hB)
      (h.tendsto_integral_sq_centering P ha.le hΦ hB hw hw0 hb hs))

end Calibration

end CovarianceLoss.Intervention

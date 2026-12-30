import CovarianceLoss.Intervention.DyadicComparison
import CovarianceLoss.Intervention.ExactMeanSquare















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

universe u

section Nested

variable {E : Type u} [MeasurableSpace E] {P Q₀ : Measure E} [IsProbabilityMeasure Q₀]
  {K : ℕ → Kernel E E} [∀ i, IsMarkovKernel (K i)] {a B : ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ : E → H}

 
noncomputable def featureDisplacement (K : ℕ → Kernel E E) (Φ : E → H) (i : ℕ) (y : E) : H :=
  ∫ z, Φ z ∂(K i y) - Φ y

theorem displacement_nestedRule (ha : 0 < a) (hK : NestedKernels Q₀ K) (i : ℕ) (x : Fin i → E)
    (y : E) : (nestedRule ha hK).displacement Φ i x y = featureDisplacement K Φ i y :=
  rfl

 
theorem centering_decomposition (ha : 0 < a) (hK : NestedKernels Q₀ K) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) {n : ℕ} (hn : 0 < n) (ω : ℕ → E) :
    (a + n) • (∫ y, Φ y ∂((nestedRule ha hK).opinion n (samplePrefix n ω)) -
        empiricalMean Φ n (samplePrefix n ω)) =
      a • (∫ y, Φ y ∂Q₀ - ∫ y, Φ y ∂P) + ∑ i ∈ range n, ∫ y, featureDisplacement K Φ i y ∂P +
        ∑ i ∈ range n, (featureDisplacement K Φ i (ω i) - ∫ y, featureDisplacement K Φ i y ∂P -
          (a / n) • (Φ (ω i) - ∫ y, Φ y ∂P)) := by
  have h1 := (nestedRule ha hK).telescoped_centering ha.le hΦ hB n ω
  have h2 := smul_empiricalMean_samplePrefix Φ n ω
  have h3 : (nestedRule ha hK).opinion 0 (samplePrefix 0 ω) = Q₀ := nestedOpinion_zero ha _
  have h5 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp_rw [h3, displacement_nestedRule ha hK] at h1
  rw [h1, sum_sub_distrib, sum_sub_distrib, ← smul_sum, sum_sub_distrib, ← h2, sum_const,
    card_range, ← Nat.cast_smul_eq_nsmul ℝ]
  have h6 : (a / n) • ((n : ℝ) • empiricalMean Φ n (samplePrefix n ω) - (n : ℝ) • ∫ y, Φ y ∂P) =
      a • (empiricalMean Φ n (samplePrefix n ω) - ∫ y, Φ y ∂P) := by
    rw [← smul_sub, smul_smul, div_mul_cancel₀ _ h5]
  rw [h6, smul_sub, smul_sub, smul_sub]
  abel

omit [∀ i, IsMarkovKernel (K i)] in
theorem stronglyMeasurable_featureDisplacement (hΦ : StronglyMeasurable Φ) (i : ℕ) :
    StronglyMeasurable (featureDisplacement K Φ i) :=
  (hΦ.integral_kernel (κ := K i)).sub hΦ

theorem norm_featureDisplacement_le (hB : ∀ y, ‖Φ y‖ ≤ B) (i : ℕ) (y : E) :
    ‖featureDisplacement K Φ i y‖ ≤ 2 * B := by
  have h1 := norm_integral_le_of_norm_le_const (μ := K i y) (f := Φ) (C := B) (ae_of_all _ hB)
  rw [probReal_univ, mul_one] at h1
  exact (norm_sub_le _ _).trans (by linarith [hB y])

variable [CompleteSpace H] [StandardBorelSpace E] [Nonempty E] [IsProbabilityMeasure P]



theorem integral_norm_sq_const_add_sum {g : ℕ → E → H} (hg : ∀ i, StronglyMeasurable (g i))
    {C : ℝ} (hC : ∀ i y, ‖g i y‖ ≤ C) (c : H) (n : ℕ) :
    ∫ ω, ‖c + ∑ i ∈ range n, (g i (ω i) - ∫ y, g i y ∂P)‖ ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => P) =
      ‖c‖ ^ 2 + ∑ i ∈ range n, ∫ y, ‖g i y - ∫ z, g i z ∂P‖ ^ 2 ∂P := by
  set μ := Measure.infinitePi fun _ : ℕ => P with hμ
  set G : ∀ n, (Fin n → E) → E → H := fun i _ y => g i y with hG
  set S : (ℕ → E) → H := fun ω => ∑ i ∈ range n, (g i (ω i) - ∫ y, g i y ∂P) with hS
  have hGm : ∀ i, StronglyMeasurable fun z : (Fin i → E) × E => G i z.1 z.2 :=
    fun i => (hg i).comp_measurable measurable_snd
  have hGC : ∀ i x y, ‖G i x y‖ ≤ C := fun i _ y => hC i y
  have h1 : ∫ ω, ‖S ω‖ ^ 2 ∂μ = ∑ i ∈ range n, ∫ y, ‖g i y - ∫ z, g i z ∂P‖ ^ 2 ∂P := by
    refine (integral_sq_centredSum (P := P) hGm hGC n).trans (sum_congr rfl fun i _ => ?_)
    have h2 (ω : ℕ → E) : nextVariance P G i (samplePrefix i ω) =
        ∫ y, ‖g i y - ∫ z, g i z ∂P‖ ^ 2 ∂P := rfl
    simp_rw [h2]
    rw [integral_const, probReal_univ, one_smul]
  have hm (i : ℕ) : MeasurePreserving (fun ω : ℕ → E => ω i) μ P :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => P) i
  have hi (i : ℕ) : Integrable (fun ω : ℕ → E => g i (ω i)) μ :=
    Integrable.of_bound ((hg i).comp_measurable (measurable_pi_apply i)).aestronglyMeasurable C
      (ae_of_all _ fun ω => hC i (ω i))
  have hL : MemLp S 2 μ := (boundedMartingale_centredSum (P := P) hGm hGC).memLp n 2
  have hi' (i : ℕ) : Integrable (fun ω : ℕ → E => g i (ω i) - ∫ y, g i y ∂P) μ :=
    (hi i).sub (integrable_const _)
  have h3 : ∫ ω, S ω ∂μ = 0 := by
    refine (integral_finsetSum _ fun i _ => hi' i).trans (sum_eq_zero fun i _ => ?_)
    have h4 := integral_map (μ := μ) (φ := fun ω : ℕ → E => ω i) (hm i).measurable.aemeasurable
      (f := g i) (hg i).aestronglyMeasurable
    rw [integral_sub (hi i) (integrable_const _), integral_const, probReal_univ, one_smul, ← h4,
      (hm i).map_eq, sub_self]
  have h5 : Integrable (fun ω => 2 * inner ℝ c (S ω)) μ :=
    ((hL.integrable one_le_two).const_inner c).const_mul 2
  have h6 : Integrable (fun ω => ‖S ω‖ ^ 2) μ := hL.integrable_norm_pow two_ne_zero
  have h7 : Integrable (fun ω => ‖c‖ ^ 2 + 2 * inner ℝ c (S ω)) μ := (integrable_const _).add h5
  calc ∫ ω, ‖c + S ω‖ ^ 2 ∂μ = ∫ ω, (‖c‖ ^ 2 + 2 * inner ℝ c (S ω) + ‖S ω‖ ^ 2) ∂μ :=
        integral_congr_ae (ae_of_all _ fun ω => norm_add_sq_real c (S ω))
    _ = _ := by
        rw [integral_add h7 h6, integral_add (integrable_const _) h5, integral_const,
          probReal_univ, one_smul, integral_const_mul, integral_inner (hL.integrable one_le_two),
          h3, inner_zero_right, mul_zero, add_zero, h1]



theorem integral_norm_sq_centering_nestedRule (ha : 0 < a) (hK : NestedKernels Q₀ K)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) {n : ℕ} (hn : 0 < n) :
    ∫ ω, ‖√n • (∫ y, Φ y ∂((nestedRule ha hK).opinion n (samplePrefix n ω)) -
        empiricalMean Φ n (samplePrefix n ω))‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) =
      n / (a + n) ^ 2 *
        (‖a • (∫ y, Φ y ∂Q₀ - ∫ y, Φ y ∂P) +
            ∑ i ∈ range n, ∫ y, featureDisplacement K Φ i y ∂P‖ ^ 2 +
          ∑ i ∈ range n, ∫ y, ‖featureDisplacement K Φ i y - ∫ z, featureDisplacement K Φ i z ∂P -
            (a / n) • (Φ y - ∫ z, Φ z ∂P)‖ ^ 2 ∂P) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : (0 : ℝ) < a + n := by positivity
  have hΦi : Integrable Φ P := Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  have hRi (i : ℕ) : Integrable (featureDisplacement K Φ i) P :=
    Integrable.of_bound (stronglyMeasurable_featureDisplacement hΦ i).aestronglyMeasurable (2 * B)
      (ae_of_all _ (norm_featureDisplacement_le hB i))
  set g : ℕ → E → H := fun i y => featureDisplacement K Φ i y - (a / n) • Φ y with hg
  have hgm (i : ℕ) : StronglyMeasurable (g i) :=
    (stronglyMeasurable_featureDisplacement hΦ i).sub (hΦ.const_smul _)
  have hgC (i : ℕ) (y : E) : ‖g i y‖ ≤ 2 * B + a / n * B := by
    refine (norm_sub_le _ _).trans (add_le_add (norm_featureDisplacement_le hB i y) ?_)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hB y) (by positivity)
  have h1 (i : ℕ) : ∫ y, g i y ∂P =
      ∫ y, featureDisplacement K Φ i y ∂P - (a / n) • ∫ y, Φ y ∂P := by
    have h0 : Integrable (fun y => (a / n) • Φ y) P := hΦi.smul _
    exact (integral_sub (hRi i) h0).trans (congrArg _ (integral_smul _ _))
  have h2 (i : ℕ) (y : E) : g i y - ∫ z, g i z ∂P = featureDisplacement K Φ i y -
      ∫ z, featureDisplacement K Φ i z ∂P - (a / n) • (Φ y - ∫ z, Φ z ∂P) := by
    rw [h1, smul_sub]
    simp only [hg]
    abel
  have h3 := integral_norm_sq_const_add_sum (P := P) hgm hgC
    (a • (∫ y, Φ y ∂Q₀ - ∫ y, Φ y ∂P) + ∑ i ∈ range n, ∫ y, featureDisplacement K Φ i y ∂P) n
  simp_rw [h2] at h3
  rw [← h3, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  beta_reduce
  rw [← centering_decomposition ha hK hΦ hB hn ω, norm_smul, norm_smul, mul_pow, mul_pow,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hn0.le, Real.norm_of_nonneg hs.le]
  field_simp

end Nested

section Grid

variable {Q₀ P : Measure ℝ} [IsProbabilityMeasure Q₀] [IsProbabilityMeasure P] {J : ℕ → ℕ}
  {a B L : ℝ} {ψ : ℝ → ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {Φ : ℝ → H}

 
theorem integral_norm_sub_mean_sq_le (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) :
    ∫ y, ‖Φ y - ∫ z, Φ z ∂P‖ ^ 2 ∂P ≤ B ^ 2 := by
  have hL : MemLp Φ 2 P := MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  have h1 := nextVariance_le_integral_sq (P := P) (g := fun _ _ y => Φ y) (n := 0)
    (x := Fin.elim0) hL
  refine h1.trans ((integral_mono (hL.integrable_norm_pow two_ne_zero) (integrable_const (B ^ 2))
    fun y => pow_le_pow_left₀ (norm_nonneg _) (hB y) 2).trans_eq ?_)
  rw [integral_const, probReal_univ, one_smul]

omit [IsProbabilityMeasure P] [CompleteSpace H] in
 
theorem integral_norm_sub_smul_sq_le {R : ℝ → H} (hR : MemLp R 2 P) (hΦ : MemLp Φ 2 P) (c : ℝ) :
    ∫ y, ‖R y - c • Φ y‖ ^ 2 ∂P ≤ 2 * ∫ y, ‖R y‖ ^ 2 ∂P + 2 * (c ^ 2 * ∫ y, ‖Φ y‖ ^ 2 ∂P) := by
  have h1 := hR.integrable_norm_pow two_ne_zero
  have h2 := hΦ.integrable_norm_pow two_ne_zero
  have h3 : Integrable (fun y => 2 * ‖R y‖ ^ 2 + 2 * (c ^ 2 * ‖Φ y‖ ^ 2)) P :=
    (h1.const_mul 2).add ((h2.const_mul _).const_mul 2)
  refine (integral_mono ((hR.sub (hΦ.const_smul c)).integrable_norm_pow two_ne_zero) h3
    fun y => ?_).trans_eq ?_
  · have h4 : ‖R y - c • Φ y‖ ≤ ‖R y‖ + |c| * ‖Φ y‖ :=
      (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    have h6 : (|c| * ‖Φ y‖) ^ 2 = c ^ 2 * ‖Φ y‖ ^ 2 := by rw [mul_pow, sq_abs]
    have h7 : (‖R y‖ + |c| * ‖Φ y‖) ^ 2 ≤ 2 * ‖R y‖ ^ 2 + 2 * (|c| * ‖Φ y‖) ^ 2 := by
      nlinarith [sq_nonneg (‖R y‖ - |c| * ‖Φ y‖)]
    rw [h6] at h7
    exact h5.trans h7
  · rw [integral_add (h1.const_mul 2) ((h2.const_mul _).const_mul 2), integral_const_mul,
      integral_const_mul, integral_const_mul]




theorem grid_integral_norm_sq_centering_le (ha : 0 < a) (hQ : volume ≪ Q₀) (hJ : Monotone J)
    (hψ : ContDiff ℝ 1 ψ) (hP : P = Q₀.withDensity fun y => ENNReal.ofReal (Real.exp (ψ y)))
    (hM : Integrable (unitEnvelope (deriv ψ)) P) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (hL : ∀ y z, ‖Φ z - Φ y‖ ≤ L * |z - y|) {n : ℕ} (hn : 0 < n) :
    ∫ ω, ‖√n • (∫ y, Φ y ∂(((dyadicGrid hQ hJ).rule ha).opinion n (samplePrefix n ω)) -
        empiricalMean Φ n (samplePrefix n ω))‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      n / (a + n) ^ 2 *
        ((2 * a * B + L * (∫ y, unitEnvelope (deriv ψ) y ∂P) *
            ∑ i ∈ range n, cellWidth J i ^ 2) ^ 2 +
          2 * (L ^ 2 * ∑ i ∈ range n, cellWidth J i ^ 2 + a ^ 2 * B ^ 2 / n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set 𝒜 := dyadicGrid hQ hJ with h𝒜
  have h1 := integral_norm_sq_centering_nestedRule (P := P) ha 𝒜.nestedKernels hΦ hB hn
  have h2 (i : ℕ) := grid_smooth_drift_bound ha hQ hJ hψ hP hM hΦ hB hL i fun _ => 0
  have h3 (i : ℕ) : ‖∫ y, featureDisplacement 𝒜.kernel Φ i y ∂P‖ ≤
      L * cellWidth J i ^ 2 * ∫ y, unitEnvelope (deriv ψ) y ∂P := (h2 i).1
  have h4 (i : ℕ) : ∫ y, ‖featureDisplacement 𝒜.kernel Φ i y -
      ∫ z, featureDisplacement 𝒜.kernel Φ i z ∂P‖ ^ 2 ∂P ≤ L ^ 2 * cellWidth J i ^ 2 :=
    (h2 i).2.1.trans (h2 i).2.2
  have hRL (i : ℕ) : MemLp (fun y => featureDisplacement 𝒜.kernel Φ i y -
      ∫ z, featureDisplacement 𝒜.kernel Φ i z ∂P) 2 P :=
    (MemLp.of_bound (stronglyMeasurable_featureDisplacement hΦ i).aestronglyMeasurable (2 * B)
      (ae_of_all _ (norm_featureDisplacement_le hB i))).sub (memLp_const _)
  have hΦL : MemLp (fun y => Φ y - ∫ z, Φ z ∂P) 2 P :=
    (MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)).sub (memLp_const _)
  refine h1.trans_le (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
  · refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add ?_ ?_)) 2
    · have h5 := norm_integral_le_of_norm_le_const (μ := Q₀) (f := Φ) (C := B) (ae_of_all _ hB)
      have h6 := norm_integral_le_of_norm_le_const (μ := P) (f := Φ) (C := B) (ae_of_all _ hB)
      rw [probReal_univ, mul_one] at h5 h6
      rw [norm_smul, Real.norm_of_nonneg ha.le]
      calc a * ‖∫ y, Φ y ∂Q₀ - ∫ y, Φ y ∂P‖ ≤ a * (B + B) :=
            mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h5 h6)) ha.le
        _ = 2 * a * B := by ring
    · refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => h3 i).trans_eq ?_)
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
  · have h5 (i : ℕ) : ∫ y, ‖featureDisplacement 𝒜.kernel Φ i y -
        ∫ z, featureDisplacement 𝒜.kernel Φ i z ∂P - (a / n) • (Φ y - ∫ z, Φ z ∂P)‖ ^ 2 ∂P ≤
          2 * (L ^ 2 * cellWidth J i ^ 2) + 2 * ((a / n) ^ 2 * B ^ 2) :=
      (integral_norm_sub_smul_sq_le (hRL i) hΦL (a / n)).trans
        (add_le_add (mul_le_mul_of_nonneg_left (h4 i) zero_le_two)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (integral_norm_sub_mean_sq_le hΦ hB) (sq_nonneg _)) zero_le_two))
    refine (sum_le_sum fun i _ => h5 i).trans_eq ?_
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← mul_sum]
    field_simp



theorem grid_tendsto_integral_norm_sq_centering (ha : 0 < a) (hQ : volume ≪ Q₀) (hJ : Monotone J)
    (hs : Tendsto (fun n : ℕ => (∑ i ∈ range n, cellWidth J i ^ 2) / √n) atTop (𝓝 0))
    (hψ : ContDiff ℝ 1 ψ) (hP : P = Q₀.withDensity fun y => ENNReal.ofReal (Real.exp (ψ y)))
    (hM : Integrable (unitEnvelope (deriv ψ)) P) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (hL : ∀ y z, ‖Φ z - Φ y‖ ≤ L * |z - y|) :
    Tendsto (fun n : ℕ => ∫ ω, ‖√n • (∫ y, Φ y ∂(((dyadicGrid hQ hJ).rule ha).opinion n
      (samplePrefix n ω)) - empiricalMean Φ n (samplePrefix n ω))‖ ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => P)) atTop (𝓝 0) := by
  set c := L * ∫ y, unitEnvelope (deriv ψ) y ∂P with hc
  have h0 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h1 : Tendsto (fun n : ℕ => (2 * a * B * (√(n : ℝ))⁻¹ +
      c * ((∑ i ∈ range n, cellWidth J i ^ 2) / √n)) ^ 2 +
        2 * (L ^ 2 * ((∑ i ∈ range n, cellWidth J i ^ 2) / √n * (√(n : ℝ))⁻¹) +
          a ^ 2 * B ^ 2 * ((√(n : ℝ))⁻¹ ^ 2 * (√(n : ℝ))⁻¹ ^ 2))) atTop (𝓝 0) := by
    have h2 := (((h0.const_mul (2 * a * B)).add (hs.const_mul c)).pow 2).add
      ((((hs.mul h0).const_mul (L ^ 2)).add
        (((h0.pow 2).mul (h0.pow 2)).const_mul (a ^ 2 * B ^ 2))).const_mul 2)
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun n => integral_nonneg fun ω => sq_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine (grid_integral_norm_sq_centering_le ha hQ hJ hψ hP hM hΦ hB hL hn).trans ?_
  set T := ∑ i ∈ range n, cellWidth J i ^ 2 with hT
  have hT0 : 0 ≤ T := sum_nonneg fun i _ => sq_nonneg _
  have h2 : (n : ℝ) / (a + n) ^ 2 ≤ (n : ℝ)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (by positivity) hn0]
    nlinarith
  have h3 : 0 ≤ (2 * a * B + c * T) ^ 2 + 2 * (L ^ 2 * T + a ^ 2 * B ^ 2 / n) := by positivity
  refine (mul_le_mul_of_nonneg_right h2 h3).trans_eq ?_
  have h4 : (√(n : ℝ)) ^ 2 = n := Real.sq_sqrt hn0.le
  have h5 : (√(n : ℝ))⁻¹ ^ 2 = (n : ℝ)⁻¹ := by rw [inv_pow, h4]
  have h6 : 2 * a * B * (√(n : ℝ))⁻¹ + c * (T / √n) = (2 * a * B + c * T) * (√(n : ℝ))⁻¹ := by
    ring
  have h7 : T / √n * (√(n : ℝ))⁻¹ = T * (n : ℝ)⁻¹ := by
    rw [div_eq_mul_inv, mul_assoc, ← sq, h5]
  rw [h6, h7, mul_pow, h5]
  ring

end Grid

end CovarianceLoss.Intervention

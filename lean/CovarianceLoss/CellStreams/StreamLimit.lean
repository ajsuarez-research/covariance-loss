import CovarianceLoss.CellStreams.StreamConsistency
import CovarianceLoss.ContinuationLimit.WithinCellSampling
import CovarianceLoss.Intervention.DeficitTrace
















namespace CovarianceLoss.CellStreams

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.ContinuationLimit
open CovarianceLoss.SpectralCollapse
  CovarianceLoss.PersistentCoverage CovarianceLoss.HilbertCoupling CovarianceLoss.Intervention
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u

section Moments

variable {E : Type u} [MeasurableSpace E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {b c : ℝ} {P S₀ : Measure E} {Φ : E → F} {B : ℝ}

 
noncomputable def streamRow (b c : ℝ) (P : Measure E) (Φ : E → F) (m i : ℕ) (y : E) : F :=
  (√(m : ℝ) * streamWeight b c m i) • (Φ y - ∫ z, Φ z ∂P)

theorem stronglyMeasurable_streamRow (hΦ : StronglyMeasurable Φ) (m i : ℕ) :
    StronglyMeasurable (streamRow b c P Φ m i) :=
  (hΦ.sub stronglyMeasurable_const).const_smul _

variable [CompleteSpace F] [IsProbabilityMeasure P]

theorem integral_centred (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B) :
    ∫ y, (Φ y - ∫ z, Φ z ∂P) ∂P = 0 := by
  rw [integral_sub (integrable_of_norm_le hΦ hB P) (integrable_const _), integral_const,
    probReal_univ, one_smul, sub_self]

theorem integral_streamRow (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B) (m i : ℕ) :
    ∫ y, streamRow b c P Φ m i y ∂P = 0 := by
  simp only [streamRow]
  rw [integral_smul, integral_centred hΦ hB, smul_zero]

theorem integral_norm_sq_smul_centred (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B) (r : ℝ) :
    ∫ y, ‖r • (Φ y - ∫ z, Φ z ∂P)‖ ^ 2 ∂P = r ^ 2 * featureVariance P Φ := by
  rw [featureVariance_eq (memLp_two_of_norm_le hΦ hB P), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  beta_reduce
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

 
theorem sum_integral_norm_sq_streamRow (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B) (m : ℕ) :
    ∑ i ∈ Finset.range m, ∫ y, ‖streamRow b c P Φ m i y‖ ^ 2 ∂P =
      m * sumSq b c m * featureVariance P Φ := by
  simp only [streamRow, integral_norm_sq_smul_centred hΦ hB]
  rw [← Finset.sum_mul, sumSq, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]

theorem inner_streamRow (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B) (u : F) (m i : ℕ)
    (y : E) : ⟪u, streamRow b c P Φ m i y⟫ = streamRow b c P (fun x => ⟪u, Φ x⟫) m i y := by
  rw [streamRow, streamRow, real_inner_smul_right, inner_sub_right,
    integral_inner (integrable_of_norm_le hΦ hB P), smul_eq_mul]

variable [StandardBorelSpace E] [Nonempty E] [IsProbabilityMeasure S₀]



theorem integral_norm_sq_localState_sub (hb : 0 < b) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B) (m : ℕ) :
    ∫ y, ‖∫ z, Φ z ∂localState b c S₀ y m - ∫ z, Φ z ∂P‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) =
      decay b c m ^ 2 * ‖∫ z, Φ z ∂S₀ - ∫ z, Φ z ∂P‖ ^ 2 + sumSq b c m * featureVariance P Φ := by
  set ζ : ℕ → E → F := fun i y => streamWeight b c m i • (Φ y - ∫ z, Φ z ∂P) with hζ
  have h1 (i : ℕ) : StronglyMeasurable (ζ i) := (hΦ.sub stronglyMeasurable_const).const_smul _
  set C : ℝ := ∑ i ∈ Finset.range m, |streamWeight b c m i| * (2 * B) with hC
  have h2 (y : ℕ → E) : ‖∑ i ∈ Finset.range m, ζ i (y i)‖ ≤ C := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [hζ, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_sub_integral_le hB _) (abs_nonneg _)
  have h3 : StronglyMeasurable fun y : ℕ → E => ∑ i ∈ Finset.range m, ζ i (y i) :=
    Finset.stronglyMeasurable_fun_sum _ fun i _ => (h1 i).comp_measurable (measurable_pi_apply i)
  have h4 (i : ℕ) : ∫ y : ℕ → E, ζ i (y i) ∂(Measure.infinitePi fun _ : ℕ => P) = 0 := by
    have h5 := (measurePreserving_eval_infinitePi (fun _ : ℕ => P) i).map_eq
    rw [← integral_map (φ := fun y : ℕ → E => y i) (measurable_pi_apply i).aemeasurable
      (f := ζ i) (h1 i).aestronglyMeasurable]
    change ∫ y, ζ i y ∂((Measure.infinitePi fun _ : ℕ => P).map (Function.eval i)) = 0
    rw [h5, hζ, integral_smul, integral_centred hΦ hB, smul_zero]
  have h6 (x : F) : ∫ y : ℕ → E, ⟪x, ∑ i ∈ Finset.range m, ζ i (y i)⟫
      ∂(Measure.infinitePi fun _ : ℕ => P) = 0 := by
    rw [integral_inner (Integrable.of_bound h3.aestronglyMeasurable C (ae_of_all _ h2)),
      integral_finsetSum _ fun i _ => ?_, Finset.sum_eq_zero fun i _ => h4 i, inner_zero_right]
    refine Integrable.of_bound ((h1 i).comp_measurable (measurable_pi_apply i)).aestronglyMeasurable
      (|streamWeight b c m i| * (2 * B)) (ae_of_all _ fun y => ?_)
    rw [hζ, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_sub_integral_le hB _) (abs_nonneg _)
  have h7 := integral_norm_sq_add_smul_of_centered
    (memLp_two_of_norm_le h3 h2 (Measure.infinitePi fun _ : ℕ => P)) h6
    (decay b c m • (∫ z, Φ z ∂S₀ - ∫ z, Φ z ∂P)) 1
  simp only [one_smul, one_pow, one_mul] at h7
  simp only [integral_localState_sub hb hc0 hc1 hΦ hB]
  rw [h7, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  congr 1
  obtain ⟨W, hW0, hW⟩ := exists_refreshWeight_bound hb hc1
  rw [integral_norm_sq_sum (ζ := ζ) h1 (b := |decay b c m| * W * (2 * B)) (fun i y => ?_)
    (fun i => ?_) m]
  · simp only [hζ, integral_norm_sq_smul_centred hΦ hB]
    rw [← Finset.sum_mul, sumSq]
  · rw [hζ, norm_smul, Real.norm_eq_abs, streamWeight, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hW i) (abs_nonneg _)) (norm_sub_integral_le hB y)
      (norm_nonneg _) (mul_nonneg (abs_nonneg _) hW0)
  · rw [hζ, integral_smul, integral_centred hΦ hB, smul_zero]




theorem exists_second_moment_bound_mass (hb : 0 < b) (hc : 1 / 2 < c) (hc1 : c ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
      {Φ : E → F} {B : ℝ}, StronglyMeasurable Φ → (∀ x, ‖Φ x‖ ≤ B) → ∀ (T : F →L[ℝ] G) (m : ℕ),
        (b + m) * ∫ y, ‖T (∫ z, Φ z ∂localState b c S₀ y m - ∫ z, Φ z ∂P)‖ ^ 2
            ∂(Measure.infinitePi fun _ : ℕ => P) ≤
          C * (‖T (∫ z, Φ z ∂S₀ - ∫ z, Φ z ∂P)‖ ^ 2 + ∫ y, ‖T (Φ y - ∫ z, Φ z ∂P)‖ ^ 2 ∂P) := by
  obtain ⟨M, hM⟩ := (((tendsto_sqrt_mul_decay hb hc hc1).pow 2).norm).bddAbove_range
  obtain ⟨M', hM'⟩ := (tendsto_mul_sumSq hb hc hc1).norm.bddAbove_range
  have h1 (m : ℕ) : m * decay b c m ^ 2 ≤ M := by
    have h := (Real.le_norm_self _).trans (hM ⟨m, rfl⟩)
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)] at h
  have h2 (m : ℕ) : m * sumSq b c m ≤ M' := (Real.le_norm_self _).trans (hM' ⟨m, rfl⟩)
  have h3 : 0 ≤ M := by simpa using h1 0
  have h4 : 0 ≤ M' := by simpa using h2 0
  have h1' (m : ℕ) : (b + m) * decay b c m ^ 2 ≤ b * (M + 1) + M := by
    have h5 : decay b c m ^ 2 ≤ M + 1 := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [decay_zero, one_pow]
        linarith
      · have h6 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        linarith [h1 m, mul_le_mul_of_nonneg_right h6 (sq_nonneg (decay b c m))]
    linarith [h1 m, mul_le_mul_of_nonneg_left h5 hb.le]
  have h2' (m : ℕ) : (b + m) * sumSq b c m ≤ b * M' + M' := by
    have h5 : sumSq b c m ≤ M' := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simpa using h4
      · have h6 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        linarith [h2 m, mul_le_mul_of_nonneg_right h6 (sumSq_nonneg (b := b) (c := c) m)]
    linarith [h2 m, mul_le_mul_of_nonneg_left h5 hb.le]
  refine ⟨(b * (M + 1) + M) + (b * M' + M'), by positivity, fun {F G} _ _ _ _ _ _ {Φ B} hΦ hB T m =>
    ?_⟩
  have hp := fun y : ℕ → E =>
    isProbabilityMeasure_localState (z := y) (S₀ := S₀) hb (one_half_pos.trans hc).le hc1 m
  have hT : StronglyMeasurable fun x => T (Φ x) := T.continuous.comp_stronglyMeasurable hΦ
  have hTB (x : E) : ‖T (Φ x)‖ ≤ ‖T‖ * B := T.le_opNorm_of_le (hB x)
  have h5 (μ : Measure E) [IsProbabilityMeasure μ] : ∫ x, T (Φ x) ∂μ = T (∫ x, Φ x ∂μ) :=
    T.integral_comp_comm (integrable_of_norm_le hΦ hB μ)
  have h6 (y : ℕ → E) : ‖T (∫ z, Φ z ∂localState b c S₀ y m - ∫ z, Φ z ∂P)‖ ^ 2 =
      ‖∫ z, T (Φ z) ∂localState b c S₀ y m - ∫ z, T (Φ z) ∂P‖ ^ 2 := by
    rw [h5, h5, ← map_sub]
  have h7 : ∫ y, ‖T (Φ y - ∫ z, Φ z ∂P)‖ ^ 2 ∂P = featureVariance P fun x => T (Φ x) := by
    rw [featureVariance_eq (memLp_two_of_norm_le hT hTB P), h5]
    simp only [map_sub]
  have h8 := featureVariance_nonneg hT hTB P
  simp only [h6]
  rw [integral_norm_sq_localState_sub hb (one_half_pos.trans hc).le hc1 hT hTB,
    h7, h5, h5, ← map_sub, mul_add, ← mul_assoc, ← mul_assoc, mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (mul_le_mul_of_nonneg_right ?_ h8)
  · linarith [h1' m, mul_nonneg hb.le h4]
  · linarith [h2' m, mul_nonneg hb.le (by linarith : 0 ≤ M + 1)]




theorem exists_second_moment_bound (hb : 0 < b) (hc : 1 / 2 < c) (hc1 : c ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
      {Φ : E → F} {B : ℝ}, StronglyMeasurable Φ → (∀ x, ‖Φ x‖ ≤ B) → ∀ (T : F →L[ℝ] G) (m : ℕ),
        ∫ y, ‖T (√(m : ℝ) • (∫ z, Φ z ∂localState b c S₀ y m - ∫ z, Φ z ∂P))‖ ^ 2
            ∂(Measure.infinitePi fun _ : ℕ => P) ≤
          C * (‖T (∫ z, Φ z ∂S₀ - ∫ z, Φ z ∂P)‖ ^ 2 + ∫ y, ‖T (Φ y - ∫ z, Φ z ∂P)‖ ^ 2 ∂P) := by
  obtain ⟨C, hC, h⟩ := exists_second_moment_bound_mass (E := E) (P := P) (S₀ := S₀) hb hc hc1
  refine ⟨C, hC, fun {F G} _ _ _ _ _ _ {Φ B} hΦ hB T m => le_trans ?_ (h hΦ hB T m)⟩
  have h1 (y : ℕ → E) : ‖T (√(m : ℝ) • (∫ z, Φ z ∂localState b c S₀ y m - ∫ z, Φ z ∂P))‖ ^ 2 =
      m * ‖T (∫ z, Φ z ∂localState b c S₀ y m - ∫ z, Φ z ∂P)‖ ^ 2 := by
    rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg m)]
  simp only [h1]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ => sq_nonneg _)

end Moments

section Limit

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {b c : ℝ} {P S₀ : Measure E}
  [IsProbabilityMeasure P] [IsProbabilityMeasure S₀] {Φ : E → H} {B : ℝ} (hb : 0 < b)
  (hc : 1 / 2 < c) (hc1 : c ≤ 1) (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B)

include hb hc hc1 hΦ hB




theorem eventually_tail_le (U : ℕ → Submodule ℝ H) [∀ r, FiniteDimensional ℝ (U r)]
    (hU : ∀ x, Tendsto (fun r => (U r).starProjection x) atTop (𝓝 x)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∀ m : ℕ, ∫ y, ‖√(m : ℝ) • (∫ z, Φ z ∂localState b c S₀ y m - ∫ z, Φ z ∂P) -
        (U r).starProjection (√(m : ℝ) • (∫ z, Φ z ∂localState b c S₀ y m - ∫ z, Φ z ∂P))‖ ^ 2
          ∂(Measure.infinitePi fun _ : ℕ => P) ≤ ε := by
  obtain ⟨C, hC, h⟩ := exists_second_moment_bound (E := E) (P := P) (S₀ := S₀) hb hc hc1
  have h1 (x : H) : Tendsto (fun r => ‖x - (U r).starProjection x‖ ^ 2) atTop (𝓝 0) := by
    simpa using (((hU x).const_sub x).norm).pow 2
  have h2 : Tendsto (fun r => ∫ y, ‖(Φ y - ∫ z, Φ z ∂P) -
      (U r).starProjection (Φ y - ∫ z, Φ z ∂P)‖ ^ 2 ∂P) atTop (𝓝 0) := by
    have h3 := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun r y => ‖(Φ y - ∫ z, Φ z ∂P) - (U r).starProjection (Φ y - ∫ z, Φ z ∂P)‖ ^ 2)
      (f := fun _ => 0) (fun _ => (2 * B) ^ 2) (fun r => by
        have h4 := hΦ.sub (stronglyMeasurable_const (b := ∫ z, Φ z ∂P))
        exact ((h4.sub ((U r).starProjection.continuous.comp_stronglyMeasurable h4)).norm.pow
          2).aestronglyMeasurable) (integrable_const _) (fun r => ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_starProjection_le (U r) _).trans (norm_sub_integral_le hB y)) 2)
      (ae_of_all _ fun y => h1 _)
    simpa using h3
  have h5 := ((h1 (∫ z, Φ z ∂S₀ - ∫ z, Φ z ∂P)).add h2).const_mul C
  rw [add_zero, mul_zero] at h5
  filter_upwards [h5.eventually_le_const hε] with r hr m
  refine le_trans ?_ hr
  simpa only [sub_apply, ContinuousLinearMap.id_apply] using
    h hΦ hB (ContinuousLinearMap.id ℝ H - (U r).starProjection) m

variable [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

omit hb hc hc1 [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] in
theorem memLp_limitFeature (r : ℝ) : MemLp (fun y => r • Φ y + 0) 2 P :=
  ((memLp_two_of_norm_le hΦ hB P).const_smul r).add (memLp_const _)

 
theorem exists_stream_limit :
    ∃ N : ProbabilityMeasure H, IsGaussian (N : Measure H) ∧ (∫ x, x ∂(N : Measure H)) = 0 ∧
      featureCovariance (N : Measure H) id = (c ^ 2 / (2 * c - 1)) • featureCovariance P Φ ∧
      TendstoInDistribution (fun (m : ℕ) (y : ℕ → E) =>
        √(m : ℝ) • (∫ z, Φ z ∂localState b c S₀ y m - ∫ z, Φ z ∂P)) atTop id
          (fun _ => Measure.infinitePi fun _ : ℕ => P) (N : Measure H) := by
  have hκ : (0 : ℝ) < 2 * c - 1 := by linarith
  have hr : √(c ^ 2 / (2 * c - 1)) ^ 2 = c ^ 2 / (2 * c - 1) := Real.sq_sqrt (by positivity)
  obtain ⟨β, hβ, hβ'⟩ := exists_sqrt_mul_streamWeight_le hb hc hc1
  obtain ⟨N, h1, h2, h3, h4⟩ := exists_gaussian_limit_sum (P := P) (ζ := streamRow b c P Φ)
    (stronglyMeasurable_streamRow hΦ) (b := fun m => β m * (2 * B)) (by simpa using hβ.mul_const _)
    (fun m i y => by
      rw [streamRow, norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (streamWeight_nonneg hb (one_half_pos.trans hc).le hc1 m i))]
      exact mul_le_mul (hβ' m i) (norm_sub_integral_le hB y) (norm_nonneg _)
        ((mul_nonneg (Real.sqrt_nonneg _)
          (streamWeight_nonneg hb (one_half_pos.trans hc).le hc1 m i)).trans (hβ' m i)))
    (integral_streamRow hΦ hB) (memLp_limitFeature hΦ hB √(c ^ 2 / (2 * c - 1)))
    (by
      rw [featureVariance_smul_add (memLp_two_of_norm_le hΦ hB P), hr]
      simp only [sum_integral_norm_sq_streamRow hΦ hB]
      exact (tendsto_mul_sumSq hb hc hc1).mul_const _)
    fun u => by
      have hu := stronglyMeasurable_inner_left hΦ u
      have hu' := abs_inner_le_of_norm_le hB u
      simp only [inner_streamRow hΦ hB, inner_add_right, real_inner_smul_right, inner_zero_right]
      have h5 := featureVariance_smul_add (memLp_two_of_norm_le hu hu' P) √(c ^ 2 / (2 * c - 1)) 0
      simp only [smul_eq_mul] at h5
      rw [h5, hr]
      simp only [sum_integral_norm_sq_streamRow hu hu']
      exact (tendsto_mul_sumSq hb hc hc1).mul_const _
  refine ⟨N, h1, h2, ?_, ?_⟩
  · rw [h3, featureCovariance_smul_add (memLp_two_of_norm_le hΦ hB P), hr]
  have h6 (m : ℕ) (y : ℕ → E) : √(m : ℝ) • (∫ z, Φ z ∂localState b c S₀ y m - ∫ z, Φ z ∂P) =
      (√(m : ℝ) * decay b c m) • (∫ z, Φ z ∂S₀ - ∫ z, Φ z ∂P) +
        ∑ i ∈ Finset.range m, streamRow b c P Φ m i (y i) := by
    rw [integral_localState_sub hb (one_half_pos.trans hc).le hc1 hΦ hB, smul_add, smul_smul,
      Finset.smul_sum]
    simp only [streamRow, smul_smul]
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ id h4 ?_ fun m => ?_
  · have h7 : Tendsto (fun m : ℕ => (√(m : ℝ) * decay b c m) • (∫ z, Φ z ∂S₀ - ∫ z, Φ z ∂P)) atTop
        (𝓝 0) := by
      simpa using (tendsto_sqrt_mul_decay hb hc hc1).smul_const (∫ z, Φ z ∂S₀ - ∫ z, Φ z ∂P)
    refine (tendstoInMeasure_of_tendsto_ae (fun m => aestronglyMeasurable_const)
      (ae_of_all (Measure.infinitePi fun _ : ℕ => P) fun _ => h7)).congr_left fun m =>
        ae_of_all _ fun y => ?_
    refine (sub_eq_of_eq_add ?_).symm
    exact h6 m y
  · simp only [h6]
    exact (stronglyMeasurable_const.add (Finset.stronglyMeasurable_fun_sum _ fun i _ =>
      (stronglyMeasurable_streamRow hΦ m i).comp_measurable
        (measurable_pi_apply i))).measurable.aemeasurable

end Limit

end CovarianceLoss.CellStreams

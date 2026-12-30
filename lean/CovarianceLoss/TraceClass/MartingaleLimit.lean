import CovarianceLoss.GaussianInterval.MartingaleCLT
import CovarianceLoss.GaussianInterval.MartingaleMoments
import CovarianceLoss.TraceClass.HilbertCriterion
import Mathlib.Probability.Distributions.Gaussian.Fernique

















namespace CovarianceLoss.TraceClass

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology RealInnerProductSpace

section Orthogonality

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {S v : ℕ → Ω → ℝ} {b : ℝ} {K : ℕ}



theorem integral_sq_rowSum (h : MartingaleRow μ ℱ S v b K) {k : ℕ} (hk : k ≤ K) :
    MemLp (S k) 2 μ ∧ ∫ ω, S k ω ^ 2 ∂μ = ∫ ω, ∑ j ∈ range k, v j ω ∂μ := by
  induction k with
  | zero =>
    refine ⟨(memLp_congr_ae h.start).2 MemLp.zero', ?_⟩
    rw [integral_congr_ae (g := fun _ => (0 : ℝ))
      (by filter_upwards [h.start] with ω hω; rw [hω, sq, mul_zero])]
    simp
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hk)
    have hD := h.memLp_increment (Nat.lt_of_succ_le hk) 2
    have h3 : S (k + 1) = fun ω => S k ω + (S (k + 1) ω - S k ω) := by
      funext ω
      ring
    have h4 : ∫ ω, S k ω * (S (k + 1) ω - S k ω) ∂μ = 0 := by
      have h5 : μ[fun ω => S k ω * (S (k + 1) ω - S k ω) | ℱ k] =ᵐ[μ] 0 := by
        refine (condExp_mul_of_stronglyMeasurable_left (h.adapted k (Nat.le_of_succ_le hk))
          (h1.integrable_mul hD) (hD.integrable one_le_two)).trans ?_
        filter_upwards [h.centred k (Nat.lt_of_succ_le hk)] with ω hω
        rw [Pi.mul_apply, hω, Pi.zero_apply, mul_zero]
      rw [← integral_condExp (ℱ.le k), integral_congr_ae h5]
      simp
    refine ⟨h3 ▸ h1.add hD, ?_⟩
    have h6 : ∀ ω, S (k + 1) ω ^ 2 = S k ω ^ 2 + 2 * (S k ω * (S (k + 1) ω - S k ω)) +
        (S (k + 1) ω - S k ω) ^ 2 := fun ω => by ring
    have h7 : Integrable (fun ω => 2 * (S k ω * (S (k + 1) ω - S k ω))) μ :=
      (h1.integrable_mul hD).const_mul 2
    have h8 : Integrable (fun ω => S k ω ^ 2 + 2 * (S k ω * (S (k + 1) ω - S k ω))) μ :=
      h1.integrable_sq.add h7
    simp only [h6, sum_range_succ]
    rw [integral_add h8 hD.integrable_sq, integral_add h1.integrable_sq h7, integral_const_mul, h4,
      h2, h.integral_variance (Nat.lt_of_succ_le hk), mul_zero, add_zero,
      ← integral_add (integrable_finsetSum _ fun j hj =>
        h.integrable_variance ((mem_range.1 hj).trans (Nat.lt_of_succ_le hk)))
        (h.integrable_variance (Nat.lt_of_succ_le hk))]

end Orthogonality

section Array

variable {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℕ (m n)} {b : ℕ → ℝ} {K : ℕ → ℕ}

omit [∀ n, IsProbabilityMeasure (μ n)] in


theorem eventually_lindebergSum_eq_zero {S v : ∀ n, ℕ → Ω n → ℝ}
    (h : ∀ n, MartingaleRow (μ n) (ℱ n) (S n) (v n) (b n) (K n)) (hb : Tendsto b atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∑ j ∈ range (K n), ∫ ω in {ω | ε < |S n (j + 1) ω - S n j ω|},
      (S n (j + 1) ω - S n j ω) ^ 2 ∂(μ n) = 0 := by
  filter_upwards [hb.eventually (gt_mem_nhds hε)] with n hn
  refine sum_eq_zero fun j hj => setIntegral_measure_zero _ ?_
  refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 ((h n).bound j (mem_range.1 hj)))
  exact not_le.2 (hn.trans hω)



theorem tendsto_integral_sq_rowSum {S v : ∀ n, ℕ → Ω n → ℝ} {M : ℝ}
    (h : ∀ n, MartingaleRow (μ n) (ℱ n) (S n) (v n) (b n) (K n))
    (hM : ∀ n, ∀ᵐ ω ∂μ n, ∑ j ∈ range (K n), v n j ω ≤ M)
    (hv : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε ≤ |∑ j ∈ range (K n), v n j ω|}) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, S n (K n) ω ^ 2 ∂(μ n)) atTop (𝓝 0) := by
  have hV (n : ℕ) : ∀ᵐ ω ∂μ n, 0 ≤ ∑ j ∈ range (K n), v n j ω := by
    filter_upwards [(h n).predictable_mono] with ω hω
    simpa using hω 0 (Nat.zero_le _)
  have h1 := tendsto_integral_abs_of_tendsto_measure (μ := μ)
    (X := fun n ω => ∑ j ∈ range (K n), v n j ω) (C := M)
    (fun n => (integrable_finsetSum _ fun j hj =>
      (h n).integrable_variance (mem_range.1 hj)).1)
    (fun n => by
      filter_upwards [hM n, hV n] with ω h1 h2
      rwa [abs_of_nonneg h2]) hv
  refine h1.congr fun n => ?_
  rw [(integral_sq_rowSum (h n) le_rfl).2]
  exact integral_congr_ae ((hV n).mono fun ω hω => abs_of_nonneg hω)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in


theorem martingaleRow_inner {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {S : ℕ → Ω → H} {β : ℕ → ℝ}
    (h : BoundedMartingale μ ℱ S β) {b : ℝ} (hβ : ∀ k, β k ≤ b) (u : H) (K : ℕ) :
    MartingaleRow μ ℱ (fun k ω => ⟪u, S k ω⟫)
      (fun k => μ[fun ω => ⟪u, S (k + 1) ω - S k ω⟫ ^ 2 | ℱ k]) (‖u‖ * b) K where
  start := h.start.mono fun ω hω => by rw [hω, inner_zero_right]
  adapted k _ := stronglyMeasurable_const.inner (h.adapted k)
  adapted_variance k _ := stronglyMeasurable_condExp
  bound k _ := by
    filter_upwards [h.bound k] with ω hω
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hω.trans (hβ k)) (norm_nonneg u))
  centred k _ := by
    have hi : Integrable (fun ω => S (k + 1) ω - S k ω) μ :=
      Integrable.of_bound (((h.adapted (k + 1)).mono (ℱ.le _)).sub
        ((h.adapted k).mono (ℱ.le _))).aestronglyMeasurable (β k) (h.bound k)
    have h1 := (innerSL ℝ u).comp_condExp_comm (m := ℱ k) hi
    simp only [← inner_sub_right]
    refine h1.symm.trans ?_
    filter_upwards [h.centred k] with ω hω
    simp only [Function.comp_apply, hω, Pi.zero_apply, map_zero]
  variance k _ := by
    simp only [inner_sub_right]
    rfl







theorem tendsto_hilbertMartingale {S : ∀ n, ℕ → Ω n → H}
    (h : ∀ n, BoundedMartingale (μ n) (ℱ n) (S n) fun _ => b n) (hb0 : ∀ n, 0 ≤ b n)
    (hb : Tendsto b atTop (𝓝 0)) {G : ProbabilityMeasure H} [IsGaussian (G : Measure H)]
    (hG : ∫ x, x ∂(G : Measure H) = 0)
    (hM : ∀ u : H, ∃ M : ℝ, ∀ n, ∀ᵐ ω ∂μ n, ∑ j ∈ range (K n),
      ((μ n)[fun ω => ⟪u, S n (j + 1) ω - S n j ω⟫ ^ 2 | ℱ n j]) ω ≤ M)
    (hv : ∀ u : H, ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε ≤ |∑ j ∈ range (K n),
      ((μ n)[fun ω => ⟪u, S n (j + 1) ω - S n j ω⟫ ^ 2 | ℱ n j]) ω -
        Var[fun x => ⟪u, x⟫; (G : Measure H)]|}) atTop (𝓝 0))
    {U : ℕ → Submodule ℝ H} [∀ j, FiniteDimensional ℝ (U j)]
    (ht : Tendsto (fun j => limsup (fun n => projectionTail ((μ n).map (S n (K n))) (U j)) atTop)
      atTop (𝓝 0)) :
    IsTightMeasureSet (Set.range fun n => (μ n).map (S n (K n))) ∧
      Tendsto (fun n => ((μ n).map (S n (K n))).toProbabilityMeasure) atTop (𝓝 G) := by
  have hSm (n : ℕ) : Measurable (S n (K n)) :=
    (((h n).adapted (K n)).mono ((ℱ n).le _)).measurable
  refine tendsto_of_inner_of_projectionTail
    (μ := fun n => ((μ n).map (S n (K n))).toProbabilityMeasure) (fun u => ?_) ht
  obtain ⟨M, hM⟩ := hM u
  have hw : ((Var[fun x => ⟪u, x⟫; (G : Measure H)]).toNNReal : ℝ) =
      Var[fun x => ⟪u, x⟫; (G : Measure H)] := Real.coe_toNNReal _ (variance_nonneg _ _)
  have h1 := tendsto_martingaleRow_gaussianReal
    (w := (Var[fun x => ⟪u, x⟫; (G : Measure H)]).toNNReal)
    (fun n => martingaleRow_inner (h n) (fun _ => le_rfl) u (K n))
    (fun n => mul_nonneg (norm_nonneg u) (hb0 n)) (by simpa using hb.const_mul ‖u‖) hM
    (by simpa only [hw] using hv u)
  have h2 : (G.map fun x => ⟪u, x⟫) =
      (gaussianReal 0 (Var[fun x => ⟪u, x⟫; (G : Measure H)]).toNNReal).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]
    have h3 := IsGaussian.map_eq_gaussianReal (μ := (G : Measure H)) (innerSL ℝ u)
    have h4 : ∫ x, (innerSL ℝ u) x ∂(G : Measure H) = 0 := by
      have h5 := (innerSL ℝ u).integral_comp_comm (IsGaussian.integrable_id (μ := (G : Measure H)))
      simp only [id_eq, hG, map_zero] at h5
      exact h5
    rw [h4] at h3
    exact h3
  rw [h2]
  refine h1.congr fun n => ?_
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure,
    Measure.coe_toProbabilityMeasure, Measure.map_map (by fun_prop) (hSm n)]
  rfl

end Array

end CovarianceLoss.TraceClass

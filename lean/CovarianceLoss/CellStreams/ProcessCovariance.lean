import CovarianceLoss.CellStreams.ProcessMartingale
import CovarianceLoss.ContinuationLimit.HilbertLimit
import CovarianceLoss.Intervention.ProjectionTail















namespace CovarianceLoss.CellStreams

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.ContinuationLimit CovarianceLoss.HilbertCoupling
open CovarianceLoss.Intervention (coordinateTests of_mem_coordinateTests countable_coordinateTests
  tendsto_traceNorm_of_coordinates exists_projections inner_featureCovariance)
open scoped Topology ENNReal RealInnerProductSpace

universe u

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
 
theorem tendsto_inner_of_traceNorm {ι : Type*} {l : Filter ι} {A : ι → H →L[ℝ] H}
    (h : Tendsto (fun i => traceNorm (A i)) l (𝓝 0)) (x y : H) :
    Tendsto (fun i => ⟪A i x, y⟫) l (𝓝 0) := by
  have hc := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).tendsto.comp h
  rw [ENNReal.toReal_zero] at hc
  have he := h.eventually (gt_mem_nhds (by simp : (0 : ℝ≥0∞) < ∞))
  have hc' := (hc.mul_const ‖x‖).mul_const ‖y‖
  rw [zero_mul, zero_mul] at hc'
  refine squeeze_zero_norm' ?_ hc'
  filter_upwards [he] with i hi
  exact ((traceNorm_le_ofReal_iff ENNReal.toReal_nonneg).mp
    (ENNReal.ofReal_toReal hi.ne).ge).coeff x y

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {E : Type u}
  [MeasurableSpace E] {Φ : E → H} {B : ℝ} {p : Measure E} [IsProbabilityMeasure p]
  (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
include hΦ hB




theorem tendsto_integral_coordinateTests {ι : Type*} {l : Filter ι} {q : ι → Measure E}
    [∀ i, IsProbabilityMeasure (q i)]
    (hm : Tendsto (fun i => ∫ z, Φ z ∂q i) l (𝓝 (∫ z, Φ z ∂p)))
    (hC : Tendsto (fun i => traceNorm (featureCovariance (q i) Φ - featureCovariance p Φ)) l (𝓝 0))
    (U : ℕ → Submodule ℝ H) [∀ j, FiniteDimensional ℝ (U j)] {g : E → ℝ}
    (hg : g ∈ coordinateTests Φ U) :
    Tendsto (fun i => ∫ y, g y ∂q i) l (𝓝 (∫ y, g y ∂p)) := by
  have h2 (r : Measure E) [IsProbabilityMeasure r] : MemLp Φ 2 r := memLp_two_of_norm_le hΦ hB r
  have hin (r : Measure E) [IsProbabilityMeasure r] (x : H) :
      ∫ y, ⟪Φ y, x⟫ ∂r = ⟪∫ y, Φ y ∂r, x⟫ := by
    simpa only [real_inner_comm x] using integral_inner (𝕜 := ℝ) ((h2 r).integrable one_le_two) x
  have hmx (x : H) : Tendsto (fun i => ⟪∫ y, Φ y ∂q i, x⟫) l (𝓝 ⟪∫ y, Φ y ∂p, x⟫) :=
    hm.inner tendsto_const_nhds
  rcases hg with ⟨j, rfl⟩ | hg | hg
  · set e := fun k => (stdOrthonormalBasis ℝ (U j) k : H) with he
    have heo : Orthonormal ℝ e :=
      (stdOrthonormalBasis ℝ (U j)).orthonormal.comp_linearIsometry (U j).subtypeₗᵢ
    have hres (x : H) : x - (U j).starProjection x = residualMap e Finset.univ x := by
      rw [residualMap_apply, (stdOrthonormalBasis ℝ (U j)).starProjection_eq_sum_rankOne]
      simp only [sum_apply, InnerProductSpace.rankOne_apply, he]
    have hfin (r : Measure E) [IsProbabilityMeasure r] :
        ∫ y, ‖Φ y - (U j).starProjection (Φ y)‖ ^ 2 ∂r =
          featureVariance r Φ - ∑ k, featureVariance r (fun y => ⟪e k, Φ y⟫) +
            ‖residualMap e Finset.univ (∫ y, Φ y ∂r)‖ ^ 2 := by
      rw [← featureVariance_residual heo Finset.univ (h2 r), featureVariance,
        (residualMap e Finset.univ).integral_comp_comm ((h2 r).integrable one_le_two)]
      simp only [hres]
      ring
    simp only [hfin]
    obtain ⟨h3, h4⟩ := tendsto_featureVariance_of_trace (fun i => h2 (q i)) (h2 p) hC
    exact (h3.sub (tendsto_finsetSum _ fun k _ => h4 (e k))).add
      ((((residualMap e Finset.univ).continuous.tendsto _).comp hm).norm.pow 2)
  · obtain ⟨j, k, rfl⟩ := Set.mem_iUnion.1 hg
    simp only [hin]
    exact hmx _
  · obtain ⟨j, k, rfl⟩ := Set.mem_iUnion.1 hg
    have h3 (r : Measure E) [IsProbabilityMeasure r] (x y : H) :
        ∫ z, ⟪Φ z, x⟫ * ⟪Φ z, y⟫ ∂r =
          ⟪featureCovariance r Φ x, y⟫ + ⟪∫ z, Φ z ∂r, x⟫ * ⟪∫ z, Φ z ∂r, y⟫ := by
      rw [inner_featureCovariance (h2 r)]
      ring
    simp only [h3]
    refine Tendsto.add ?_ ((hmx _).mul (hmx _))
    have h4 := (tendsto_inner_of_traceNorm hC (stdOrthonormalBasis ℝ (U j) k.1 : H)
      (stdOrthonormalBasis ℝ (U j) k.2 : H)).add_const
        ⟪featureCovariance p Φ (stdOrthonormalBasis ℝ (U j) k.1 : H),
          (stdOrthonormalBasis ℝ (U j) k.2 : H)⟫
    simpa only [sub_apply, inner_sub_left, sub_add_cancel, zero_add] using h4




theorem exists_tests_traceNorm_lt (U : ℕ → Submodule ℝ H) [∀ j, FiniteDimensional ℝ (U j)]
    (hU : ∀ x, Tendsto (fun j => (U j).starProjection x) atTop (𝓝 x)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ G : Finset (E → ℝ), (∀ g ∈ G, g ∈ coordinateTests Φ U) ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (q : Measure E) [IsProbabilityMeasure q],
        (∀ g ∈ G, |∫ y, g y ∂q - ∫ y, g y ∂p| < δ) →
          traceNorm (featureCovariance q Φ - featureCovariance p Φ) < ε := by
  classical
  have hne : (coordinateTests Φ U).Nonempty := ⟨_, Or.inl ⟨0, rfl⟩⟩
  obtain ⟨f, hf⟩ := (countable_coordinateTests Φ U).exists_eq_range hne
  by_contra hcon
  push Not at hcon
  have h1 (N : ℕ) : ∃ q : ProbabilityMeasure E,
      (∀ i < N, |∫ y, f i y ∂(q : Measure E) - ∫ y, f i y ∂p| < 1 / ((N : ℝ) + 1)) ∧
        ε ≤ traceNorm (featureCovariance (q : Measure E) Φ - featureCovariance p Φ) := by
    obtain ⟨q, hq, h3, h4⟩ := hcon ((Finset.range N).image f) (fun g hg => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hg
      rw [hf]
      exact Set.mem_range_self i) (1 / ((N : ℝ) + 1)) (by positivity)
    exact ⟨⟨q, hq⟩, fun i hi => h3 _ (Finset.mem_image_of_mem f (Finset.mem_range.2 hi)), h4⟩
  choose q hq1 hq2 using h1
  have h2 := tendsto_traceNorm_of_coordinates (q := fun N => (q N : Measure E)) (p := p)
    (l := atTop) hΦ hB U hU fun g hg => by
      rw [hf] at hg
      obtain ⟨i, rfl⟩ := hg
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [eventually_gt_atTop i] with N hN
      rw [Real.norm_eq_abs]
      exact (hq1 N i hN).le
  obtain ⟨N, hN⟩ := (h2.eventually (gt_mem_nhds hε)).exists
  exact absurd (hq2 N) (not_le.2 hN)

variable [StandardBorelSpace E] [Nonempty E] {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)




theorem tendsto_measure_exists_traceNorm {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    (hbt : Tendsto b atTop atTop) (S : ℕ → ProbabilityMeasure E)
    (hm : Tendsto (fun n => ∫ z, Φ z ∂(S n : Measure E)) atTop (𝓝 (∫ z, Φ z ∂p)))
    (hC : Tendsto (fun n => traceNorm (featureCovariance (S n : Measure E) Φ -
      featureCovariance p Φ)) atTop (𝓝 0)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun n => processLaw (hb n) hc0 hc1 (S n) {y | ∃ k, ε ≤ traceNorm
      (featureCovariance (localState (b n) c (S n) y k) Φ - featureCovariance p Φ)}) atTop
        (𝓝 0) := by
  obtain ⟨U, -, hfin, hU⟩ := exists_projections H
  obtain ⟨G, hG, δ, hδ, hq⟩ := exists_tests_traceNorm_lt (p := p) hΦ hB U hU hε
  have hbd : ∀ g ∈ G, ∃ C, ∀ y, ‖g y‖ ≤ C := fun g hg =>
    (of_mem_coordinateTests hΦ hB (hG g hg)).2
  choose! C hC' using hbd
  have h1 : ∀ᶠ n in atTop, ∀ g ∈ G, |∫ y, g y ∂(S n : Measure E) - ∫ y, g y ∂p| < δ / 2 := by
    refine (Filter.eventually_all_finset G).2 fun g hg => ?_
    have h3 := tendsto_integral_coordinateTests (q := fun n => (S n : Measure E)) hΦ hB hm hC U
      (hG g hg)
    have h4 := (h3.sub_const (∫ y, g y ∂p)).abs
    rw [sub_self, abs_zero] at h4
    exact h4.eventually_lt_const (half_pos hδ)
  have h2 : Tendsto (fun n => ∑ g ∈ G,
      ENNReal.ofReal (16 * c ^ 2 * C g ^ 2 / b n / (δ / 2) ^ 2)) atTop (𝓝 0) := by
    have h3 : ∀ g ∈ G, Tendsto (fun n => ENNReal.ofReal (16 * c ^ 2 * C g ^ 2 / b n / (δ / 2) ^ 2))
        atTop (𝓝 0) := fun g _ => by
      have h4 := ((hbt.const_div_atTop (16 * c ^ 2 * C g ^ 2)).div_const ((δ / 2) ^ 2))
      rw [zero_div] at h4
      have h5 := (ENNReal.continuous_ofReal.tendsto 0).comp h4
      rw [ENNReal.ofReal_zero] at h5
      exact h5
    simpa using tendsto_finsetSum G h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h1] with n hn
  refine (measure_mono (t := ⋃ g ∈ G, {y | ∃ k, δ / 2 ≤
    ‖∫ z, g z ∂localState (b n) c (S n) y k - ∫ z, g z ∂(S n : Measure E)‖}) ?_).trans
      ((measure_biUnion_finset_le G _).trans (Finset.sum_le_sum fun g hg =>
        measure_exists_le_process (hb n) hc0 hc1 (S n)
          (of_mem_coordinateTests hΦ hB (hG g hg)).1.stronglyMeasurable (hC' g hg) (half_pos hδ)))
  rintro y ⟨k, hk⟩
  by_contra hy
  have hpk := isProbabilityMeasure_localState (z := y) (S₀ := (S n : Measure E)) (hb n) hc0 hc1 k
  refine absurd hk (not_le.2 (hq _ fun g hg => ?_))
  have h3 : ‖∫ z, g z ∂localState (b n) c (S n) y k - ∫ z, g z ∂(S n : Measure E)‖ < δ / 2 := by
    by_contra h4
    exact hy (Set.mem_iUnion₂.2 ⟨g, hg, k, not_lt.1 h4⟩)
  rw [Real.norm_eq_abs] at h3
  have h4 := abs_sub_le (∫ z, g z ∂localState (b n) c (S n) y k) (∫ z, g z ∂(S n : Measure E))
    (∫ z, g z ∂p)
  linarith [hn g hg]

end CovarianceLoss.CellStreams

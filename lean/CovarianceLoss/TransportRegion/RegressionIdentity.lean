import CovarianceLoss.TransportRegion.LowerEdgeRows


























open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Dirichlet
  CovarianceLoss.HilbertCoupling CovarianceLoss.TraceClass
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

section Kernel

variable {E H : Type*} [MeasurableSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}
  {q : Measure E} [IsProbabilityMeasure q] {κ : Kernel E E} [IsMarkovKernel κ]





theorem condExp_sub_eq_starProjection_of_rows (hκ : κ ∘ₘ q = q) (hΦ : StronglyMeasurable Φ)
    (hi : Integrable Φ q) (K : Submodule ℝ H) [K.HasOrthogonalProjection] (m : H)
    (hrow : ∀ᵐ e ∂q, ∀ᵐ y ∂κ e, Φ y - ∫ z, Φ z ∂κ e ∈ Kᗮ)
    (hmean : ∀ᵐ e ∂q, (∫ z, Φ z ∂κ e) - m ∈ K) :
    q[fun e ↦ Φ e - m | MeasurableSpace.comap (fun e ↦ K.starProjection (Φ e - m)) inferInstance]
      =ᵐ[q] fun e ↦ K.starProjection (Φ e - m) := by
  have hZm : Measurable fun e ↦ Φ e - m := hΦ.measurable.sub measurable_const
  have hPm : Measurable fun e ↦ K.starProjection (Φ e - m) :=
    K.starProjection.measurable.comp hZm
  have hZi : Integrable (fun e ↦ Φ e - m) q := hi.sub (integrable_const m)
  have hPi : Integrable (fun e ↦ K.starProjection (Φ e - m)) q :=
    K.starProjection.integrable_comp hZi
  have hΦκ : ∀ᵐ e ∂q, Integrable Φ (κ e) :=
    Measure.ae_integrable_of_integrable_comp (by rwa [hκ])
  refine (ae_eq_condExp_of_forall_setIntegral_eq hPm.comap_le hZi
    (fun s _ _ ↦ hPi.integrableOn) (fun s hs _ ↦ ?_)
    (comap_measurable _).stronglyMeasurable.aestronglyMeasurable).symm
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
  have hsm : MeasurableSet ((fun e ↦ K.starProjection (Φ e - m)) ⁻¹' B) := hPm hB
  have hFi : Integrable (((fun e ↦ K.starProjection (Φ e - m)) ⁻¹' B).indicator
      fun e ↦ (Φ e - m) - K.starProjection (Φ e - m)) q := (hZi.sub hPi).indicator hsm
  have hzero : ∫ e in (fun e ↦ K.starProjection (Φ e - m)) ⁻¹' B,
      ((Φ e - m) - K.starProjection (Φ e - m)) ∂q = 0 := by
    rw [← integral_indicator hsm, ← invariant_average hκ hFi]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hrow, hmean, hΦκ] with e he hme hie
    have hpt : ∀ᵐ y ∂κ e, K.starProjection (Φ y - m) = (∫ z, Φ z ∂κ e) - m := by
      filter_upwards [he] with y hy
      have hsplit : Φ y - m = (Φ y - ∫ z, Φ z ∂κ e) + ((∫ z, Φ z ∂κ e) - m) := by abel
      rw [hsplit, map_add, (Submodule.starProjection_apply_eq_zero_iff K).2 hy, zero_add,
        Submodule.starProjection_eq_self_iff.2 hme]
    change ∫ y, ((fun e ↦ K.starProjection (Φ e - m)) ⁻¹' B).indicator
      (fun e ↦ (Φ e - m) - K.starProjection (Φ e - m)) y ∂κ e = 0
    by_cases hcB : (∫ z, Φ z ∂κ e) - m ∈ B
    · have hc : (((fun e ↦ K.starProjection (Φ e - m)) ⁻¹' B).indicator
          fun e ↦ (Φ e - m) - K.starProjection (Φ e - m)) =ᵐ[κ e]
          fun y ↦ Φ y - ∫ z, Φ z ∂κ e := by
        filter_upwards [hpt] with y hy
        have hys : y ∈ (fun e ↦ K.starProjection (Φ e - m)) ⁻¹' B := by
          change K.starProjection (Φ y - m) ∈ B
          rw [hy]
          exact hcB
        rw [Set.indicator_of_mem hys]
        change (Φ y - m) - K.starProjection (Φ y - m) = Φ y - ∫ z, Φ z ∂κ e
        rw [hy]
        abel
      rw [integral_congr_ae hc, integral_sub hie (integrable_const _), integral_const,
        probReal_univ, one_smul, sub_self]
    · have hc : (((fun e ↦ K.starProjection (Φ e - m)) ⁻¹' B).indicator
          fun e ↦ (Φ e - m) - K.starProjection (Φ e - m)) =ᵐ[κ e] fun _ ↦ (0 : H) := by
        filter_upwards [hpt] with y hy
        have hys : y ∉ (fun e ↦ K.starProjection (Φ e - m)) ⁻¹' B := by
          change ¬ K.starProjection (Φ y - m) ∈ B
          rw [hy]
          exact hcB
        rw [Set.indicator_of_notMem hys]
      rw [integral_congr_ae hc, integral_zero]
  rw [integral_sub hZi.integrableOn hPi.integrableOn, sub_eq_zero] at hzero
  exact hzero.symm

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in


theorem featureVariance_comp_eq (T : H →L[ℝ] H) (hi : MemLp Φ 2 q) :
    featureVariance q (fun e ↦ T (Φ e)) = ∫ e, ‖T (Φ e - ∫ z, Φ z ∂q)‖ ^ 2 ∂q := by
  have hT : MemLp (fun e ↦ T (Φ e)) 2 q := T.comp_memLp' hi
  rw [featureVariance_eq hT, T.integral_comp_comm (hi.integrable (by norm_num))]
  simp only [map_sub]

end Kernel

section Rule

universe u v

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a) {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {Φ : E → H}

attribute [local instance] probabilityMeasure_standardBorel law_nonempty



theorem condExp_centered_eq_starProjection_of_projection (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (K : Submodule ℝ H)
    [K.HasOrthogonalProjection]
    (hU : ∀ᵐ ω ∂R.jointLaw ha n x,
      centeredTerminal R ha Φ n x ω = K.starProjection (centeredInitial R Φ n x ω)) :
    (R.opinion n x)[fun e ↦ Φ e - ∫ z, Φ z ∂R.opinion n x |
        MeasurableSpace.comap
          (fun e ↦ K.starProjection (Φ e - ∫ z, Φ z ∂R.opinion n x)) inferInstance]
      =ᵐ[R.opinion n x] fun e ↦ K.starProjection (Φ e - ∫ z, Φ z ∂R.opinion n x) :=
  condExp_sub_eq_starProjection_of_rows (R.invariant n x) hΦ (hi.integrable (by norm_num)) K _
    (ae_ae_sub_rowMean_mem_orthogonal R ha n x hΦ hi K hU)
    (ae_rowMean_sub_mem R ha n x hΦ hi K hU)



theorem featureLoss_eq_of_projection (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (hU : ∀ᵐ ω ∂R.jointLaw ha n x,
      centeredTerminal R ha Φ n x ω = K.starProjection (centeredInitial R Φ n x ω)) :
    R.featureLoss Φ n x = n / (a + n + 1) *
      featureVariance (R.opinion n x) (fun e ↦ Kᗮ.starProjection (Φ e)) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  let : Countable w := countable_orthonormal b.orthonormal
  have hiΨ : MemLp (fun e ↦ Kᗮ.starProjection (Φ e)) 2 (R.opinion n x) :=
    Kᗮ.starProjection.comp_memLp' hi
  have htr := residual_trace R ha b n x hΦ hi
  have he : (fun i : w ↦ (n : ℝ) * ⟪((a + n + 1)⁻¹ • featureCovariance (R.opinion n x) Φ -
      featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x)) (b i), b i⟫) =
      fun i ↦ (n : ℝ) * (a + n + 1)⁻¹ * ⟪featureCovariance (R.opinion n x)
        (fun e ↦ Kᗮ.starProjection (Φ e)) (b i), b i⟫ := by
    funext i
    have hf : (fun e ↦ ⟪Kᗮ.starProjection (b i), Φ e⟫) =
        fun e ↦ ⟪b i, Kᗮ.starProjection (Φ e)⟫ :=
      funext fun e ↦ Submodule.inner_starProjection_left_eq_right _ _ _
    rw [inner_residual_of_projection R ha n x hΦ hi K hU, featureCovariance_diagonal hi,
      featureCovariance_diagonal hiΨ, hf, mul_assoc]
  rw [he] at htr
  rw [htr.unique ((featureCovariance_trace b hiΨ).mul_left ((n : ℝ) * (a + n + 1)⁻¹)),
    div_eq_mul_inv]

include ha in




theorem exists_regression_projection_of_equality_of_memLp (n : ℕ) (hn : 1 ≤ n) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x))
    (hW :
      let q := R.opinion n x
      let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂q)
      let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
      let L' := (stickLaw (a + n) (by positivity) q).map
        (F ∘ fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E))
      let W := Real.sqrt (quadraticTransportSq L L').toReal
      W ^ 2 = R.featureLoss Φ n x) :
    ∃ (K : Submodule ℝ H) (_ : K.HasOrthogonalProjection),
      (R.opinion n x)[fun e ↦ Φ e - ∫ z, Φ z ∂R.opinion n x |
          MeasurableSpace.comap
            (fun e ↦ K.starProjection (Φ e - ∫ z, Φ z ∂R.opinion n x)) inferInstance]
        =ᵐ[R.opinion n x] (fun e ↦ K.starProjection (Φ e - ∫ z, Φ z ∂R.opinion n x)) ∧
      R.featureLoss Φ n x = n / (a + n + 1) *
        ∫ e, ‖Kᗮ.starProjection (Φ e - ∫ z, Φ z ∂R.opinion n x)‖ ^ 2 ∂R.opinion n x := by
  obtain ⟨K, hK, hU⟩ := exists_projection_of_equality_of_memLp R ha n hn x hΦ hi hW
  refine ⟨K, hK, condExp_centered_eq_starProjection_of_projection R ha n x hΦ hi K hU, ?_⟩
  rw [featureLoss_eq_of_projection R ha n x hΦ hi K hU, featureVariance_comp_eq _ hi]

include ha in






theorem exists_regression_projection_fraction_of_memLp (n : ℕ) (hn : 1 ≤ n) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x))
    (hW :
      let q := R.opinion n x
      let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂q)
      let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
      let L' := (stickLaw (a + n) (by positivity) q).map
        (F ∘ fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E))
      let W := Real.sqrt (quadraticTransportSq L L').toReal
      W ^ 2 = R.featureLoss Φ n x) :
    let σ := Real.sqrt (n / (a + n + 1) * featureVariance (R.opinion n x) Φ)
    0 < σ → ∃ (K : Submodule ℝ H) (_ : K.HasOrthogonalProjection),
      (R.opinion n x)[fun e ↦ Φ e - ∫ z, Φ z ∂R.opinion n x |
          MeasurableSpace.comap
            (fun e ↦ K.starProjection (Φ e - ∫ z, Φ z ∂R.opinion n x)) inferInstance]
        =ᵐ[R.opinion n x] (fun e ↦ K.starProjection (Φ e - ∫ z, Φ z ∂R.opinion n x)) ∧
      R.featureLoss Φ n x / σ ^ 2 =
        (∫ e, ‖Kᗮ.starProjection (Φ e - ∫ z, Φ z ∂R.opinion n x)‖ ^ 2 ∂R.opinion n x) /
          ∫ e, ‖Φ e - ∫ z, Φ z ∂R.opinion n x‖ ^ 2 ∂R.opinion n x := by
  intro σ hσ
  have hpos : 0 < n / (a + n + 1) * featureVariance (R.opinion n x) Φ := Real.sqrt_pos.1 hσ
  have hσ2 : σ ^ 2 = n / (a + n + 1) * featureVariance (R.opinion n x) Φ := Real.sq_sqrt hpos.le
  have hc : (n : ℝ) / (a + n + 1) ≠ 0 := fun h0 ↦ hpos.ne' (by rw [h0, zero_mul])
  obtain ⟨K, hK, hreg, hloss⟩ :=
    exists_regression_projection_of_equality_of_memLp R ha n hn x hΦ hi hW
  refine ⟨K, hK, hreg, ?_⟩
  rw [hloss, hσ2, featureVariance_eq hi, mul_div_mul_left _ _ hc]

end Rule

end CovarianceLoss.TransportRegion

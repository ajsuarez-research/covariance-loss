import CovarianceLoss.GaussianInterval.EmpiricalCoverage

open MeasureTheory Filter Topology InnerProductSpace
open CovarianceLoss.GaussianInterval
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.HilbertCoupling

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem TraceNormLE.diagonal {A : H →L[ℝ] H} {c v : ℝ} (h : TraceNormLE A c)
    {ι : Type*} {b : ι → H} (hb : Orthonormal ℝ b)
    (hs : HasSum (fun i ↦ ⟪A (b i), b i⟫) v) : ‖v‖ ≤ c := by
  classical
  refine le_of_tendsto hs.norm (Eventually.of_forall fun s ↦ (norm_sum_le _ _).trans ?_)
  let e := (Fintype.equivFin s).symm
  let u := fun i ↦ (e i).val
  have hu : Function.Injective u := Subtype.val_injective.comp e.injective
  have ht := h _ _ _ (hb.comp u hu) (hb.comp u hu)
  rw [← s.sum_attach (fun i ↦ ‖⟪A (b i), b i⟫‖)]
  exact (e.sum_comp (fun i ↦ ‖⟪A (b i.val), b i.val⟫‖)).symm.le.trans ht

variable [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {E : Type*} [MeasurableSpace E] {Φ : E → H}
  {p q : Measure E} [IsProbabilityMeasure p] [IsProbabilityMeasure q]

theorem TraceNormLE.featureVariance_sub {c : ℝ}
    (h : TraceNormLE (featureCovariance q Φ - featureCovariance p Φ) c)
    (hq : MemLp Φ 2 q) (hp : MemLp Φ 2 p) :
    ‖featureVariance q Φ - featureVariance p Φ‖ ≤ c := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℝ H
  let : Countable w := countable_orthonormal b.orthonormal
  apply h.diagonal b.orthonormal
  exact ((featureCovariance_trace b hq).sub (featureCovariance_trace b hp)).congr_fun
    fun i ↦ inner_sub_left _ _ _

theorem tendsto_featureVariance_of_trace {ι : Type*} {l : Filter ι}
    {Q : ι → Measure E} [∀ i, IsProbabilityMeasure (Q i)]
    (hq : ∀ i, MemLp Φ 2 (Q i)) (hp : MemLp Φ 2 p)
    (ht : Tendsto (fun i ↦ traceNorm (featureCovariance (Q i) Φ - featureCovariance p Φ))
      l (𝓝 0)) :
    Tendsto (fun i ↦ featureVariance (Q i) Φ) l (𝓝 (featureVariance p Φ)) ∧
      ∀ u : H, Tendsto (fun i ↦ featureVariance (Q i) (fun x ↦ ⟪u, Φ x⟫)) l
        (𝓝 (featureVariance p (fun x ↦ ⟪u, Φ x⟫))) := by
  have hc := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).tendsto.comp ht
  rw [ENNReal.toReal_zero] at hc
  have he := ht.eventually (gt_mem_nhds (by simp : (0 : ℝ≥0∞) < ∞))
  constructor
  · refine tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero' (Eventually.of_forall fun i ↦ norm_nonneg _) ?_ hc)
    filter_upwards [he] with i hi
    exact ((traceNorm_le_ofReal_iff ENNReal.toReal_nonneg).mp
      (ENNReal.ofReal_toReal hi.ne).ge).featureVariance_sub (hq i) hp
  · intro u
    have hc' := (hc.mul_const ‖u‖).mul_const ‖u‖
    rw [zero_mul, zero_mul] at hc'
    refine tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero' (Eventually.of_forall fun i ↦ norm_nonneg _) ?_ hc')
    filter_upwards [he] with i hi
    rw [← featureCovariance_diagonal (hq i), ← featureCovariance_diagonal hp,
      ← inner_sub_left]
    exact ((traceNorm_le_ofReal_iff ENNReal.toReal_nonneg).mp
      (ENNReal.ofReal_toReal hi.ne).ge).coeff u u

end CovarianceLoss.HilbertCoupling

import CovarianceLoss.RegressionLimit
import Mathlib.MeasureTheory.Measure.LevyConvergence

open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open scoped NNReal ENNReal RealInnerProductSpace

namespace CovarianceLoss.HilbertCoupling.FixedDesign

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem positive_limit {C : H →L[ℝ] H} (hc : IsUnit C)
    (hp : ∀ u : H, u ≠ 0 → 0 < ⟪u, C u⟫) {σ : ℝ} (hs : 0 < σ) {u : H} (hu : u ≠ 0) :
    0 < σ ^ 2 * ⟪u, Ring.inverse C u⟫ := by
  have h : C (Ring.inverse C u) = u := DFunLike.congr_fun (Ring.mul_inverse_cancel C hc) u
  have hne : Ring.inverse C u ≠ 0 := fun hz ↦ hu (by rw [← h, hz, map_zero])
  have he := hp _ hne
  rw [h, real_inner_comm] at he
  exact mul_pos (sq_pos_of_pos hs) he

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

noncomputable def partialGaussian (V : ℕ → H →L[ℝ] H) (x : ℕ → H) (s : ℕ → ℝ)
    (n k : ℕ) : ProbabilityMeasure H :=
  ⟨blockLaw (weights V x s n k) (gaussianReal 0 1), inferInstance⟩

variable {V : ℕ → H →L[ℝ] H} {x : ℕ → H} {s : ℕ → ℝ} {c : ℝ}

theorem Updates.projected_limit (h : Updates V x)
    (h0 : (V 0).IsPositive) (hv : Tendsto V atTop (𝓝 0))
    (hs : ∀ j, s j ^ 2 * gain (V j) (x j) = c) (hc : 0 ≤ c)
    (n : ℕ) (u : H) :
    Tendsto (fun j ↦ (partialGaussian V x s n j).map (fun y ↦ ⟪u, y⟫)) atTop
      (𝓝 (⟨gaussianReal 0 (c * ⟪u, V n u⟫).toNNReal, inferInstance⟩ :
        ProbabilityMeasure ℝ)) := by
  have hf : Continuous (fun T : H →L[ℝ] H ↦ c * ⟪u, T u⟫) := by fun_prop
  have hv' := hf.continuousAt.tendsto.comp
    (hv.comp (tendsto_atTop_mono (f := id) (fun j ↦ Nat.le_add_left j n) tendsto_id))
  have hz : (0 : H →L[ℝ] H) u = 0 := rfl
  rw [hz, inner_zero_right, mul_zero] at hv'
  have he : Tendsto (fun k ↦ ∑ i, ⟪u, weights V x s n k i⟫ ^ 2) atTop
      (𝓝 (c * ⟪u, V n u⟫)) := by
    have ht := hv'.const_sub (c * ⟪u, V n u⟫)
    rw [sub_zero] at ht
    exact ht.congr fun k ↦ (eq_sub_iff_add_eq.mpr (h.conjugate_sum hs n k u)).symm
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t ↦ ?_
  have heq (k : ℕ) :
      ((partialGaussian V x s n k : ProbabilityMeasure H) : Measure H).map (fun y ↦ ⟪u, y⟫) =
        gaussianReal 0 (∑ i, (⟪u, weights V x s n k i⟫ ^ 2).toNNReal) :=
    gaussian_block (weights V x s n k) u
  simp only [ProbabilityMeasure.toMeasure_map, heq, charFun_gaussianReal, NNReal.coe_sum,
    Real.coe_toNNReal _ (sq_nonneg _), ProbabilityMeasure.coe_mk,
    Real.coe_toNNReal _ (mul_nonneg hc ((h.positive h0 n).inner_nonneg_right u))]
  exact (tendsto_const_nhds.sub
    (((Complex.continuous_ofReal.continuousAt.tendsto.comp he).mul_const
      ((t : ℂ) ^ 2)).div_const 2)).cexp

theorem Updates.full_gaussian [FiniteDimensional ℝ H] (h : Updates V x)
    (h0 : (V 0).IsPositive) (hv : Tendsto V atTop (𝓝 0))
    (hs : ∀ j, s j ^ 2 * gain (V j) (x j) = c) (hc : 0 ≤ c) (n : ℕ) :
    ∃ L : ProbabilityMeasure H, (∀ u : H,
      (L : Measure H).map (fun y ↦ ⟪u, y⟫) = gaussianReal 0 (c * ⟪u, V n u⟫).toNNReal) ∧
      Tendsto (partialGaussian V x s n) atTop (𝓝 L) := by
  let f (u : H) := charFun (gaussianReal 0 (c * ⟪u, V n u⟫).toNNReal) 1
  have hf : Continuous f := by
    unfold f
    simp_rw [charFun_gaussianReal, Real.coe_toNNReal _ (mul_nonneg hc
      ((h.positive h0 n).inner_nonneg_right _))]
    have hm : Continuous (fun u : H ↦ c * ⟪u, V n u⟫) :=
      continuous_const.mul (continuous_id.inner (V n).continuous)
    exact Complex.continuous_exp.comp (continuous_const.sub
      (((Complex.continuous_ofReal.comp hm).mul continuous_const).div_const 2))
  have ht : IsTightMeasureSet (Set.range fun j ↦ (partialGaussian V x s n j : Measure H)) := by
    apply isTightMeasureSet_of_tendsto_charFun hf.continuousAt
    intro u
    have hlim := ProbabilityMeasure.tendsto_iff_tendsto_charFun.1
      (h.projected_limit h0 hv hs hc n u) 1
    refine hlim.congr fun j ↦ ?_
    rw [ProbabilityMeasure.toMeasure_map]
    have he := charFun_map_eq_charFun_map_inner_one
      (μ := (partialGaussian V x s n j : Measure H)) measurable_id.aemeasurable u
    simpa only [Measure.map_id, id_eq, real_inner_comm u] using he.symm
  obtain ⟨L, hL, hl⟩ := limit_of_tight_inner_laws ht (h.projected_limit h0 hv hs hc n)
  refine ⟨L, fun u ↦ ?_, hl⟩
  exact congrArg (fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ)) (hL u)

theorem Updates.exact_gaussian_completion [FiniteDimensional ℝ H] (h : Updates V x)
    (h0 : (V 0).IsPositive) (hv : Tendsto V atTop (𝓝 0))
    (hs : ∀ j, s j ^ 2 * gain (V j) (x j) = c) (hc : 0 ≤ c) :
    ∃ L : ℕ → ProbabilityMeasure H,
      (∀ n u, (L n : Measure H).map (fun y ↦ ⟪u, y⟫) =
        gaussianReal 0 (c * ⟪u, V n u⟫).toNNReal) ∧
      (∀ n, Tendsto (partialGaussian V x s n) atTop (𝓝 (L n))) ∧
      ∀ n k, blockLaw (weights V x s n k) (gaussianReal 0 1) ∗
        (L (n + k) : Measure H) = (L n : Measure H) := by
  choose L hg ht using h.full_gaussian h0 hv hs hc
  refine ⟨L, hg, ht, fun n k ↦ ?_⟩
  exact h.completed_law hs n k (fun j ↦ (L j : Measure H))
    (fun j u ↦ (c * ⟪u, V j u⟫).toNNReal) hg fun j u ↦
      Real.coe_toNNReal _ (mul_nonneg hc ((h.positive h0 j).inner_nonneg_right u))

end CovarianceLoss.HilbertCoupling.FixedDesign

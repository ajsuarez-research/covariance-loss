import CovarianceLoss.ContinuationLimit.ConditionalLimit









namespace CovarianceLoss.ContinuationLimit

open MeasureTheory ProbabilityTheory Filter Matrix
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.CovarianceOrder
open CovarianceLoss.SpectralCollapse
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u

variable {E : Type u} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {a : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : PersistentSmoother E) {p : openSimplex E}



theorem tendsto_wassersteinTwo_start_along (ha : 0 < a) (hcont : ContinuousAt S.kernel p)
    (W : Matrix E ι ℝ) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {u : ℕ → openSimplex E}
    (hu : Tendsto (fun k => (u k : EuclideanSpace ℝ E)) atTop (𝓝 p)) :
    Tendsto (fun k => wassersteinTwo
      (errorLaw (S.rule (a := a + n k) (by positivity) (u k)) (coordFeature W) (n k) 0 Fin.elim0)
      (multivariateGaussian 0 (continuationCov (S.kernel p) (p : EuclideanSpace ℝ E) W)))
      atTop (𝓝 0) := by
  have : Nonempty E := nonempty_of_openSimplex p
  refine tendsto_wassersteinTwo_errorLaw_of_local
    (fun k => S.rule (a := a + n k) (by positivity) (u k)) (fun k => by positivity)
    (stronglyMeasurable_coordFeature W) (norm_coordFeature_le W)
    (Ψ := fun y : E => EuclideanSpace.single y (1 : ℝ)) StronglyMeasurable.of_discrete (C := 1)
    (fun y => by simp) (ψ := (p : EuclideanSpace ℝ E)) (n := fun _ => 0) (m := n)
    (fun _ => Fin.elim0) (fun k => by simpa using ha.le) ?_ ?_ ?_
    (charFun_continuationGaussian (S.kernel p) p W) fun t ε hε => ?_
  · simpa using tendsto_atTop_add_const_left _ a (tendsto_natCast_atTop_atTop.comp hn)
  · simpa [Function.comp_def] using (tendsto_natCast_mul_inv_add a).comp hn
  · refine hu.congr fun k => ?_
    exact (integral_single_vecLaw (u k)).symm
  · obtain ⟨δ, hδ, h⟩ := exists_smoothedVariance_sub_le S hcont W t hε
    exact ⟨δ, hδ, Eventually.of_forall fun j k z hz => h _ _ _ _ z hz⟩




theorem exists_wassersteinTwo_startLimit_lt (ha : 0 < a) (hcont : ContinuousAt S.kernel p)
    {U : Matrix E ι ℝ} (hP : U * Uᵀ = simplexProjector E) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ u : openSimplex E,
      ‖(u : EuclideanSpace ℝ E) - p‖ < δ → wassersteinTwo
        ((startLaw S (b := a + n) (by positivity) u).map fun y =>
          √n • tangentCoord U (startLimit S (b := a + n) (by positivity) u y - u))
        (multivariateGaussian 0
          (tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U)) < ε := by
  by_contra! h
  choose n hn u hu hW using fun k : ℕ => h ((k : ℝ) + 1)⁻¹ (by positivity) k
  have h1 : Tendsto (fun k => (u k : EuclideanSpace ℝ E)) atTop (𝓝 p) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => (hu k).le) ?_
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h2 := tendsto_wassersteinTwo_start_along S ha hcont U
    (tendsto_atTop_mono hn tendsto_id) h1
  rw [continuationCov_eq_tangent (S.kernel p) p.2.2 hP] at h2
  obtain ⟨k, hk⟩ := (h2.eventually (gt_mem_nhds hε)).exists
  rw [errorLaw_start] at hk
  exact absurd hk (not_lt.2 (hW k))

end CovarianceLoss.ContinuationLimit

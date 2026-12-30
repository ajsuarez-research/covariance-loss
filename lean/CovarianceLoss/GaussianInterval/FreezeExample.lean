import CovarianceLoss.GaussianInterval.PredictiveDistribution
import CovarianceLoss.GaussianInterval.RecurrentFreezes


















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling CovarianceLoss.SpectralCollapse
open CovarianceLoss.PersistentCoverage
open scoped ENNReal NNReal Topology

section Base

variable {ι : Type*} [Fintype ι]




theorem posDef_covMatrix_Iic (q : Measure ℝ) [IsProbabilityMeasure q] [q.IsOpenPosMeasure]
    {t : ι → ℝ} (ht : Function.Injective t) :
    (covMatrix (fun i => (Set.Iic (t i)).indicator fun _ => (1 : ℝ)) q).PosDef := by
  classical
  have hL (i : ι) : MemLp ((Set.Iic (t i)).indicator fun _ => (1 : ℝ)) 2 q :=
    (memLp_const (1 : ℝ)).indicator measurableSet_Iic.nullMeasurableSet
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun u hu => ?_
  · ext i j
    rw [conjTranspose_apply, star_trivial, covMatrix_comm]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    rw [star_trivial, dotProduct_covMatrix hL]
    obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ,
        g = fun z => u ⬝ᵥ fun i => (Set.Iic (t i)).indicator (fun _ => (1 : ℝ)) z := ⟨_, rfl⟩
    have hgs : g = ∑ i, fun z => u i * (Set.Iic (t i)).indicator (fun _ => (1 : ℝ)) z := by
      rw [hg]
      funext z
      rw [Finset.sum_apply]
      rfl
    have hgL : MemLp g 2 q := hgs ▸ memLp_finsetSum' _ fun i _ => (hL i).const_mul (u i)
    rw [← hg]
    refine (variance_nonneg g q).lt_of_ne' fun h0 => hi ?_
    have h1 : ∀ᵐ z ∂q, g z = ∫ z, g z ∂q := ae_eq_integral_of_variance_eq_zero hgL h0
    obtain ⟨δ, hδ, hδt⟩ : ∃ δ > 0, ∀ j ≠ i, δ ≤ |t j - t i| := by
      rcases (univ.erase i).eq_empty_or_nonempty with h2 | h2
      · exact ⟨1, one_pos, fun j hj => absurd (mem_erase.2 ⟨hj, mem_univ j⟩) (by simp [h2])⟩
      · obtain ⟨j₀, hj₀, hmin⟩ := (univ.erase i).exists_min_image (fun j => |t j - t i|) h2
        exact ⟨|t j₀ - t i|, abs_pos.2 (sub_ne_zero.2 (ht.ne (mem_erase.1 hj₀).1)),
          fun j hj => hmin j (mem_erase.2 ⟨hj, mem_univ j⟩)⟩
    have hpos {a b : ℝ} (hab : a < b) : ∃ z ∈ Set.Ioo a b, g z = ∫ z, g z ∂q := by
      by_contra! h2
      have h3 : q (Set.Ioo a b) = 0 :=
        measure_mono_null (fun z hz => h2 z hz) (ae_iff.1 h1)
      exact (Measure.measure_Ioo_pos q).2 hab |>.ne' h3
    obtain ⟨z₁, hz₁, h2⟩ := hpos (show t i - δ < t i by linarith)
    obtain ⟨z₂, hz₂, h3⟩ := hpos (show t i < t i + δ by linarith)
    have h4 : g z₁ - g z₂ = u i := by
      rw [hg]
      simp only [dotProduct]
      rw [← sum_sub_distrib, sum_eq_single i]
      · rw [Set.indicator_of_mem (show z₁ ∈ Set.Iic (t i) from hz₁.2.le),
          Set.indicator_of_notMem (show z₂ ∉ Set.Iic (t i) from not_le.2 hz₂.1)]
        ring
      · intro j _ hj
        have h5 : z₁ ∈ Set.Iic (t j) ↔ z₂ ∈ Set.Iic (t j) := by
          have h6 := hδt j hj
          rcases le_total (t i) (t j) with h7 | h7
          · rw [abs_of_nonneg (sub_nonneg.2 h7)] at h6
            exact ⟨fun _ => Set.mem_Iic.2 (by linarith [hz₂.2]),
              fun _ => Set.mem_Iic.2 (by linarith [hz₁.2])⟩
          · rw [abs_of_nonpos (sub_nonpos.2 h7)] at h6
            exact ⟨fun h8 => absurd (Set.mem_Iic.1 h8) (not_le.2 (by linarith [hz₁.1])),
              fun h8 => absurd (Set.mem_Iic.1 h8) (not_le.2 (by linarith [hz₂.1]))⟩
        by_cases h8 : z₁ ∈ Set.Iic (t j)
        · rw [Set.indicator_of_mem h8, Set.indicator_of_mem (h5.1 h8), sub_self]
        · rw [Set.indicator_of_notMem h8, Set.indicator_of_notMem (mt h5.2 h8), sub_self]
      · exact fun h5 => absurd (mem_univ i) h5
    rw [← h4, h2, h3, sub_self]
    rfl

end Base

namespace StepPath

variable (w : StepWeights) (Q₀ : Measure ℝ) [IsProbabilityMeasure Q₀] (n : ℕ) (x : Fin n → ℝ)

 
noncomputable def opinionLaw (k : ℕ) (y : ℕ → ℝ) : ProbabilityMeasure ℝ :=
  ⟨w.forecast Q₀ n x k y, inferInstance⟩



theorem isCondLaw_opinionLaw (k : ℕ) : IsCondLaw (w.continuationLaw Q₀ n x)
    (futureFiltration ℝ x k) (fun y => y k) (opinionLaw w Q₀ n x k) where
  measurable := Measurable.subtype_mk
    ((w.future Q₀ n k).measurable.comp (show Measurable[futureFiltration ℝ x k]
      (withStart x k : (ℕ → ℝ) → _) from Measurable.of_comap_le le_rfl))
  condExp B hB := by
    have hG : StronglyMeasurable fun p : History (Fin n → ℝ) ℝ k × ℝ =>
        B.indicator (fun _ => (1 : ℝ)) p.2 :=
      ((measurable_const.indicator hB).comp measurable_snd).stronglyMeasurable
    have h1 := condExp_next (w.future Q₀ n) x k hG
      ((integrable_const (1 : ℝ)).indicator (measurable_pi_apply k hB))
    refine EventuallyEq.symm (h1.trans (ae_of_all _ fun y => ?_))
    exact (integral_indicator_const (1 : ℝ) hB).trans (by rw [smul_eq_mul, mul_one]; rfl)



theorem isAdaptedCid_workingPath : IsAdaptedCid (w.continuationLaw Q₀ n x) (futureFiltration ℝ x)
    fun k y => y k where
  adapted k := by
    have h1 : Measurable[futureFiltration ℝ x (k + 1)] (withStart x (k + 1) : (ℕ → ℝ) → _) :=
      Measurable.of_comap_le le_rfl
    exact (((measurable_pi_apply (Fin.last k)).comp measurable_snd).comp h1).stronglyMeasurable
  same_law k j κ hκ := by
    refine ⟨hκ.measurable, fun B hB => ?_⟩
    have hf : Measurable (B.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hB
    have hb (z : ℝ) : |B.indicator (fun _ => (1 : ℝ)) z| ≤ 1 := by
      by_cases hz : z ∈ B <;> simp [hz]
    have hm (l : ℕ) (y : ℕ → ℝ) : w.meanPath Q₀ (B.indicator fun _ => (1 : ℝ)) n x l y =
        (opinionLaw w Q₀ n x l y : Measure ℝ).real B := by
      rw [StepWeights.meanPath, integral_indicator_const _ hB, smul_eq_mul, mul_one]
      rfl
    have h1 := (w.martingale_meanPath Q₀ n x hf.stronglyMeasurable
      (StepWeights.memLp_of_bound hf hb)).condExp_ae_eq (Nat.le_add_right k j)
    have h2 := (isCondLaw_opinionLaw w Q₀ n x (k + j)).condExp B hB
    have h3 := (isCondLaw_opinionLaw w Q₀ n x k).condExp B hB
    have h4 : w.meanPath Q₀ (B.indicator fun _ => (1 : ℝ)) n x (k + j) =ᵐ[w.continuationLaw Q₀ n x]
        (w.continuationLaw Q₀ n x)[((fun y : ℕ → ℝ => y (k + j)) ⁻¹' B).indicator
          fun _ => (1 : ℝ) | futureFiltration ℝ x (k + j)] := by
      filter_upwards [h2] with y hy
      rw [hm, hy]
    have h5 := condExp_condExp_of_le (μ := w.continuationLaw Q₀ n x)
      (f := ((fun y : ℕ → ℝ => y (k + j)) ⁻¹' B).indicator fun _ => (1 : ℝ))
      ((futureFiltration ℝ x).mono (Nat.le_add_right k j)) ((futureFiltration ℝ x).le (k + j))
    filter_upwards [hκ.condExp B hB, h1, h3, h5,
      condExp_congr_ae (m := futureFiltration ℝ x k) h4] with y e1 e2 e3 e4 e5
    rw [e1, ← e3, ← hm, ← e2, e5, e4]

section Freeze

variable {ι : Type*} [Fintype ι] {t : ι → ℝ} (x₀ : Fin 0 → ℝ) {a : ℝ}

omit [Fintype ι] in
theorem distributionVector_opinionLaw (k : ℕ) (y : ℕ → ℝ) :
    distributionVector t (opinionLaw w Q₀ 0 x₀ k y) =
      meanVector w Q₀ (fun i => (Set.Iic (t i)).indicator fun _ => (1 : ℝ)) x₀ k y :=
  distributionVector_eq t _



theorem freeze_not_updateConditions [Nonempty ι] (ha : 0 < a) {U : (ℕ → ℝ) → Matrix ι ι ℝ}
    (hpos : ∀ᵐ y ∂((freezeSteps ha).continuationLaw Q₀ 0 x₀), (U y).PosDef) :
    ¬UpdateConditions ((freezeSteps ha).continuationLaw Q₀ 0 x₀) (futureFiltration ℝ x₀)
      (opinionLaw (freezeSteps ha) Q₀ 0 x₀) t U := by
  intro h
  have hf (i : ι) : Measurable ((Set.Iic (t i)).indicator fun _ => (1 : ℝ)) :=
    measurable_const.indicator measurableSet_Iic
  have hB (i : ι) (z : ℝ) : |(Set.Iic (t i)).indicator (fun _ => (1 : ℝ)) z| ≤ 1 := by
    by_cases hz : z ∈ Set.Iic (t i) <;> simp [hz]
  have h1 := ae_limit_eq_zero_of_recurrent_freezes
    (μ := (freezeSteps ha).continuationLaw Q₀ 0 x₀) (𝒢 := futureFiltration ℝ x₀)
    (P := fun k y => distributionVector t (opinionLaw (freezeSteps ha) Q₀ 0 x₀ k y))
    (A := fun k => {_y | freezeSteps ha k = 0}) (fun k => MeasurableSet.const _)
    fun k => ae_of_all _ fun y hy => by
      have h2 : freezeSteps ha k = 0 := hy
      simp only [distributionVector_opinionLaw]
      refine PiLp.ext fun i => ?_
      have h3 := (freezeSteps ha).meanPath_succ_of_bound Q₀ 0 x₀ (hf i) (hB i) k y
      rw [zero_add, h2, zero_mul] at h3
      exact sub_eq_zero.1 h3
  obtain ⟨y, h2, h3, h4⟩ := (h1.and (h.covariance.and hpos)).exists
  have h5 : ∃ᶠ k in atTop, freezeSteps ha k = 0 := by
    refine frequently_atTop.2 fun N => ⟨2 ^ (N + 3), ?_, freezeSteps_two_pow ha (by lia)⟩
    exact (Nat.lt_two_pow_self (n := N)).le.trans (Nat.pow_le_pow_right two_pos (by lia))
  have h6 := h2 h5 _ h3
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h7 := h4.diag_pos (i := i)
  rw [h6] at h7
  exact lt_irrefl _ h7






theorem freeze_distribution [DecidableEq ι] [Q₀.IsOpenPosMeasure] (ha : 0 < a)
    (ht : Function.Injective t) :
    ∃ (F : (ℕ → ℝ) → ProbabilityMeasure ℝ) (U : (ℕ → ℝ) → Matrix ι ι ℝ),
      (∀ᵐ y ∂((freezeSteps ha).continuationLaw Q₀ 0 x₀),
        Tendsto (fun k => opinionLaw (freezeSteps ha) Q₀ 0 x₀ k y) atTop (𝓝 (F y)) ∧
        (U y).PosDef ∧ Tendsto (fun k => realizedCovariance (fun k y =>
          distributionVector t (opinionLaw (freezeSteps ha) Q₀ 0 x₀ k y)) k y) atTop (𝓝 (U y))) ∧
      VectorConditionalLimit ((freezeSteps ha).continuationLaw Q₀ 0 x₀)
        (fun k => futureFiltration ℝ x₀ k)
          (fun (k : ℕ) y => √(k : ℝ) • whitening (realizedCovariance (fun k y =>
            distributionVector t (opinionLaw (freezeSteps ha) Q₀ 0 x₀ k y)) k y)
              (distributionVector t (F y) -
                distributionVector t (opinionLaw (freezeSteps ha) Q₀ 0 x₀ k y)))
            fun _ => ⟨stdGaussian (EuclideanSpace ℝ ι), inferInstance⟩ := by
  have hf (i : ι) : Measurable ((Set.Iic (t i)).indicator fun _ => (1 : ℝ)) :=
    measurable_const.indicator measurableSet_Iic
  have hB (i : ι) (z : ℝ) : |(Set.Iic (t i)).indicator (fun _ => (1 : ℝ)) z| ≤ 1 := by
    by_cases hz : z ∈ Set.Iic (t i) <;> simp [hz]
  have h0 := posDef_covMatrix_Iic Q₀ ht
  have hcid := isAdaptedCid_workingPath (freezeSteps ha) Q₀ 0 x₀
  have hQ := isCondLaw_opinionLaw (freezeSteps ha) Q₀ 0 x₀
  obtain ⟨F, -, hF⟩ := hcid.exists_limit_law hQ
  have hθ (i : ι) : ∀ᵐ y ∂((freezeSteps ha).continuationLaw Q₀ 0 x₀), Tendsto (fun k =>
      (freezeSteps ha).meanPath Q₀ ((Set.Iic (t i)).indicator fun _ => (1 : ℝ)) 0 x₀ k y) atTop
        (𝓝 (∫ z, (Set.Iic (t i)).indicator (fun _ => (1 : ℝ)) z ∂(F y : Measure ℝ))) :=
    (hcid.tendsto_predictive_integral hQ hF (hf i) (hB i)).2.1
  obtain ⟨h1, h2⟩ := studentizedLimit_workingPath (freezeSteps ha) Q₀ x₀ ha (freezeSteps_le ha)
    one_pos (StepWeights.tendsto_freeze_tailSum ha) hf hB h0 hθ
  have h3 := ae_tendsto_tailCovariance (freezeSteps ha) Q₀ x₀
    (ofRefresh_le_harmonic ha.le freeze_nonneg freeze_le_one)
      (StepWeights.tendsto_freeze_tailSum ha) hf hB
  refine ⟨F, limitCovMatrix (freezeSteps ha) Q₀
    (fun i => (Set.Iic (t i)).indicator fun _ => (1 : ℝ)) x₀, ?_, ?_⟩
  · filter_upwards [hF, h1, h3] with y e1 e2 e3
    refine ⟨e1, e2, ?_⟩
    simp only [distributionVector_opinionLaw]
    have e4 := e3.2
    rwa [one_smul] at e4
  · simp only [distributionVector_opinionLaw]
    simp only [distributionVector_eq]
    exact h2

end Freeze

end StepPath

end CovarianceLoss.GaussianInterval

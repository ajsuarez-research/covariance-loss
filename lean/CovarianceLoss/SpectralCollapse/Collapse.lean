import CovarianceLoss.SpectralCollapse.CredibleBall
import CovarianceLoss.SpectralCollapse.TangentEigenvalue














namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Filter CovarianceLoss.GaussianInterval
open scoped Topology

universe u

variable {E : Type u} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {a : ℝ}



theorem tendsto_measureReal_mem_credibleBall {R : HarmonicRule E a} {P : Measure E}
    [IsProbabilityMeasure P] {lam : ℂ} {f : E → ℂ} (ha : 0 < a) (h0 : lam ≠ 0) (h1 : ‖lam‖ ≤ 1)
    (hre : lam.re ≤ 1 / 2) (hf : 0 < ∫ y, ‖f y - ∫ z, f z ∂P‖ ^ 2 ∂P)
    (hlocal : IsLocalEigenfunction R P lam f) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P).real
      {ω | massVec P ∈ R.credibleBall (fun x => EuclideanSpace.single x (1 : ℝ)) α n
        (samplePrefix n ω)}) atTop (𝓝 0) := by
  have : Nonempty E := P.nonempty_of_neZero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_measureReal_deviation_le ha.le h0 h1 hre hf hlocal (1 / √α))
    (fun n => measureReal_nonneg) fun n => measureReal_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq, HarmonicRule.credibleBall, Set.mem_ofPred_eq, ← massVec_eq_integral,
    norm_sub_rev] at hω
  rw [Set.mem_ofPred_eq]
  calc √n * ‖deviation R P n (samplePrefix n ω)‖
      ≤ √n * R.credibleRadius (fun x => EuclideanSpace.single x (1 : ℝ)) α n (samplePrefix n ω) :=
        mul_le_mul_of_nonneg_left hω (Real.sqrt_nonneg _)
    _ ≤ 1 / √α := R.sqrt_mul_credibleRadius_le ha (measurable_of_countable _).stronglyMeasurable
        one_pos (fun x => by simp) hα n _







theorem spectral_threshold_collapse (S : PersistentSmoother E) (ha : 0 < a) (q₀ p : openSimplex E)
    (hcont : ContinuousAt S.kernel p) {lam : ℂ} (hlam : IsTangentEigenvalue (S.kernel p) lam)
    (h0 : lam ≠ 0) (hre : lam.re ≤ 1 / 2) :
    (∀ r : ℝ, Tendsto
      (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
        {ω | √n * ‖(S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - p‖ ≤ r})
      atTop (𝓝 0)) ∧
    ∀ α ∈ Set.Ioo (0 : ℝ) 1, Tendsto
      (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
        {ω | (p : EuclideanSpace ℝ E) ∈ (S.rule ha q₀).credibleBall
          (fun x => EuclideanSpace.single x (1 : ℝ)) α n (samplePrefix n ω)})
      atTop (𝓝 0) := by
  refine ⟨tendsto_measureReal_state_le S ha q₀ p hcont h0 hre hlam, fun α hα => ?_⟩
  have h1 : lam ≠ 1 := by
    rintro rfl
    norm_num at hre
  obtain ⟨f, hf, hKf⟩ := exists_mulVec_eq_smul hlam
  have hmain := tendsto_measureReal_mem_credibleBall (R := S.rule ha q₀)
    (P := vecLaw (p : EuclideanSpace ℝ E)) ha h0
    (norm_le_one_of_mulVec_eq (S.rowStochastic p) hf hKf) hre
    (integral_norm_sub_sq_pos p (ne_const_of_mulVec_eq (S.rowStochastic p) h1 hf hKf))
    (isLocalEigenfunction_rule S ha q₀ p hcont hKf) hα.1
  rwa [massVec_vecLaw fun j => (p.2.1 j).le] at hmain

end CovarianceLoss.SpectralCollapse

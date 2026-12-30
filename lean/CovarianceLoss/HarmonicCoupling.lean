import CovarianceLoss.AffineLaw
import CovarianceLoss.GaussianInterval.HarmonicRule

open MeasureTheory ProbabilityTheory CovarianceLoss.JointPath CovarianceLoss.Dirichlet
open scoped ENNReal

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)

theorem future_invariant (n k : ℕ) :
    (R.future n k ⊗ₖ R.futureSmoothing n k).snd = R.future n k := by
  apply Kernel.ext
  intro z
  rw [Kernel.snd_apply, Kernel.compProd_apply_eq_compProd_sectR]
  exact (Measure.snd_compProd _ _).trans ((R.harmonicSteps n).invariant k z)

theorem future_scaled_update (ha : 0 < a) (n k : ℕ) (z : History (Fin n → E) E k) (x : E) :
    ENNReal.ofReal (a + n + k + 1) • R.future n (k + 1) (append (z, x)) =
      ENNReal.ofReal (a + n + k) • R.future n k z + R.futureSmoothing n k (z, x) := by
  have hs : 0 < a + n + k + 1 := by positivity
  have he : (a + n + k + 1) * (1 - (a + n + k + 1)⁻¹) = a + n + k := by
    rw [mul_sub, mul_one, mul_inv_cancel₀ hs.ne', add_sub_cancel_right]
  rw [(R.harmonicSteps n).update, smul_add, smul_smul, smul_smul,
    ← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_mul hs.le, he,
    mul_inv_cancel₀ hs.ne', ENNReal.ofReal_one, one_smul]

variable [StandardBorelSpace E] [Nonempty E] (ha : 0 < a)

noncomputable def latentKernel (n k : ℕ) :
    Kernel (History (Fin n → E) E k) (ProbabilityMeasure E) :=
  stickKernel (a + n + k) (by positivity) (R.future n k)

instance latentKernel_markov (n k : ℕ) : IsMarkovKernel (R.latentKernel ha n k) := by
  unfold latentKernel
  infer_instance

noncomputable def coupledStep (n k : ℕ) :
    Kernel (History (Fin n → E) E k) (Triple E) :=
  oneStep (R.future n k) (R.futureSmoothing n k) (a + n + k) (by positivity)

instance coupledStep_markov (n k : ℕ) : IsMarkovKernel (R.coupledStep ha n k) := by
  unfold coupledStep
  infer_instance

theorem coupledStep_fst (n k : ℕ) : (R.coupledStep ha n k).fst = R.latentKernel ha n k :=
  oneStep_fst _ _ _ (R.future_invariant n k)

theorem coupledStep_snd (n k : ℕ) :
    (R.coupledStep ha n k).snd =
      R.future n k ⊗ₖ (R.latentKernel ha n (k + 1)).comap append measurable_append := by
  unfold latentKernel
  have h := oneStep_snd_harmonic (by positivity : 0 < a + n + k)
    (R.future n k) (R.futureSmoothing n k) measurable_append (R.future n (k + 1))
    (R.future_scaled_update ha n k)
  simpa only [coupledStep, Nat.cast_succ, ← add_assoc] using h

theorem coupledStep_mean (n k : ℕ) : OneStepMean (R.coupledStep ha n k) := oneStep_mean _ _ _

noncomputable def jointLaw (n : ℕ) :
    Kernel (Fin n → E) (CoupledPath (Fin n → E) E) :=
  coupling (R.coupledStep ha n) (R.latentKernel ha n 0)

instance jointLaw_markov (n : ℕ) : IsMarkovKernel (R.jointLaw ha n) := by
  unfold jointLaw
  infer_instance

theorem jointLaw_initial_beta (n : ℕ) (x : Fin n → E) :
    HilbertCoupling.BetaMarginals (R.jointLaw ha n x) (initialMeasure (Fin n → E) E)
      (R.opinion n x) (a + n) := by
  have h := initialMeasure_beta (R.coupledStep ha n) (by positivity : 0 < a + n + (0 : ℕ))
    (R.future n 0) x
  rw [R.future_zero] at h
  simpa only [jointLaw, latentKernel, Nat.cast_zero, add_zero] using h

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

theorem jointLaw_latent (n : ℕ) (x : Fin n → E) (k : ℕ) :
    let P := R.jointLaw ha n x
    let ℱ := observed (Fin n → E) E (ProbabilityMeasure E)
    let X := fun ω : CoupledPath (Fin n → E) E ↦ (history k ω, latent k ω)
    (∀ᵐ ω ∂P, @condDistrib _ _ _ _ _ _ _ (ℱ k) (latent k) id P _ ω =
      R.latentKernel ha n k (history k ω)) ∧
    ∀ A, MeasurableSet A →
      (fun ω ↦ (ProbabilityMeasure.toMeasure (latent k ω) A).toReal) =ᵐ[P]
        P[fun ω ↦ (ProbabilityMeasure.toMeasure (latent 0 ω) A).toReal |
          MeasurableSpace.comap X inferInstance] :=
  latent_coupling (ρ := R.coupledStep ha n) (R.coupledStep_fst ha n) (R.coupledStep_snd ha n)
    (R.coupledStep_mean ha n) x k

noncomputable def pathSmoothing (n j : ℕ) (ω : CoupledPath (Fin n → E) E) : Kernel E E :=
  (R.futureSmoothing n (j - n)).sectR (history (j - n) ω)

instance pathSmoothing_markov (n j : ℕ) (ω : CoupledPath (Fin n → E) E) :
    IsMarkovKernel (R.pathSmoothing n j ω) := by
  unfold pathSmoothing
  infer_instance

omit [StandardBorelSpace E] [Nonempty E] in
theorem pathSmoothing_apply (n k : ℕ) (ω : CoupledPath (Fin n → E) E) :
    R.pathSmoothing n (n + k) ω = (R.futureSmoothing n k).sectR (history k ω) := by
  rw [pathSmoothing, Nat.add_sub_cancel_left]

omit [StandardBorelSpace E] [Nonempty E] in
theorem measurable_pathSmoothing (n k : ℕ) :
    let ℱ := observed (Fin n → E) E (ProbabilityMeasure E)
    Measurable[(ℱ k).prod inferInstance]
      (fun z : CoupledPath (Fin n → E) E × E ↦ R.pathSmoothing n (n + k) z.1 z.2) := by
  intro ℱ
  have hm : Measurable[ℱ k] (history (H := Fin n → E) (E := E) (S := ProbabilityMeasure E) k) :=
    Measurable.of_comap_le le_rfl
  simp only [pathSmoothing_apply, Kernel.sectR_apply]
  exact (R.futureSmoothing n k).measurable.comp ((hm.comp measurable_fst).prodMk measurable_snd)

omit [StandardBorelSpace E] [Nonempty E] in
theorem pathSmoothing_invariant (n k : ℕ) (ω : CoupledPath (Fin n → E) E) :
    R.pathSmoothing n (n + k) ω ∘ₘ forecasts n (R.future n) (n + k) ω =
      forecasts n (R.future n) (n + k) ω := by
  rw [R.pathSmoothing_apply, forecasts_apply]
  exact (R.harmonicSteps n).invariant k (history k ω)

omit [StandardBorelSpace E] [Nonempty E] in
theorem pathSmoothing_update (n k : ℕ) (ω : CoupledPath (Fin n → E) E) :
    let g := (a + (n + k : ℕ) + 1)⁻¹
    forecasts n (R.future n) (n + k + 1) ω =
      ENNReal.ofReal (1 - g) • forecasts n (R.future n) (n + k) ω +
        ENNReal.ofReal g • R.pathSmoothing n (n + k) ω (sample n (n + k + 1) ω) := by
  intro g
  rw [R.pathSmoothing_apply, forecasts_apply n _ k, sample_apply n k,
    Nat.add_assoc n k 1, forecasts_apply, history_succ, (R.harmonicSteps n).update]
  simp only [g, Nat.cast_add, add_assoc, Kernel.sectR_apply]

theorem latentKernel_mean (n k : ℕ) (z : History (Fin n → E) E k)
    (A : Set E) (hA : MeasurableSet A) :
    (∫ p, ((p : Measure E) A).toReal ∂R.latentKernel ha n k z) = (R.future n k z A).toReal :=
  cell_mean (by positivity : 0 < a + n + k) (R.future n k z) hA

theorem jointLaw_observations (n : ℕ) (x : Fin n → E) :
    (R.jointLaw ha n x).map observations = continuation (R.future n) x :=
  (path_coupling (R.coupledStep_fst ha n) (R.coupledStep_snd ha n)
    (R.coupledStep_mean ha n) n x (R.latentKernel_mean ha n)).1

end CovarianceLoss.GaussianInterval.HarmonicRule

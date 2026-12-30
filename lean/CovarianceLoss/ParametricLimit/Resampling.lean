import CovarianceLoss.GaussianInterval.HarmonicRule
















namespace CovarianceLoss.ParametricLimit

open MeasureTheory ProbabilityTheory
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval
open scoped ENNReal

universe u




structure GradientModel (F E : Type*) [MeasurableSpace F] [MeasurableSpace E] where
   
  law : Kernel F E
  isMarkovKernel_law : IsMarkovKernel law
   
  gradient : F × E → F
  measurable_gradient : Measurable gradient

namespace GradientModel

attribute [instance] isMarkovKernel_law

variable {F E : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [SecondCountableTopology F] [MeasurableSpace E] (M : GradientModel F E) (a : ℕ → ℝ)



def state : ∀ k, History F E k → F
  | 0, h => h.1
  | k + 1, h => state k (h.1, fun i => h.2 i.castSucc) +
      a k • M.gradient (state k (h.1, fun i => h.2 i.castSucc), h.2 (Fin.last k))

@[fun_prop]
theorem measurable_state (k : ℕ) : Measurable (M.state a k) := by
  induction k with
  | zero => exact measurable_fst
  | succ k ih =>
    have h1 : Measurable fun h : History F E (k + 1) =>
        M.state a k (h.1, fun i => h.2 i.castSucc) :=
      ih.comp (measurable_fst.prodMk (Measurable.of_eval fun i =>
        (measurable_pi_apply i.castSucc).comp measurable_snd))
    exact h1.add ((M.measurable_gradient.comp (h1.prodMk
      ((measurable_pi_apply (Fin.last k)).comp measurable_snd))).const_smul (a k))

 
noncomputable def rule (k : ℕ) : Kernel (History F E k) E :=
  M.law.comap (M.state a k) (M.measurable_state a k)

instance (k : ℕ) : IsMarkovKernel (M.rule a k) := by
  unfold rule
  infer_instance

 
def path (θ : F) (k : ℕ) (y : ℕ → E) : F := M.state a k (withStart θ k y)

omit [BorelSpace F] [SecondCountableTopology F] in
theorem path_zero (θ : F) (y : ℕ → E) : M.path a θ 0 y = θ := rfl

omit [BorelSpace F] [SecondCountableTopology F] in
 
theorem path_succ (θ : F) (k : ℕ) (y : ℕ → E) :
    M.path a θ (k + 1) y = M.path a θ k y + a k • M.gradient (M.path a θ k y, y k) := rfl

@[fun_prop]
theorem measurable_path (θ : F) (k : ℕ) : Measurable (M.path a θ k) :=
  (M.measurable_state a k).comp (measurable_withStart θ k)

theorem stronglyMeasurable_path (θ : F) (k : ℕ) :
    StronglyMeasurable[futureFiltration E θ k] (M.path a θ k) :=
  ((M.measurable_state a k).stronglyMeasurable).comp_measurable
    (show Measurable[futureFiltration E θ k] (withStart θ k : (ℕ → E) → _) from
      Measurable.of_comap_le le_rfl)

 
theorem measurable_path_next (θ : F) (k : ℕ) :
    Measurable fun y : ℕ → E => (M.path a θ k y, y k) :=
  (M.measurable_path a θ k).prodMk (measurable_pi_apply k)

 
theorem measurable_path_uncurry (k : ℕ) : Measurable fun q : F × (ℕ → E) => M.path a q.1 k q.2 :=
  (M.measurable_state a k).comp (measurable_fst.prodMk (Measurable.of_eval fun i =>
    (measurable_pi_apply i.val).comp measurable_snd))

variable [StandardBorelSpace E] [Nonempty E]



noncomputable def resampling : Kernel F (ℕ → E) := continuationKernel (M.rule a)

instance : IsMarkovKernel (M.resampling a) := by
  unfold resampling
  infer_instance

 
theorem resampling_draw (θ : F) (k : ℕ) :
    HasCondDistrib (fun y => y k) (withStart θ k) (M.rule a k) (M.resampling a θ) := by
  rw [resampling, continuationKernel_apply]
  exact continuation_draw (M.rule a) θ k

 
theorem lintegral_step (θ : F) (k : ℕ) {g : F × E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g (M.path a θ k y, y k) ∂(M.resampling a θ) =
      ∫⁻ y, ∫⁻ z, g (M.path a θ k y, z) ∂(M.law (M.path a θ k y)) ∂(M.resampling a θ) := by
  have h1 := congrArg (fun m : Measure (History F E k × E) =>
    ∫⁻ q, g (M.state a k q.1, q.2) ∂m) (M.resampling_draw a θ k).map_eq
  have hg' : Measurable fun q : History F E k × E => g (M.state a k q.1, q.2) :=
    hg.comp (((M.measurable_state a k).comp measurable_fst).prodMk measurable_snd)
  simp only at h1
  rw [lintegral_map hg' ((measurable_withStart θ k).prodMk (measurable_pi_apply k)),
    Measure.lintegral_compProd hg', lintegral_map _ (measurable_withStart θ k)] at h1
  · exact h1
  · exact hg'.lintegral_kernel_prod_right'

 
theorem ae_step (θ : F) (k : ℕ) {A : Set (F × E)} (hA : MeasurableSet A)
    (h : ∀ᵐ y ∂(M.resampling a θ), ∀ᵐ z ∂(M.law (M.path a θ k y)), (M.path a θ k y, z) ∈ A) :
    ∀ᵐ y ∂(M.resampling a θ), (M.path a θ k y, y k) ∈ A := by
  have h1 := M.lintegral_step a θ k (g := Aᶜ.indicator 1) (measurable_one.indicator hA.compl)
  have h2 : ∫⁻ y, ∫⁻ z, Aᶜ.indicator 1 (M.path a θ k y, z) ∂(M.law (M.path a θ k y))
      ∂(M.resampling a θ) = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero (h.mono fun y hy => ?_)
    exact lintegral_eq_zero_of_ae_eq_zero (hy.mono fun z hz => by simp [hz])
  have hm : Measurable fun y : ℕ → E => Aᶜ.indicator (1 : F × E → ℝ≥0∞) (M.path a θ k y, y k) :=
    (measurable_one.indicator hA.compl).comp (M.measurable_path_next a θ k)
  rw [h2, lintegral_eq_zero_iff hm] at h1
  filter_upwards [h1] with y hy
  by_contra hn
  simp [hn] at hy

 
theorem condExp_step (θ : F) (k : ℕ) {g : F × E → ℝ} (hg : StronglyMeasurable g)
    (hi : Integrable (fun y => g (M.path a θ k y, y k)) (M.resampling a θ)) :
    (M.resampling a θ)[fun y => g (M.path a θ k y, y k) | futureFiltration E θ k]
      =ᵐ[M.resampling a θ] fun y => ∫ z, g (M.path a θ k y, z) ∂(M.law (M.path a θ k y)) :=
  condExp_of_hasCondDistrib (measurable_withStart θ k) (measurable_pi_apply k)
    (M.resampling_draw a θ k) (g := fun q => g (M.state a k q.1, q.2))
    (hg.comp_measurable (((M.measurable_state a k).comp measurable_fst).prodMk measurable_snd)) hi

end GradientModel

end CovarianceLoss.ParametricLimit

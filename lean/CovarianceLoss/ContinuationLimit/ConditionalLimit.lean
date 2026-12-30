import CovarianceLoss.ContinuationLimit.StartPath
import CovarianceLoss.TransportWeak



















namespace CovarianceLoss.ContinuationLimit

open MeasureTheory ProbabilityTheory Filter Matrix
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.CovarianceOrder
open CovarianceLoss.SpectralCollapse
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u

variable {E : Type u} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {a b : ℝ} {ι : Type*} [Fintype ι]

section Law



noncomputable def terminalVec (R : HarmonicRule E a) (n : ℕ) (x : Fin n → E) (y : ℕ → E) :
    EuclideanSpace ℝ E :=
  R.terminalFeature (fun z => EuclideanSpace.single z (1 : ℝ)) n x y

theorem integral_coordFeature (W : Matrix E ι ℝ) (P : Measure E) [IsProbabilityMeasure P] :
    ∫ y, coordFeature W y ∂P = tangentCoord W (massVec P) := by
  unfold coordFeature
  rw [(tangentCoord W).integral_comp_comm Integrable.of_finite, massVec_eq_integral]

 
theorem errorLaw_coordFeature [Nonempty E] (R : HarmonicRule E a) (ha : 0 < a) (W : Matrix E ι ℝ)
    (l n : ℕ) (x : Fin n → E) :
    errorLaw R (coordFeature W) l n x = (continuation (R.future n) x).map fun y =>
      √l • tangentCoord W (terminalVec R n x y - R.stateVec n x) := by
  refine Measure.map_congr ?_
  filter_upwards [R.tendsto_terminalFeature ha n x
    (Φ := fun z => EuclideanSpace.single z (1 : ℝ)) StronglyMeasurable.of_discrete
    Integrable.of_finite] with y hy
  have h1 : R.terminalFeature (coordFeature W) n x y = tangentCoord W (terminalVec R n x y) := by
    refine Tendsto.limUnder_eq ?_
    refine (((tangentCoord W).continuous.tendsto _).comp hy).congr fun k => ?_
    rw [Function.comp_apply, ← massVec_eq_integral, integral_coordFeature]
  rw [h1, integral_coordFeature, ← map_sub]
  rfl

end Law

section Start

variable (S : PersistentSmoother E)

 
theorem errorLaw_start (hb : 0 < b) (u : openSimplex E) (W : Matrix E ι ℝ) (l : ℕ) :
    errorLaw (S.rule hb u) (coordFeature W) l 0 Fin.elim0 =
      (startLaw S hb u).map fun y => √l • tangentCoord W (startLimit S hb u y - u) := by
  have : Nonempty E := nonempty_of_openSimplex u
  rw [errorLaw_coordFeature _ hb]
  have h1 : (S.rule hb u).stateVec 0 Fin.elim0 = u := S.stateVec_rule hb u 0 Fin.elim0
  simp only [terminalVec, terminalFeature_start, h1]
  rfl

variable {U : Matrix E ι ℝ} [DecidableEq ι] {p : openSimplex E}




theorem tendsto_wassersteinTwo_startLimit (ha : 0 < a) (hcont : ContinuousAt S.kernel p)
    (hP : U * Uᵀ = simplexProjector E) {u : ℕ → openSimplex E}
    (hu : Tendsto (fun n => (u n : EuclideanSpace ℝ E)) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ => wassersteinTwo
      ((startLaw S (b := a + n) (by positivity) (u n)).map fun y =>
        √n • tangentCoord U (startLimit S (b := a + n) (by positivity) (u n) y - u n))
      (multivariateGaussian 0
        (tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U)))
      atTop (𝓝 0) := by
  have h1 := tendsto_wassersteinTwo_start S ha hcont U hu
  rw [continuationCov_eq_tangent (S.kernel p) p.2.2 hP] at h1
  exact h1.congr fun n => by rw [errorLaw_start]

theorem measurable_startLimit (hb : 0 < b) (u : openSimplex E) :
    Measurable (startLimit S hb u) := by
  have h1 := (S.rule hb u).stronglyMeasurable_terminalFeature
    (Φ := fun z => EuclideanSpace.single z (1 : ℝ)) StronglyMeasurable.of_discrete 0 Fin.elim0
  have h2 := funext (terminalFeature_start S hb u)
  rw [h2] at h1
  exact h1.measurable



theorem tendstoInDistribution_startLimit (ha : 0 < a) (hcont : ContinuousAt S.kernel p)
    (hP : U * Uᵀ = simplexProjector E) {u : ℕ → openSimplex E}
    (hu : Tendsto (fun n => (u n : EuclideanSpace ℝ E)) atTop (𝓝 p)) {Ω : Type*}
    [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {Z : Ω → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (multivariateGaussian 0
      (tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U)) ν) :
    TendstoInDistribution (fun (n : ℕ) y =>
        √n • tangentCoord U (startLimit S (b := a + n) (by positivity) (u n) y - u n))
      atTop Z (fun n : ℕ => startLaw S (b := a + n) (by positivity) (u n)) ν := by
  have hm (n : ℕ) : Measurable fun y =>
      √n • tangentCoord U (startLimit S (b := a + n) (by positivity) (u n) y - u n) := by
    have h1 := (measurable_startLimit S (b := a + n) (by positivity) (u n)).sub_const
      (u n : EuclideanSpace ℝ E)
    exact ((tangentCoord U).continuous.measurable.comp h1).const_smul (√(n : ℝ))
  refine ⟨fun n => (hm n).aemeasurable, hZ.aemeasurable, ?_⟩
  refine tendsto_weak_of_wassersteinTwo ?_
  simp only [hZ.map_eq]
  exact tendsto_wassersteinTwo_startLimit S ha hcont hP hu

end Start

section Observed

variable (S : PersistentSmoother E) {U : Matrix E ι ℝ} {p : openSimplex E}



theorem scaledFeatureLaw_coordFeature (ha : 0 < a) (q₀ : openSimplex E) (W : Matrix E ι ℝ) (n : ℕ)
    (x : Fin n → E) :
    ((S.rule ha q₀).scaledFeatureLaw (coordFeature W) n x : Measure (EuclideanSpace ℝ ι)) =
      (continuation ((S.rule ha q₀).future n) x).map fun y =>
        √n • tangentCoord W (terminalVec (S.rule ha q₀) n x y - S.state ha q₀ n x) := by
  have : Nonempty E := nonempty_of_openSimplex q₀
  rw [errorLaw_self _ (stronglyMeasurable_coordFeature W), errorLaw_coordFeature _ ha,
    S.stateVec_rule]

variable [DecidableEq ι]




theorem tendsto_wassersteinTwo_terminalVec (ha : 0 < a) (q₀ : openSimplex E)
    (hcont : ContinuousAt S.kernel p) (hP : U * Uᵀ = simplexProjector E) {ω : ℕ → E}
    (hω : Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop
      (𝓝 p)) :
    Tendsto (fun n : ℕ => wassersteinTwo
      ((continuation ((S.rule ha q₀).future n) (samplePrefix n ω)).map fun y =>
        √n • tangentCoord U (terminalVec (S.rule ha q₀) n (samplePrefix n ω) y -
          S.state ha q₀ n (samplePrefix n ω)))
      (multivariateGaussian 0
        (tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U)))
      atTop (𝓝 0) := by
  have h1 := tendsto_wassersteinTwo_history S ha q₀ hcont U (x := fun n => samplePrefix n ω) hω
  rw [continuationCov_eq_tangent (S.kernel p) p.2.2 hP] at h1
  exact h1.congr fun n => by rw [scaledFeatureLaw_coordFeature]








theorem conditional_continuation_limit (ha : 0 < a) (q₀ : openSimplex E)
    (hcont : ContinuousAt S.kernel p) (hP : U * Uᵀ = simplexProjector E)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n : ℕ => wassersteinTwo
        ((continuation ((S.rule ha q₀).future n) (samplePrefix n ω)).map fun y =>
          √n • tangentCoord U (terminalVec (S.rule ha q₀) n (samplePrefix n ω) y -
            S.state ha q₀ n (samplePrefix n ω)))
        (multivariateGaussian 0
          (tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U)))
        atTop (𝓝 0) :=
  hq.mono fun _ hω => tendsto_wassersteinTwo_terminalVec S ha q₀ hcont hP hω

end Observed

end CovarianceLoss.ContinuationLimit

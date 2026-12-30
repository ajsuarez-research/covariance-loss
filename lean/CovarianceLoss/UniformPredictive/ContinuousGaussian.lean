import BrownianMotion.Gaussian.BrownianMotion
import CovarianceLoss.Intervention.BridgeIntegral
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Probability.Distributions.Gaussian.Multivariate















namespace CovarianceLoss.UniformPredictive

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.Intervention
open scoped ENNReal NNReal Topology unitInterval RealInnerProductSpace Matrix

section Definition

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {V : I → I → ℝ} {Y : I → Ω → ℝ}

 
structure IsContinuousGaussian (V : I → I → ℝ) (Y : I → Ω → ℝ) (P : Measure Ω) : Prop where
  isGaussianProcess : IsGaussianProcess Y P
  measurable : ∀ u, Measurable (Y u)
  continuous : ∀ ω, Continuous fun u => Y u ω
  integral_eq_zero : ∀ u, ∫ ω, Y u ω ∂P = 0
  covariance_eq : ∀ u v, cov[Y u, Y v; P] = V u v

 
theorem isContinuousGaussian_iff_isBridge :
    IsContinuousGaussian (fun u v => min (u : ℝ) v - u * v) Y P ↔ IsBridge Y P :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

namespace IsContinuousGaussian

theorem isProbabilityMeasure (h : IsContinuousGaussian V Y P) : IsProbabilityMeasure P :=
  h.isGaussianProcess.isProbabilityMeasure

theorem memLp_two (h : IsContinuousGaussian V Y P) (u : I) : MemLp (Y u) 2 P :=
  (h.isGaussianProcess.hasGaussianLaw_eval u).memLp_two

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_vector (h : IsContinuousGaussian V Y P) (τ : ι → I) :
    Measurable fun ω => WithLp.toLp 2 fun i => Y (τ i) ω :=
  (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun _ => h.measurable _)

 
theorem map_vector (h : IsContinuousGaussian V Y P) (τ : ι → I) :
    P.map (fun ω => WithLp.toLp 2 fun i => Y (τ i) ω) =
      multivariateGaussian 0 (Matrix.of fun i j => V (τ i) (τ j)) := by
  have := h.isProbabilityMeasure
  obtain ⟨S, hSdef⟩ : ∃ S : Matrix ι ι ℝ, S = Matrix.of fun i j => V (τ i) (τ j) := ⟨_, rfl⟩
  have hm := h.measurable_vector τ
  have h1 (u : ι → ℝ) : HasGaussianLaw (fun ω => ∑ j, u j * Y (τ j) ω) P :=
    ((h.isGaussianProcess.comp_right τ).smul fun j => u j).hasGaussianLaw_fun_sum
  have h2 (u : ι → ℝ) : ∫ ω, ∑ j, u j * Y (τ j) ω ∂P = 0 := by
    rw [integral_finsetSum _ fun j _ => ((h.memLp_two _).integrable one_le_two).const_mul _]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, h.integral_eq_zero, mul_zero]
  have h3 (u : ι → ℝ) : Var[fun ω => ∑ j, u j * Y (τ j) ω; P] = u ⬝ᵥ S *ᵥ u := by
    rw [variance_fun_sum' fun j _ => (h.memLp_two (τ j)).const_mul (u j)]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, hSdef, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]
    rw [h.covariance_eq]
    ring
  have hS : S.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun i j => ?_)
      fun u => ?_
    · rw [star_trivial, hSdef, Matrix.of_apply, Matrix.of_apply, ← h.covariance_eq,
        ← h.covariance_eq, covariance_comm]
    · rw [star_trivial, ← h3]
      exact variance_nonneg _ _
  rw [← hSdef]
  have : IsProbabilityMeasure (P.map fun ω => WithLp.toLp 2 fun i => Y (τ i) ω) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun u => ?_)
  have h4 := charFun_gaussianReal (μ := 0) (v := (u ⬝ᵥ S *ᵥ u).toNNReal) 1
  have h5 := (h1 u).map_eq_gaussianReal
  rw [h2, h3] at h5
  rw [← h5, charFun_apply_real, integral_map (h1 u).aemeasurable (by fun_prop)] at h4
  have h6 : 0 ≤ u ⬝ᵥ S *ᵥ u := by
    rw [← h3]
    exact variance_nonneg _ _
  rw [charFun_multivariateGaussian hS, charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  have h7 (ω : Ω) : (⟪(WithLp.toLp 2 fun i => Y (τ i) ω : EuclideanSpace ℝ ι), u⟫ : ℝ) =
      ∑ j, u j * Y (τ j) ω := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ => by simp only [RCLike.inner_apply, conj_trivial]
  simp only [h7]
  simp only [Complex.ofReal_one, one_mul] at h4
  rw [h4, Real.coe_toNNReal _ h6, inner_zero_right]
  congr 1
  push_cast
  ring

end IsContinuousGaussian

end Definition

section Existence

variable {T H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

 
noncomputable def gramFamily [DecidableEq T] (φ : T → H) (J : Finset T) : Measure (J → ℝ) :=
  (multivariateGaussian 0 (Matrix.gram ℝ fun i : J => φ i)).map
    (MeasurableEquiv.toLp 2 (J → ℝ)).symm

instance [DecidableEq T] (φ : T → H) (J : Finset T) : IsGaussian (gramFamily φ J) := by
  unfold gramFamily
  rw [MeasurableEquiv.coe_toLp_symm_eq]
  infer_instance

theorem isProjectiveMeasureFamily_gramFamily [DecidableEq T] (φ : T → H) :
    IsProjectiveMeasureFamily (α := fun _ : T => ℝ) (gramFamily φ) := by
  intro J L hLJ
  have h1 : Finset.restrict₂ (π := fun _ => ℝ) hLJ ∘ (MeasurableEquiv.toLp 2 (J → ℝ)).symm =
      (MeasurableEquiv.toLp 2 (L → ℝ)).symm ∘ EuclideanSpace.restrict₂ hLJ := by
    ext
    simp
  have h2 := (measurePreserving_restrict₂_multivariateGaussian (μ := 0)
    (Matrix.posSemidef_gram ℝ fun i : J => φ i) hLJ).map_eq
  rw [map_zero] at h2
  nth_rw 2 [gramFamily]
  rw [Measure.map_map, h1, ← Measure.map_map, h2]
  · rfl
  · fun_prop
  · fun_prop
  · exact Finset.measurable_restrict₂ _
  · fun_prop



theorem exists_gaussianProcess (φ : T → H) : ∃ P : Measure (T → ℝ),
    IsGaussianProcess (fun (t : T) (ω : T → ℝ) => ω t) P ∧ (∀ t, ∫ ω, ω t ∂P = 0) ∧
      ∀ s t, cov[fun ω => ω s, fun ω => ω t; P] = ⟪φ s, φ t⟫ := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Measure (T → ℝ),
      P = projectiveLimit (gramFamily φ) (isProjectiveMeasureFamily_gramFamily φ) := ⟨_, rfl⟩
  have h1 : IsProjectiveLimit P (gramFamily φ) :=
    hP ▸ isProjectiveLimit_projectiveLimit (isProjectiveMeasureFamily_gramFamily φ)
  have hr (J : Finset T) : Measurable (J.restrict : (T → ℝ) → J → ℝ) := Finset.measurable_restrict J
  have he (J : Finset T) (i : J) : AEStronglyMeasurable (fun x : J → ℝ => x i) (P.map J.restrict) :=
    (measurable_pi_apply i).aestronglyMeasurable
  refine ⟨P, ⟨fun J => ⟨(hr J).aemeasurable, ?_⟩⟩, fun t => ?_, fun s t => ?_⟩
  · have h2 : IsGaussian (P.map J.restrict) := by
      rw [h1 J]
      infer_instance
    exact h2
  · have h2 := integral_map (μ := P) (hr {t}).aemeasurable (he {t} ⟨t, by simp⟩)
    rw [h1 {t}, gramFamily, integral_map_equiv] at h2
    refine h2.symm.trans ?_
    have h3 := ContinuousLinearMap.integral_comp_id_comm (μ := multivariateGaussian 0
      (Matrix.gram ℝ fun i : ({t} : Finset T) => φ i)) IsGaussian.integrable_id
        (EuclideanSpace.proj (𝕜 := ℝ) (⟨t, by simp⟩ : ({t} : Finset T)))
    rw [integral_id_multivariateGaussian, map_zero] at h3
    exact h3
  · have h2 := covariance_map_fun (μ := P) (he {s, t} ⟨s, by simp⟩) (he {s, t} ⟨t, by simp⟩)
      (hr _).aemeasurable
    rw [h1 {s, t}, gramFamily, covariance_map_equiv] at h2
    refine h2.symm.trans ?_
    exact (covariance_eval_multivariateGaussian (Matrix.posSemidef_gram ℝ fun i :
      ({s, t} : Finset T) => φ i) ⟨s, by simp⟩ ⟨t, by simp⟩).trans (Matrix.gram_apply _ _ _)

 
theorem lintegral_enorm_pow_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : HasGaussianLaw Z P) (h0 : ∫ ω, Z ω ∂P = 0) : ∫⁻ ω, ‖Z ω‖ₑ ^ (4 : ℝ) ∂P =
      ENNReal.ofReal (Var[Z; P] ^ 2) * ∫⁻ z, ‖z‖ₑ ^ (4 : ℝ) ∂gaussianReal 0 1 := by
  obtain ⟨v, hv⟩ : ∃ v, v = Var[Z; P] := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := hv ▸ variance_nonneg _ _
  have hF : Measurable fun z : ℝ => ‖z‖ₑ ^ (4 : ℝ) := by fun_prop
  have h1 : P.map Z = (gaussianReal 0 1).map (√v * ·) := by
    rw [hZ.map_eq_gaussianReal, h0, gaussianReal_map_const_mul, mul_zero, mul_one, ← hv]
    congr 1
    exact NNReal.eq (by rw [Real.coe_toNNReal _ hv0, NNReal.coe_mk, Real.sq_sqrt hv0])
  have h2 : ‖√v‖ₑ ^ (4 : ℝ) = ENNReal.ofReal (v ^ 2) := by
    rw [Real.eNorm_of_nonneg (Real.sqrt_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num),
      show (4 : ℝ) = ((2 * 2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_mul, Real.sq_sqrt hv0]
  rw [← lintegral_map' hF.aemeasurable hZ.aemeasurable, h1, lintegral_map hF (by fun_prop), ← hv,
    ← h2, ← lintegral_const_mul _ hF]
  refine lintegral_congr fun z => ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← eNorm_mul]



theorem exists_isContinuousGaussian {φ : I → H} {C : ℝ}
    (hφ : ∀ u v, ‖φ u - φ v‖ ^ 2 ≤ C * |(u : ℝ) - v|) :
    ∃ (P : Measure (I → ℝ)) (Y : I → (I → ℝ) → ℝ),
      IsContinuousGaussian (fun u v => ⟪φ u, φ v⟫) Y P := by
  obtain ⟨P, hG, h0, hcov⟩ := exists_gaussianProcess φ
  have := hG.isProbabilityMeasure
  have hC : 0 ≤ C := by
    have h1 := (sq_nonneg _).trans (hφ 0 1)
    simpa using h1
  let p : ℝ≥0 → I := fun t => Set.projIcc (0 : ℝ) 1 zero_le_one t
  have hp (u : I) : p (unitInterval.toNNReal u) = u := Set.projIcc_val _ _
  have hpd (s t : ℝ≥0) : |(p s : ℝ) - p t| ≤ dist s t := by
    have h1 := (LipschitzWith.projIcc (zero_le_one' ℝ)).dist_le_mul (s : ℝ) t
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq] at h1
    exact h1
  have hL (u : I) : MemLp (fun ω : I → ℝ => ω u) 2 P := (hG.hasGaussianLaw_eval u).memLp_two
  have hvar (u v : I) : Var[fun ω => ω u - ω v; P] = ‖φ u - φ v‖ ^ 2 := by
    rw [variance_fun_sub (hL u) (hL v), ← covariance_self (hL u).aemeasurable,
      ← covariance_self (hL v).aemeasurable, hcov, hcov, hcov, norm_sub_sq_real,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  obtain ⟨m, hm⟩ : ∃ m : ℝ≥0, (m : ℝ≥0∞) = ∫⁻ z, ‖z‖ₑ ^ (4 : ℝ) ∂gaussianReal 0 1 := by
    refine ⟨_, ENNReal.coe_toNNReal ?_⟩
    have h1 := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (p := 4) (by norm_num) (by norm_num)
      (IsGaussian.memLp_id (gaussianReal 0 1) 4 (by norm_num)).eLpNorm_lt_top
    simpa using h1.ne
  have hK : IsKolmogorovProcess (fun (t : ℝ≥0) (ω : I → ℝ) => ω (p t)) P 4 2
      (C.toNNReal ^ 2 * m) := by
    refine .mk_of_secondCountableTopology (fun t => measurable_pi_apply _) (fun s t => ?_)
      (by norm_num) (by norm_num)
    have h1 : ∫ ω, (ω (p s) - ω (p t)) ∂P = 0 := by
      rw [integral_sub ((hL _).integrable one_le_two) ((hL _).integrable one_le_two), h0, h0,
        sub_zero]
    have h2 : ∫⁻ ω, edist (ω (p s)) (ω (p t)) ^ (4 : ℝ) ∂P =
        ENNReal.ofReal (Var[fun ω => ω (p s) - ω (p t); P] ^ 2) * m := by
      rw [hm, ← lintegral_enorm_pow_four hG.hasGaussianLaw_fun_sub h1]
      simp only [eDist_eq_eNorm_sub]
    have h3 : ‖φ (p s) - φ (p t)‖ ^ 2 ≤ C * dist s t :=
      (hφ _ _).trans (mul_le_mul_of_nonneg_left (hpd s t) hC)
    have h4 : ENNReal.ofReal ((‖φ (p s) - φ (p t)‖ ^ 2) ^ 2) ≤
        (C.toNNReal : ℝ≥0∞) ^ 2 * edist s t ^ (2 : ℝ) := by
      refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (sq_nonneg _) h3 2)).trans (le_of_eq ?_)
      rw [mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hC,
        ENNReal.ofReal_pow dist_nonneg, ← edist_dist, ENNReal.rpow_two]
      rfl
    rw [h2, hvar]
    calc ENNReal.ofReal ((‖φ (p s) - φ (p t)‖ ^ 2) ^ 2) * m ≤
          (C.toNNReal : ℝ≥0∞) ^ 2 * edist s t ^ (2 : ℝ) * m := by gcongr
      _ = _ := by
          push_cast
          ring
  obtain ⟨Y, hY, hYX, hYc⟩ := exists_modification_holder'
    isCoverWithBoundedCoveringNumber_Ico_nnreal hK.IsAEKolmogorovProcess (fun n => by finiteness)
    zero_lt_one (by norm_num)
  have hc (ω : I → ℝ) : Continuous fun t => Y t ω := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    obtain ⟨U, hU, h1⟩ := hYc ω t
    obtain ⟨D, hD⟩ := h1 (1 / 8) (by positivity) (by norm_num)
    exact (hD.continuousOn (by positivity)).continuousAt hU
  have hae (u : I) : Y (unitInterval.toNNReal u) =ᵐ[P] fun ω => ω u :=
    (hYX _).trans (ae_of_all _ fun ω => congrArg ω (hp u))
  refine ⟨P, fun u => Y (unitInterval.toNNReal u), hG.congr fun u => (hae u).symm, fun u => hY _,
    fun ω => (hc ω).comp unitInterval.toNNReal_continuous,
    fun u => (integral_congr_ae (hae u)).trans (h0 u), fun u v => Eq.trans ?_ (hcov u v)⟩
  rw [covariance, covariance, integral_congr_ae (hae u), integral_congr_ae (hae v)]
  refine integral_congr_ae ?_
  filter_upwards [hae u, hae v] with ω h1 h2
  rw [h1, h2]

end Existence

end CovarianceLoss.UniformPredictive

import CovarianceLoss.DesignScore.Model


















namespace CovarianceLoss.DesignScore

open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open CovarianceLoss.HilbertCoupling CovarianceLoss.JointPath
open Agreement.Probability (samplePrefix prefixFiltration measurable_samplePrefix)
open scoped ENNReal RealInnerProductSpace Ring Topology

universe u

section Matrices

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

 
noncomputable def outer (z : H) : H →L[ℝ] H := rankOne ℝ z z

theorem inner_outer (u v z : H) : ⟪u, outer z v⟫ = ⟪u, z⟫ * ⟪v, z⟫ := by
  change ⟪u, ⟪z, v⟫ • z⟫ = _
  rw [real_inner_smul_right, real_inner_comm, mul_comm]

theorem inner_sub_apply (S T : H →L[ℝ] H) (u v : H) :
    ⟪u, (S - T) v⟫ = ⟪u, S v⟫ - ⟪u, T v⟫ := by
  rw [← inner_sub_right]
  rfl

theorem norm_outer (z : H) : ‖outer z‖ = ‖z‖ ^ 2 := by
  rw [outer, norm_rankOne, sq]

theorem continuous_outer : Continuous (outer : H → H →L[ℝ] H) := continuous_rankOne_self

 
theorem norm_le_of_inner_le {V W : H →L[ℝ] H} (hV : V.IsPositive)
    (h : ∀ u, ⟪u, V u⟫ ≤ ⟪u, W u⟫) : ‖V‖ ≤ ‖W‖ := by
  have hb (u : H) : ⟪u, V u⟫ ≤ ‖W‖ * ‖u‖ ^ 2 :=
    ((h u).trans (real_inner_le_norm _ _)).trans (by
      nlinarith [W.le_opNorm u, norm_nonneg u])
  refine V.opNorm_le_bound (norm_nonneg _) fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  obtain ⟨y, hy⟩ : ∃ y, y = V x := ⟨_, rfl⟩
  rw [← hy]
  have h1 := hV.inner_nonneg_right ((‖y‖ / ‖x‖) • x - y)
  have h2 : ⟪(‖y‖ / ‖x‖) • x - y, V ((‖y‖ / ‖x‖) • x - y)⟫ =
      (‖y‖ / ‖x‖) ^ 2 * ⟪x, V x⟫ - 2 * (‖y‖ / ‖x‖) * ‖y‖ ^ 2 + ⟪y, V y⟫ := by
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      ← hV.inner_left_eq_inner_right x y, ← hy, real_inner_self_eq_norm_sq]
    ring
  rw [h2] at h1
  have h3 := hb x
  have h4 := hb y
  have h5 : (‖y‖ / ‖x‖) ^ 2 * ⟪x, V x⟫ ≤ ‖W‖ * ‖y‖ ^ 2 := by
    calc (‖y‖ / ‖x‖) ^ 2 * ⟪x, V x⟫ ≤ (‖y‖ / ‖x‖) ^ 2 * (‖W‖ * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = ‖W‖ * ‖y‖ ^ 2 := by field_simp
  have h6 : (‖y‖ / ‖x‖) * ‖y‖ ^ 2 ≤ ‖W‖ * ‖y‖ ^ 2 := by linarith
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [norm_zero]
    positivity
  · have h7 := le_of_mul_le_mul_right h6 (pow_pos (norm_pos_iff.2 hy0) 2)
    exact (div_le_iff₀ hx').1 h7

 
theorem inner_inverse_add_le {A : H →L[ℝ] H} (hA : A.IsPositive) (hu : IsUnit A) {w : ℝ}
    (hw : 0 < w) (x u : H) : ⟪u, (A + w • rankOne ℝ x x)⁻¹ʳ u⟫ ≤ ⟪u, A⁻¹ʳ u⟫ := by
  have h1 := RandomDesign.scoreScale_sq (isPositive_inverse hA hu) (Ring.mul_inverse_cancel A hu)
    x u hw (Ring.inverse_mul_cancel _ (isUnit_add_smul_rankOne hA hu hw.le x))
  nlinarith [sq_nonneg (RandomDesign.scoreScale A⁻¹ʳ (A + w • rankOne ℝ x x)⁻¹ʳ x u w)]

end Matrices

section Entries

variable {ι : Type*} [Fintype ι] {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}

 
noncomputable def entryCLM (u v : Vec ι) : Mat ι →L[ℝ] ℝ :=
  (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ (Vec ι) v)

theorem entryCLM_apply (u v : Vec ι) (T : Mat ι) : entryCLM u v T = ⟪u, T v⟫ := rfl

 
theorem mat_ext {S T : Mat ι} (h : ∀ i j, ⟪EuclideanSpace.basisFun ι ℝ i,
    S (EuclideanSpace.basisFun ι ℝ j)⟫ = ⟪EuclideanSpace.basisFun ι ℝ i,
      T (EuclideanSpace.basisFun ι ℝ j)⟫) : S = T := by
  refine ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun ι ℝ).toBasis.ext fun j => ?_)
  refine ext_inner_left_basis (EuclideanSpace.basisFun ι ℝ).toBasis fun i => ?_
  simpa only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe] using h i j

theorem integral_entry {T : Ω → Mat ι} (hT : Integrable T μ) (u v : Vec ι) :
    ⟪u, (∫ ω, T ω ∂μ) v⟫ = ∫ ω, ⟪u, T ω v⟫ ∂μ :=
  ((entryCLM u v).integral_comp_comm hT).symm

 
theorem condExp_eq_of_entries {S T : Ω → Mat ι} (hT : Integrable T μ)
    (h : ∀ u v : Vec ι, μ[fun ω => ⟪u, T ω v⟫ | m] =ᵐ[μ] fun ω => ⟪u, S ω v⟫) :
    μ[T | m] =ᵐ[μ] S := by
  have h1 (i j : ι) := ((entryCLM (EuclideanSpace.basisFun ι ℝ i)
    (EuclideanSpace.basisFun ι ℝ j)).comp_condExp_comm (m := m) hT).trans (h _ _)
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (h1 i)] with ω hω
  exact mat_ext hω

 
theorem condExp_eq_of_inner {f g : Ω → Vec ι} (hf : Integrable f μ)
    (h : ∀ u : Vec ι, μ[fun ω => ⟪u, f ω⟫ | m] =ᵐ[μ] fun ω => ⟪u, g ω⟫) : μ[f | m] =ᵐ[μ] g := by
  have h1 (i : ι) := ((innerSL ℝ (EuclideanSpace.basisFun ι ℝ i)).comp_condExp_comm
    (m := m) hf).trans (h _)
  filter_upwards [ae_all_iff.2 h1] with ω hω
  refine ext_inner_left_basis (EuclideanSpace.basisFun ι ℝ).toBasis fun i => ?_
  rw [OrthonormalBasis.coe_toBasis]
  exact hω i

theorem condExp_entry {T : Ω → Mat ι} (hT : Integrable T μ) (u v : Vec ι) :
    (fun ω => ⟪u, (μ[T | m]) ω v⟫) =ᵐ[μ] μ[fun ω => ⟪u, T ω v⟫ | m] :=
  (entryCLM u v).comp_condExp_comm (m := m) hT

end Entries

section FunctionLaw

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure Ω} [IsFiniteMeasure μ] {U : Ω → X} {V : Ω → Y} {κ : Kernel X Y} [IsMarkovKernel κ]



theorem condDistrib_function (h : HasCondDistrib V U κ μ) {g : X × Y → ℝ} (hg : Measurable g) :
    ∀ᵐ x ∂(μ.map U), condDistrib (fun ω => g (U ω, V ω)) U μ x =
      (κ x).map fun y => g (x, y) := by
  have hU := h.aemeasurable_fst
  have hV := h.aemeasurable_snd
  have h0 (x : X) : ((Kernel.id ×ₖ κ).map g) x = (κ x).map fun y => g (x, y) := by
    rw [Kernel.map_apply _ hg, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.map_map hg measurable_prodMk_left]
    rfl
  have : IsMarkovKernel ((Kernel.id ×ₖ κ).map g) := Kernel.IsMarkovKernel.map _ hg
  have h1 : HasCondDistrib (fun ω => g (U ω, V ω)) U ((Kernel.id ×ₖ κ).map g) μ := by
    refine ⟨by fun_prop, ?_⟩
    have hG : Measurable fun q : X × Y => (q.1, g q) := measurable_fst.prodMk hg
    have h2 : μ.map (fun ω => (U ω, g (U ω, V ω))) =
        (μ.map fun ω => (U ω, V ω)).map fun q : X × Y => (q.1, g q) :=
      (AEMeasurable.map_map_of_aemeasurable hG.aemeasurable h.aemeasurable).symm
    rw [h2, h.map_eq]
    ext s hs
    rw [Measure.map_apply hG hs, Measure.compProd_apply (hG hs), Measure.compProd_apply hs]
    refine lintegral_congr fun x => ?_
    have h3 : Measurable fun y => g (x, y) := hg.comp measurable_prodMk_left
    rw [h0 x, Measure.map_apply h3 (measurable_prodMk_left hs)]
    rfl
  filter_upwards [(hasCondDistrib_iff_condDistrib_ae_eq hU
    (hg.comp_aemeasurable h.aemeasurable)).1 h1] with x hx
  exact hx.trans (h0 x)

end FunctionLaw

section Extend

variable {X : Type*} [MeasurableSpace X]

 
def extendBy (c : X) (k : ℕ) (x : Fin k → X) (i : ℕ) : X := if h : i < k then x ⟨i, h⟩ else c

omit [MeasurableSpace X] in
theorem samplePrefix_extendBy (c : X) (k : ℕ) (x : Fin k → X) :
    samplePrefix k (extendBy c k x) = x := by
  funext i
  simp [extendBy, samplePrefix]

theorem measurable_extendBy (c : X) (k : ℕ) : Measurable (extendBy c k) := by
  refine Measurable.of_eval fun i => ?_
  unfold extendBy
  split_ifs with h
  · exact measurable_pi_apply _
  · exact measurable_const

end Extend

namespace ScoreFamily

variable {ι E : Type u} [Fintype ι] [MeasurableSpace E] (R : ScoreFamily E) (b : Vec ι)
  (A : Mat ι) (P : Measure (Vec ι)) [IsProbabilityMeasure P]

 
theorem coef_eq_of_samplePrefix (k : ℕ) {ω ω' : ℕ → Vec ι × E}
    (h : samplePrefix k ω = samplePrefix k ω') : R.coef b A k ω = R.coef b A k ω' := by
  have h1 (η : ℕ → Vec ι × E) : R.coef b A k η =
      ((R.gradientModel b (Measure.dirac 0)).state (fun _ => 1) k ((b, A), samplePrefix k η)).1 :=
    (congrArg Prod.fst (R.path_eq b A (Measure.dirac 0) k η)).symm
  rw [h1, h1, h]

 
def design (c : Vec ι × E) (k : ℕ) (ω : ℕ → Vec ι × E) : (ℕ → Vec ι × E) × Vec ι :=
  (extendBy c k (samplePrefix k ω), (ω k).1)

omit [Fintype ι] in
theorem measurable_design (c : Vec ι × E) (k : ℕ) : Measurable (design c k) :=
  ((measurable_extendBy c k).comp (measurable_samplePrefix k)).prodMk (measurable_pi_apply k).fst

omit [Fintype ι] in
theorem pastCovariate_eq_comap (c : Vec ι × E) (k : ℕ) :
    pastCovariate ι E k = MeasurableSpace.comap (design c k) inferInstance := by
  refine le_antisymm ?_ ?_
  · have h1 : Measurable fun z : (ℕ → Vec ι × E) × Vec ι => (samplePrefix k z.1, z.2) :=
      ((measurable_samplePrefix k).comp measurable_fst).prodMk measurable_snd
    have h2 : (withCovariate k : (ℕ → Vec ι × E) → _) =
        (fun z : (ℕ → Vec ι × E) × Vec ι => (samplePrefix k z.1, z.2)) ∘ design c k :=
      funext fun ω => Prod.ext (samplePrefix_extendBy c k (samplePrefix k ω)).symm rfl
    rw [pastCovariate, h2]
    exact (h1.comp (comap_measurable (design c k))).comap_le
  · have h1 : Measurable fun z : (Fin k → Vec ι × E) × Vec ι => (extendBy c k z.1, z.2) :=
      ((measurable_extendBy c k).comp measurable_fst).prodMk measurable_snd
    exact (h1.comp (comap_measurable (withCovariate k))).comap_le

theorem coef_design (c : Vec ι × E) (k : ℕ) (ω : ℕ → Vec ι × E) :
    R.coef b A k (design c k ω).1 = R.coef b A k ω :=
  R.coef_eq_of_samplePrefix b A k (samplePrefix_extendBy c k (samplePrefix k ω))

 
noncomputable def scoreAt (k : ℕ) (ω : ℕ → Vec ι × E) : ℝ :=
  R.score (⟪R.coef b A k ω, (ω k).1⟫, (ω k).2)

theorem measurable_scoreAt (k : ℕ) : Measurable (R.scoreAt b A k) := by
  have h1 : Measurable fun ω : ℕ → Vec ι × E => (⟪R.coef b A k ω, (ω k).1⟫, (ω k).2) := by
    fun_prop
  exact R.measurable_score.comp h1

theorem measurable_inverse_info (k : ℕ) : Measurable fun ω => (R.info b A k ω)⁻¹ʳ :=
  (measurable_inverse (R := Mat ι)).comp (R.measurable_info b A k)

 
theorem stronglyMeasurable_inverse_info (k : ℕ) :
    StronglyMeasurable[prefixFiltration (Vec ι × E) k] fun ω => (R.info b A k ω)⁻¹ʳ :=
  ((measurable_inverse (R := Mat ι)).comp
    (R.stronglyMeasurable_info b A k).measurable).stronglyMeasurable

 
theorem stronglyMeasurable_inverse_info_succ (k : ℕ) :
    StronglyMeasurable[pastCovariate ι E k] fun ω => (R.info b A (k + 1) ω)⁻¹ʳ := by
  have h1 : Measurable[pastCovariate ι E k] (R.info b A k) :=
    ((R.stronglyMeasurable_info b A k).mono (prefixFiltration_le_pastCovariate k)).measurable
  have h2 : Measurable[pastCovariate ι E k] fun ω : ℕ → Vec ι × E => (ω k).1 :=
    measurable_snd.comp (comap_measurable (withCovariate k))
  have h3 : Measurable fun x : Vec ι => R.weight ⟪b, x⟫ • rankOne ℝ x x :=
    (R.measurable_weight.comp (by fun_prop)).smul continuous_rankOne_self.measurable
  exact ((measurable_inverse (R := Mat ι)).comp (h1.add (h3.comp h2))).stronglyMeasurable

variable [StandardBorelSpace E] [Nonempty E]



theorem condDistrib_scoreAt (c : Vec ι × E) (k : ℕ) :
    ∀ᵐ z ∂(R.resampling b A P).map (design c k),
      (∫ y, y ∂condDistrib (R.scoreAt b A k) (design c k) (R.resampling b A P) z) = 0 ∧
        (∫ y, y ^ 2 ∂condDistrib (R.scoreAt b A k) (design c k) (R.resampling b A P) z) =
          R.weight ⟪R.coef b A k z.1, z.2⟫ := by
  have ht : Measurable fun z : (ℕ → Vec ι × E) × Vec ι => ⟪R.coef b A k z.1, z.2⟫ := by fun_prop
  have hf : Measurable fun z : (Fin k → Vec ι × E) × Vec ι => (extendBy c k z.1, z.2) :=
    ((measurable_extendBy c k).comp measurable_fst).prodMk measurable_snd
  have h1 := R.hasCondDistrib_outcome b A P k hf ht fun ω =>
    congrArg (fun β => ⟪β, (ω k).1⟫) (R.coef_design b A c k ω)
  have hg : Measurable fun q : ((ℕ → Vec ι × E) × Vec ι) × E =>
      R.score (⟪R.coef b A k q.1.1, q.1.2⟫, q.2) :=
    R.measurable_score.comp ((ht.comp measurable_fst).prodMk measurable_snd)
  have h2 := condDistrib_function h1 hg
  have h3 : (fun ω => R.score (⟪R.coef b A k (extendBy c k (withCovariate k ω).1,
      (withCovariate k ω).2).1, (extendBy c k (withCovariate k ω).1,
        (withCovariate k ω).2).2⟫, (ω k).2)) = R.scoreAt b A k := by
    funext ω
    exact congrArg (fun β => R.score (⟪β, (ω k).1⟫, (ω k).2)) (R.coef_design b A c k ω)
  rw [h3] at h2
  filter_upwards [h2] with z hz
  have hm : Measurable fun y => R.score (⟪R.coef b A k z.1, z.2⟫, y) :=
    R.measurable_score.comp measurable_prodMk_left
  have h4 : condDistrib (R.scoreAt b A k) (design c k) (R.resampling b A P) z =
      (R.law ⟪R.coef b A k z.1, z.2⟫).map fun y => R.score (⟪R.coef b A k z.1, z.2⟫, y) := hz
  rw [h4, integral_map hm.aemeasurable (by fun_prop), integral_map hm.aemeasurable (by fun_prop)]
  exact ⟨R.mean_zero _, rfl⟩

section Moments

variable {A} (hA : A.IsPositive) (hu : IsUnit A)

include hA hu



theorem covariance_facts (u v : Vec ι) {n N : ℕ} (hn : n ≤ N) :
    (∀ j, MemLp (fun ω => ⟪u, R.coef b A j ω⟫) 2 (R.resampling b A P)) ∧
    (R.resampling b A P)[fun ω => ⟪u, R.coef b A N ω⟫ | prefixFiltration (Vec ι × E) n]
      =ᵐ[R.resampling b A P] (fun ω => ⟪u, R.coef b A n ω⟫) ∧
    (∀ j, (R.resampling b A P)[fun ω => ⟪u, R.coef b A (j + 1) ω⟫ - ⟪u, R.coef b A j ω⟫ |
      pastCovariate ι E j] =ᵐ[R.resampling b A P] 0) ∧
    (∀ j, (R.resampling b A P)[fun ω => (⟪u, R.coef b A (j + 1) ω⟫ - ⟪u, R.coef b A j ω⟫) *
        (⟪v, R.coef b A (j + 1) ω⟫ - ⟪v, R.coef b A j ω⟫) | pastCovariate ι E j]
      =ᵐ[R.resampling b A P]
        fun ω => ⟪u, (R.info b A j ω)⁻¹ʳ v⟫ - ⟪u, (R.info b A (j + 1) ω)⁻¹ʳ v⟫) ∧
    (R.resampling b A P)[fun ω => (⟪u, R.coef b A N ω⟫ - ⟪u, R.coef b A n ω⟫) *
        (⟪v, R.coef b A N ω⟫ - ⟪v, R.coef b A n ω⟫) | prefixFiltration (Vec ι × E) n]
      =ᵐ[R.resampling b A P] (fun ω => ⟪u, (R.info b A n ω)⁻¹ʳ v⟫) -
        (R.resampling b A P)[fun ω => ⟪u, (R.info b A N ω)⁻¹ʳ v⟫ |
          prefixFiltration (Vec ι × E) n] := by
  obtain ⟨e⟩ := (inferInstance : Nonempty E)
  let c : Vec ι × E := (0, e)
  have hx (j : ℕ) : StronglyMeasurable[pastCovariate ι E j] fun ω : ℕ → Vec ι × E => (ω j).1 :=
    (measurable_snd.comp (comap_measurable (withCovariate j))).stronglyMeasurable
  have hw (j : ℕ) : StronglyMeasurable[pastCovariate ι E j]
      fun ω : ℕ → Vec ι × E => R.weight ⟪b, (ω j).1⟫ := by
    have h1 : Measurable fun x : Vec ι => R.weight ⟪b, x⟫ := R.measurable_weight.comp (by fun_prop)
    exact (h1.comp (hx j).measurable).stronglyMeasurable
  have hd (j : ℕ) : Measurable fun z : (ℕ → Vec ι × E) × Vec ι =>
      R.weight ⟪R.coef b A j z.1, z.2⟫ := R.measurable_weight.comp (by fun_prop)
  have hstep (j : ℕ) (ω : ℕ → Vec ι × E) : R.coef b A (j + 1) ω = R.coef b A j ω +
      RandomDesign.correction (R.info b A j ω)⁻¹ʳ (ω j).1 (R.weight ⟪b, (ω j).1⟫)
        (R.weight ⟪R.coef b A j (design c j ω).1, (design c j ω).2⟫) •
          (R.info b A (j + 1) ω)⁻¹ʳ (R.scoreAt b A j ω • (ω j).1) := by
    rw [coef_design]
    exact R.coef_succ b A j ω
  have hAV (j : ℕ) (ω : ℕ → Vec ι × E) : R.info b A j ω * (R.info b A j ω)⁻¹ʳ = 1 :=
    Ring.mul_inverse_cancel _ (R.isUnit_info b hA hu j ω)
  have hVA (j : ℕ) (ω : ℕ → Vec ι × E) : (R.info b A j ω)⁻¹ʳ * R.info b A j ω = 1 :=
    Ring.inverse_mul_cancel _ (R.isUnit_info b hA hu j ω)
  have hp (j : ℕ) (ω : ℕ → Vec ι × E) : (R.info b A j ω)⁻¹ʳ.IsPositive :=
    isPositive_inverse (R.isPositive_info b hA j ω) (R.isUnit_info b hA hu j ω)
  have hs (j : ℕ) := RandomDesign.conditional_score (μ := R.resampling b A P)
    (measurable_design c j) (R.measurable_scoreAt b A j).aemeasurable (hd j)
    (fun _ => R.weight_pos _) (R.condDistrib_scoreAt b A P c j)
  have h1 := RandomDesign.simulated_design (μ := R.resampling b A P)
    (ℱ := prefixFiltration (Vec ι × E)) (G := pastCovariate ι E)
    prefixFiltration_le_pastCovariate (fun j => (measurable_withCovariate j).comap_le)
    (β := R.coef b A) (x := fun j ω => (ω j).1) (A := R.info b A)
    (V := fun j ω => (R.info b A j ω)⁻¹ʳ) (w := fun j ω => R.weight ⟪b, (ω j).1⟫)
    (r := R.scoreAt b A) (R.stronglyMeasurable_coef b A) (R.stronglyMeasurable_inverse_info b A)
    (R.stronglyMeasurable_inverse_info_succ b A) hx hw (β₀ := b) (V₀ := A⁻¹ʳ) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) hAV hVA hp (fun _ _ => R.weight_pos _)
    (d := fun j ω => R.weight ⟪R.coef b A j (design c j ω).1, (design c j ω).2⟫)
    (fun _ _ => R.weight_pos _) hstep (fun j => (hs j).1)
    (fun j => by rw [pastCovariate_eq_comap c]; exact (hs j).2.1)
    (fun j => by rw [pastCovariate_eq_comap c]; exact (hs j).2.2) u hn
  have h2 := RandomDesign.random_design_covariance
    (μ := R.resampling b A P) (ℱ := prefixFiltration (Vec ι × E))
    (G := pastCovariate ι E) prefixFiltration_le_pastCovariate
    (β := R.coef b A) (x := fun j ω => (ω j).1) (A := R.info b A)
    (V := fun j ω => (R.info b A j ω)⁻¹ʳ) (w := fun j ω => R.weight ⟪b, (ω j).1⟫)
    (r := R.scoreAt b A) (Z := design c) (d := fun j z => R.weight ⟪R.coef b A j z.1, z.2⟫)
    (measurable_design c) (pastCovariate_eq_comap c)
    (fun j => (R.measurable_scoreAt b A j).aemeasurable) hd
    (R.stronglyMeasurable_coef b A) (R.stronglyMeasurable_inverse_info b A)
    (R.stronglyMeasurable_inverse_info_succ b A) hx hw (β₀ := b) (V₀ := A⁻¹ʳ) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) hAV hVA hp (fun _ _ => R.weight_pos _)
    (fun _ _ => R.weight_pos _) hstep (R.condDistrib_scoreAt b A P c) u v hn
  exact ⟨h1.1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.2.2⟩

 
theorem memLp_coef (k : ℕ) : MemLp (R.coef b A k) 2 (R.resampling b A P) := by
  refine memLp_piLp_iff.2 fun i => ?_
  have h1 := (R.covariance_facts b P hA hu (EuclideanSpace.basisFun ι ℝ i) 0 (le_refl k)).1 k
  simpa only [EuclideanSpace.basisFun_inner] using h1

 
theorem martingale_coef : Martingale (R.coef b A) (prefixFiltration (Vec ι × E))
    (R.resampling b A P) :=
  ⟨R.stronglyMeasurable_coef b A, @fun _ N hn =>
    condExp_eq_of_inner ((R.memLp_coef b P hA hu N).integrable one_le_two) fun u =>
      (R.covariance_facts b P hA hu u 0 hn).2.1⟩

 
theorem integral_coef (N : ℕ) : ∫ ω, R.coef b A N ω ∂(R.resampling b A P) = b := by
  have h1 := (R.martingale_coef b P hA hu).setIntegral_eq (Nat.zero_le N) MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at h1
  rw [← h1]
  simp only [coef_zero, integral_const, probReal_univ, one_smul]

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem inner_inverse_info_le (k : ℕ) (ω : ℕ → Vec ι × E) (u : Vec ι) :
    ⟪u, (R.info b A k ω)⁻¹ʳ u⟫ ≤ ⟪u, A⁻¹ʳ u⟫ := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    exact (inner_inverse_add_le (R.isPositive_info b hA k ω) (R.isUnit_info b hA hu k ω)
      (R.weight_pos _) _ _).trans ih

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem norm_inverse_info_le (k : ℕ) (ω : ℕ → Vec ι × E) :
    ‖(R.info b A k ω)⁻¹ʳ‖ ≤ ‖A⁻¹ʳ‖ :=
  norm_le_of_inner_le (isPositive_inverse (R.isPositive_info b hA k ω) (R.isUnit_info b hA hu k ω))
    (R.inner_inverse_info_le b hA hu k ω)

theorem integrable_inverse_info (k : ℕ) :
    Integrable (fun ω => (R.info b A k ω)⁻¹ʳ) (R.resampling b A P) :=
  Integrable.of_bound (R.measurable_inverse_info b A k).aestronglyMeasurable ‖A⁻¹ʳ‖
    (ae_of_all _ (R.norm_inverse_info_le b hA hu k))

theorem integrable_outer_sub (j k : ℕ) :
    Integrable (fun ω => outer (R.coef b A k ω - R.coef b A j ω)) (R.resampling b A P) := by
  have h1 := (R.memLp_coef b P hA hu k).sub (R.memLp_coef b P hA hu j)
  refine (h1.norm.integrable_sq).mono' (continuous_outer.comp_aestronglyMeasurable
    h1.aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
  exact (norm_outer _).le



theorem condExp_increment (k : ℕ) :
    (R.resampling b A P)[fun ω => R.coef b A (k + 1) ω - R.coef b A k ω | pastCovariate ι E k]
      =ᵐ[R.resampling b A P] 0 := by
  refine condExp_eq_of_inner (((R.memLp_coef b P hA hu (k + 1)).sub
    (R.memLp_coef b P hA hu k)).integrable one_le_two) fun u => ?_
  simp only [inner_sub_right, Pi.zero_apply, inner_zero_right]
  exact (R.covariance_facts b P hA hu u 0 (le_refl k)).2.2.1 k



theorem condExp_outer_increment (k : ℕ) :
    (R.resampling b A P)[fun ω => outer (R.coef b A (k + 1) ω - R.coef b A k ω) |
      pastCovariate ι E k] =ᵐ[R.resampling b A P]
        fun ω => (R.info b A k ω)⁻¹ʳ - (R.info b A (k + 1) ω)⁻¹ʳ := by
  refine condExp_eq_of_entries (R.integrable_outer_sub b P hA hu k (k + 1)) fun u v => ?_
  simp only [inner_outer, inner_sub_apply, inner_sub_right]
  exact (R.covariance_facts b P hA hu u v (le_refl k)).2.2.2.1 k




theorem condExp_outer_change {m N : ℕ} (h : m ≤ N) :
    (R.resampling b A P)[fun ω => outer (R.coef b A N ω - R.coef b A m ω) |
      prefixFiltration (Vec ι × E) m] =ᵐ[R.resampling b A P]
        fun ω => (R.info b A m ω)⁻¹ʳ - ((R.resampling b A P)[fun ω => (R.info b A N ω)⁻¹ʳ |
          prefixFiltration (Vec ι × E) m]) ω := by
  refine condExp_eq_of_entries (R.integrable_outer_sub b P hA hu m N) fun u v => ?_
  simp only [inner_outer, inner_sub_apply, inner_sub_right]
  filter_upwards [(R.covariance_facts b P hA hu u v h).2.2.2.2,
    condExp_entry (m := prefixFiltration (Vec ι × E) m)
      (R.integrable_inverse_info b P hA hu N) u v] with ω h1 h2
  rw [h2]
  exact h1



theorem condCovariance_coef {m N : ℕ} (h : m ≤ N) :
    (R.resampling b A P)[fun ω => outer (R.coef b A N ω -
        ((R.resampling b A P)[R.coef b A N | prefixFiltration (Vec ι × E) m]) ω) |
      prefixFiltration (Vec ι × E) m] =ᵐ[R.resampling b A P]
        fun ω => (R.info b A m ω)⁻¹ʳ - ((R.resampling b A P)[fun ω => (R.info b A N ω)⁻¹ʳ |
          prefixFiltration (Vec ι × E) m]) ω := by
  refine (condExp_congr_ae ?_).trans (R.condExp_outer_change b P hA hu h)
  filter_upwards [(R.martingale_coef b P hA hu).condExp_ae_eq h] with ω hω
  rw [hω]



theorem integral_outer_sub_start (N : ℕ) :
    ∫ ω, outer (R.coef b A N ω - b) ∂(R.resampling b A P) =
      A⁻¹ʳ - ∫ ω, (R.info b A N ω)⁻¹ʳ ∂(R.resampling b A P) := by
  have h1 := R.condExp_outer_change b P hA hu (Nat.zero_le N)
  have h2 := integral_congr_ae h1
  rw [integral_condExp ((prefixFiltration (Vec ι × E)).le 0),
    integral_sub (by simp only [info_zero]; exact integrable_const _) integrable_condExp,
    integral_condExp ((prefixFiltration (Vec ι × E)).le 0)] at h2
  simpa only [info_zero, coef_zero, integral_const, probReal_univ, one_smul] using h2

 
theorem covariance_inner_coef (N : ℕ) (u v : Vec ι) :
    cov[fun ω => ⟪u, R.coef b A N ω⟫, fun ω => ⟪v, R.coef b A N ω⟫; R.resampling b A P] =
      ⟪u, A⁻¹ʳ v⟫ - ∫ ω, ⟪u, (R.info b A N ω)⁻¹ʳ v⟫ ∂(R.resampling b A P) := by
  have hi := (R.memLp_coef b P hA hu N).integrable one_le_two
  have h0 (u : Vec ι) : ∫ ω, ⟪u, R.coef b A N ω⟫ ∂(R.resampling b A P) = ⟪u, b⟫ := by
    rw [integral_inner hi, R.integral_coef b P hA hu N]
  have h1 := congrArg (fun T : Mat ι => ⟪u, T v⟫) (R.integral_outer_sub_start b P hA hu N)
  simp only [inner_sub_apply] at h1
  rw [integral_entry (by simpa only [coef_zero] using R.integrable_outer_sub b P hA hu 0 N),
    integral_entry (R.integrable_inverse_info b P hA hu N)] at h1
  rw [covariance, h0, h0, ← h1]
  simp only [inner_outer, inner_sub_right]

end Moments

end ScoreFamily

end CovarianceLoss.DesignScore

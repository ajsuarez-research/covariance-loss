import CovarianceLoss.GaussianInterval.BootstrapLimit
import CovarianceLoss.TraceClass.Covariance
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence


















namespace CovarianceLoss.TraceClass

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace

universe u

section WeightedSquares

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {J : Type*} {w : J → ℝ}
  {Z : J → Ω → ℝ}

 
noncomputable def weightedSq (c z : ℝ) : ℝ≥0∞ := ENNReal.ofReal (c * z ^ 2)

theorem measurable_weightedSq (c : ℝ) : Measurable (weightedSq c) := by
  unfold weightedSq
  fun_prop

theorem continuous_weightedSq (c : ℝ) : Continuous (weightedSq c) :=
  ENNReal.continuous_ofReal.comp (by fun_prop)

theorem weightedSq_zero (c : ℝ) : weightedSq c 0 = 0 := by simp [weightedSq]

 
theorem lintegral_weightedSq {X : Ω → ℝ} (hX : Measurable X) (h : μ.map X = gaussianReal 0 1)
    {c : ℝ} (hc : 0 ≤ c) : ∫⁻ ω, weightedSq c (X ω) ∂μ = ENNReal.ofReal c := by
  rw [← lintegral_map (measurable_weightedSq c) hX, h]
  simp only [weightedSq, ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul _ (by fun_prop), GaussianInterval.lintegral_sq_gaussianReal]
  simp

 
theorem measure_preimage_pos {X : Ω → ℝ} (hX : Measurable X) (h : μ.map X = gaussianReal 0 1)
    {U : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty) : 0 < μ (X ⁻¹' U) := by
  have : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  rw [← Measure.map_apply hX hU.measurableSet, h]
  exact hU.measure_pos _ hne

variable [Countable J]




theorem measure_sum_lt_pos (hw : ∀ j, 0 ≤ w j) (hs : Summable w) (hZ : ∀ j, Measurable (Z j))
    (hlaw : ∀ j, μ.map (Z j) = gaussianReal 0 1) (hind : iIndepFun Z μ) {δ : ℝ≥0∞} (hδ : 0 < δ)
    (hδ' : δ ≠ ∞) : 0 < μ {ω | ∑' j, weightedSq (w j) (Z j ω) < δ} := by
  classical
  have := hind.isProbabilityMeasure
  have hsum : ∑' j, ENNReal.ofReal (w j) ≠ ∞ := hs.tsum_ofReal_ne_top
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨F, hF⟩ := ((ENNReal.tendsto_tsum_compl_atTop_zero hsum).eventually_lt_const hδ2).exists
  set T : Set J := (F : Set J)ᶜ with hT
  set V : (T → ℝ) → ℝ≥0∞ := fun z => ∑' j : T, weightedSq (w j) (z j) with hV
  have hVm : Measurable V := Measurable.tsum fun j =>
    (measurable_weightedSq _).comp (measurable_pi_apply j)
  have hZT : Measurable fun ω (j : T) => Z j ω := Measurable.of_eval fun j => hZ j
  have hZF : Measurable fun ω (j : (F : Set J)) => Z j ω := Measurable.of_eval fun j => hZ j
  have hint : ∫⁻ ω, V (fun j : T => Z j ω) ∂μ < δ / 2 := by
    change ∫⁻ ω, ∑' j : T, weightedSq (w j) (Z j ω) ∂μ < δ / 2
    rw [lintegral_tsum (f := fun (j : T) ω => weightedSq (w j) (Z j ω)) fun j =>
      ((measurable_weightedSq _).comp (hZ j)).aemeasurable]
    rw [tsum_congr fun j : T => lintegral_weightedSq (hZ j) (hlaw j) (hw j)]
    exact hF
  have hB : 0 < μ ((fun ω (j : T) => Z j ω) ⁻¹' (V ⁻¹' Set.Iio (δ / 2))) := by
    rw [pos_iff_ne_zero]
    intro h
    have h1 : ∀ᵐ ω ∂μ, δ / 2 ≤ V fun j : T => Z j ω :=
      (measure_eq_zero_iff_ae_notMem.1 h).mono fun ω hω => not_lt.1 hω
    have h2 := lintegral_mono_ae h1
    rw [lintegral_const, measure_univ, mul_one] at h2
    exact absurd (h2.trans_lt hint) (lt_irrefl _)
  set ε : ℝ≥0∞ := δ / 2 / (F.card + 1) with hε
  have hε0 : 0 < ε := ENNReal.div_pos hδ2.ne' (by finiteness)
  have hA : 0 < μ (⋂ j ∈ F, Z j ⁻¹' (weightedSq (w j) ⁻¹' Set.Iio ε)) := by
    rw [hind.measure_inter_preimage_eq_mul F fun j _ =>
      measurable_weightedSq (w j) measurableSet_Iio, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun j _ => (measure_preimage_pos (hZ j) (hlaw j)
      (isOpen_Iio.preimage (continuous_weightedSq (w j)))
        ⟨0, by rw [Set.mem_preimage, weightedSq_zero]; exact hε0⟩).ne'
  have hAeq : (⋂ j ∈ F, Z j ⁻¹' (weightedSq (w j) ⁻¹' Set.Iio ε)) =
      (fun ω (j : (F : Set J)) => Z j ω) ⁻¹'
        {z | ∀ j : (F : Set J), weightedSq (w j) (z j) < ε} := by
    ext ω
    simp
  have hAm : MeasurableSet
      {z : ↥(F : Set J) → ℝ | ∀ j : (F : Set J), weightedSq (w j) (z j) < ε} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt
      ((measurable_weightedSq _).comp (measurable_pi_apply j)) measurable_const
  have hFT := hind.indepFun_set (F : Set J) T disjoint_compl_right hZ
  have hAB := hFT.measure_inter_preimage_eq_mul _ _ hAm (hVm (measurableSet_Iio (a := δ / 2)))
  rw [← hAeq] at hAB
  refine (ENNReal.mul_pos hA.ne' hB.ne').trans_le (hAB.symm.le.trans (measure_mono ?_))
  rintro ω ⟨h1, h2⟩
  have h3 : ∑ j ∈ F, weightedSq (w j) (Z j ω) ≤ δ / 2 := by
    refine (Finset.sum_le_card_nsmul F _ ε fun j hj => ?_).trans ?_
    · exact le_of_lt (Set.mem_iInter₂.1 h1 j hj)
    · rw [nsmul_eq_mul, hε]
      calc (F.card : ℝ≥0∞) * (δ / 2 / (F.card + 1)) ≤ (F.card + 1) * (δ / 2 / (F.card + 1)) := by
            gcongr
            exact le_self_add
        _ = δ / 2 := ENNReal.mul_div_cancel (by simp) (by finiteness)
  have h4 : ∑' j, weightedSq (w j) (Z j ω) =
      ∑ j ∈ F, weightedSq (w j) (Z j ω) + V fun j : T => Z j ω := by
    rw [← Finset.tsum_subtype' F fun j => weightedSq (w j) (Z j ω)]
    exact (CompleteLattice.summable.tsum_add_tsum_compl CompleteLattice.summable).symm
  change ∑' j, weightedSq (w j) (Z j ω) < δ
  rw [h4, ← ENNReal.add_halves δ]
  exact ENNReal.add_lt_add_of_le_of_lt
    (h3.trans_lt (ENNReal.div_lt_top hδ' two_ne_zero)).ne h3 h2

omit [Countable J] in
 
theorem sum_eq_add_compl (j₀ : J) (z : J → ℝ) : ∑' j, weightedSq (w j) (z j) =
    weightedSq (w j₀) (z j₀) + ∑' j : ({j₀}ᶜ : Set J), weightedSq (w j) (z j) := by
  have h := (CompleteLattice.summable (f := fun j : ({j₀} : Set J) => weightedSq (w j) (z j))
    ).tsum_add_tsum_compl (f := fun j => weightedSq (w j) (z j)) CompleteLattice.summable
  rw [← h, tsum_singleton j₀ fun j => weightedSq (w j) (z j)]

 
theorem indepFun_compl_sum (hZ : ∀ j, Measurable (Z j)) (hind : iIndepFun Z μ) (j₀ : J) :
    IndepFun (fun ω => ∑' j : ({j₀}ᶜ : Set J), weightedSq (w j) (Z j ω)) (Z j₀) μ := by
  have h := (hind.indepFun_set {j₀} {j₀}ᶜ disjoint_compl_right hZ).symm
  exact h.comp (φ := fun z : ↥({j₀}ᶜ : Set J) → ℝ =>
      ∑' j : ({j₀}ᶜ : Set J), weightedSq (w j) (z j))
    (ψ := fun z : ↥({j₀} : Set J) → ℝ => z ⟨j₀, rfl⟩)
    (Measurable.tsum fun j => (measurable_weightedSq _).comp (measurable_pi_apply j))
    (measurable_pi_apply _)



theorem measure_sum_eq_zero (hZ : ∀ j, Measurable (Z j))
    (hlaw : ∀ j, μ.map (Z j) = gaussianReal 0 1) (hind : iIndepFun Z μ) {j₀ : J} (hj : 0 < w j₀)
    {c : ℝ≥0∞} (hc : c ≠ ∞) : μ {ω | ∑' j, weightedSq (w j) (Z j ω) = c} = 0 := by
  have := hind.isProbabilityMeasure
  set V : Ω → ℝ≥0∞ := fun ω => ∑' j : ({j₀}ᶜ : Set J), weightedSq (w j) (Z j ω) with hV
  have hVm : Measurable V :=
    Measurable.tsum fun j => (measurable_weightedSq _).comp (hZ j)
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map hVm.aemeasurable (hZ j₀).aemeasurable).1
    (indepFun_compl_sum (w := w) hZ hind j₀)
  have hS : MeasurableSet {p : ℝ≥0∞ × ℝ | weightedSq (w j₀) p.2 + p.1 = c} :=
    measurableSet_eq_fun (((measurable_weightedSq _).comp measurable_snd).add measurable_fst)
      measurable_const
  have h2 : {ω | ∑' j, weightedSq (w j) (Z j ω) = c} =
      (fun ω => (V ω, Z j₀ ω)) ⁻¹' {p : ℝ≥0∞ × ℝ | weightedSq (w j₀) p.2 + p.1 = c} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, sum_eq_add_compl j₀ fun j => Z j ω, hV]
  rw [h2, ← Measure.map_apply (hVm.prodMk (hZ j₀)) hS, h1, Measure.measure_prod_null hS, hlaw]
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  refine ae_of_all _ fun v => ?_
  set r := (c - v).toReal / w j₀ with hr
  have h3 : Prod.mk v ⁻¹' {p : ℝ≥0∞ × ℝ | weightedSq (w j₀) p.2 + p.1 = c} ⊆ {√r, -√r} := by
    intro z hz
    have hz' : weightedSq (w j₀) z + v = c := hz
    have hv : v ≠ ∞ := ne_top_of_le_ne_top hc (hz' ▸ le_add_self)
    have h4 : weightedSq (w j₀) z = c - v := ENNReal.eq_sub_of_add_eq hv hz'
    have h5 : w j₀ * z ^ 2 = (c - v).toReal := by
      rw [← h4, weightedSq, ENNReal.toReal_ofReal (by positivity)]
    have h6 : z ^ 2 = r := by
      rw [hr, ← h5]
      field_simp
    have h7 : √r = |z| := by rw [← h6, Real.sqrt_sq_eq_abs]
    rw [h7, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases abs_choice z with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, neg_neg])
  exact ((Set.toFinite _).subset h3).measure_zero _




theorem measure_sum_mem_Ioo_pos (hw : ∀ j, 0 ≤ w j) (hs : Summable w)
    (hZ : ∀ j, Measurable (Z j)) (hlaw : ∀ j, μ.map (Z j) = gaussianReal 0 1)
    (hind : iIndepFun Z μ) {j₀ : J} (hj : 0 < w j₀) {s t : ℝ} (hs0 : 0 ≤ s) (hst : s < t) :
    0 < μ {ω | ENNReal.ofReal s < ∑' j, weightedSq (w j) (Z j ω) ∧
      ∑' j, weightedSq (w j) (Z j ω) < ENNReal.ofReal t} := by
  have := hind.isProbabilityMeasure
  set δ := (t - s) / 2 with hδ
  have hδ0 : 0 < δ := by
    rw [hδ]
    linarith
  have h1 : 0 < μ ((fun ω => ∑' j : ({j₀}ᶜ : Set J), weightedSq (w j) (Z j ω)) ⁻¹'
      Set.Iio (ENNReal.ofReal δ)) :=
    measure_sum_lt_pos (w := fun j : ({j₀}ᶜ : Set J) => w j) (Z := fun j : ({j₀}ᶜ : Set J) => Z j)
      (fun j => hw j) (hs.subtype _) (fun j => hZ j) (fun j => hlaw j)
      (hind.precomp Subtype.val_injective) (ENNReal.ofReal_pos.2 hδ0) ENNReal.ofReal_ne_top
  set U : Set ℝ := {z | s < w j₀ * z ^ 2 ∧ w j₀ * z ^ 2 < t - δ} with hU
  have hUc : Continuous fun z : ℝ => w j₀ * z ^ 2 := by fun_prop
  have hUo : IsOpen U := (isOpen_lt continuous_const hUc).inter (isOpen_lt hUc continuous_const)
  have hUne : U.Nonempty := by
    refine ⟨√((s + (t - δ)) / 2 / w j₀), ?_⟩
    have h2 : 0 ≤ (s + (t - δ)) / 2 / w j₀ := by
      refine div_nonneg ?_ hj.le
      rw [hδ]
      linarith
    have h3 : w j₀ * √((s + (t - δ)) / 2 / w j₀) ^ 2 = (s + (t - δ)) / 2 := by
      rw [Real.sq_sqrt h2]
      field_simp
    rw [hU, Set.mem_ofPred_eq, h3, hδ]
    constructor <;> linarith
  have h2 := measure_preimage_pos (hZ j₀) (hlaw j₀) hUo hUne
  have h3 := (indepFun_compl_sum (w := w) hZ hind j₀).measure_inter_preimage_eq_mul
    _ _ (measurableSet_Iio (a := ENNReal.ofReal δ)) hUo.measurableSet
  refine (ENNReal.mul_pos h1.ne' h2.ne').trans_le (h3.symm.le.trans (measure_mono ?_))
  rintro ω ⟨h4, h5, h6⟩
  have h4' : ∑' j : ({j₀}ᶜ : Set J), weightedSq (w j) (Z j ω) < ENNReal.ofReal δ := h4
  rw [Set.mem_ofPred_eq, sum_eq_add_compl j₀ fun j => Z j ω]
  constructor
  · exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs0).2 h5).trans_le le_self_add
  · have h7 : weightedSq (w j₀) (Z j₀ ω) < ENNReal.ofReal (t - δ) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 h6
    have h8 : ENNReal.ofReal t = ENNReal.ofReal (t - δ) + ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_add (by rw [hδ]; linarith) hδ0.le, sub_add_cancel]
    rw [h8]
    exact ENNReal.add_lt_add h7 h4'

end WeightedSquares

section Expansion

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {γ : Measure H} [IsGaussian γ]



theorem inner_covariance_gaussian (hγ : ∫ x, x ∂γ = 0) (x y : H) :
    ⟪(covariance γ (fun z => z) : H →L[ℝ] H) x, y⟫ = ∫ z, ⟪z, x⟫ * ⟪z, y⟫ ∂γ := by
  have hid : MemLp (fun z : H => z) 2 γ := IsGaussian.memLp_two_id
  rw [coe_covariance hid, Intervention.inner_featureCovariance hid, hγ, inner_zero_left, zero_mul,
    sub_zero]




theorem exists_spectral_expansion (hγ : ∫ x, x ∂γ = 0) :
    ∃ (J : Type u) (_ : Countable J) (e : J → H) (ν : J → ℝ), Orthonormal ℝ e ∧
      (∀ j, (covariance γ (fun z => z) : H →L[ℝ] H) (e j) = ν j • e j) ∧ (∀ j, 0 < ν j) ∧
      HasSum ν (Operator.trace (covariance γ fun z => z)) ∧
      (∀ j, γ.map (fun x => ⟪x, e j⟫ / √(ν j)) = gaussianReal 0 1) ∧
      iIndepFun (fun j (x : H) => ⟪x, e j⟫ / √(ν j)) γ ∧
      ∀ᵐ x ∂γ, HasSum (fun j => ν j * (⟪x, e j⟫ / √(ν j)) ^ 2) (‖x‖ ^ 2) := by
  classical
  have hid : MemLp (fun z : H => z) 2 γ := IsGaussian.memLp_two_id
  set C : Operator H := covariance γ fun z => z with hC
  have hpos : (C : H →L[ℝ] H).IsPositive := covariance_isPositive hid
  obtain ⟨ι, e, l, he⟩ := exists_hilbertBasis_eigenvectors
    (isCompactOperator_of_traceENorm C.traceENorm_coe_ne_top) hpos.1
  have : Countable ι := HilbertCoupling.countable_orthonormal e.orthonormal
  have hmem (i : ι) : MemLp (fun x : H => ⟪x, e i⟫) 2 γ := hid.inner_const (e i)
  have hdiag (i j : ι) : ∫ z, ⟪z, e i⟫ * ⟪z, e j⟫ ∂γ = if i = j then l i else 0 := by
    rw [← inner_covariance_gaussian hγ, ← hC, he, real_inner_smul_left,
      orthonormal_iff_ite.1 e.orthonormal i j, mul_ite, mul_one, mul_zero]
  have hl0 (i : ι) : 0 ≤ l i := by
    have h := hdiag i i
    rw [ite_eq_left rfl] at h
    rw [← h]
    exact integral_nonneg fun z => mul_self_nonneg _
  have hsum : HasSum l (Operator.trace C) := (Operator.hasSum_trace e C).congr_fun fun i => by
    rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow, mul_one]
  have hmean (i : ι) : ∫ x, ⟪x, e i⟫ ∂γ = 0 := by
    simp only [real_inner_comm (e i)]
    rw [integral_inner (hid.integrable one_le_two), hγ, inner_zero_right]
  have hsub : Function.support l ⊆ {i | 0 < l i} := fun i hi => (hl0 i).lt_of_ne' hi
  refine ⟨{i // 0 < l i}, inferInstance, fun j => e j, fun j => l j,
    e.orthonormal.comp _ Subtype.val_injective, fun j => he j, fun j => j.2,
    (hasSum_subtype_iff_of_support_subset hsub).2 hsum, fun j => ?_, ?_, ?_⟩
  · have hlaw : HasGaussianLaw (fun x : H => ⟪x, e j⟫ / √(l j)) γ := by
      have h := (IsGaussian.hasGaussianLaw_id (μ := γ)).map_fun ((√(l j))⁻¹ • innerSL ℝ (e j))
      have h' : (fun x : H => ((√(l j))⁻¹ • innerSL ℝ (e j)) (id x)) =
          fun x : H => ⟪x, e j⟫ / √(l j) := by
        ext x
        simp [real_inner_comm, div_eq_inv_mul]
      rwa [h'] at h
    have hm0 : ∫ x, ⟪x, e j⟫ / √(l j) ∂γ = 0 := by
      rw [integral_div, hmean, zero_div]
    have hv : Var[fun x : H => ⟪x, e j⟫ / √(l j); γ] = 1 := by
      rw [variance_of_integral_eq_zero (by fun_prop) hm0]
      have h (x : H) : (⟪x, e j⟫ / √(l j)) ^ 2 = ⟪x, e j⟫ * ⟪x, e j⟫ / l j := by
        rw [div_pow, Real.sq_sqrt j.2.le, sq]
      simp only [h]
      rw [integral_div, hdiag, ite_eq_left rfl, div_self j.2.ne']
    rw [hlaw.map_eq_gaussianReal, hm0, hv, Real.toNNReal_one]
  · refine iIndepFun_iff_finset.2 fun s => ?_
    refine HasGaussianLaw.iIndepFun_of_covariance_eq_zero ?_ fun i j hij => ?_
    · have h := (IsGaussian.hasGaussianLaw_id (μ := γ)).map_fun
        (ContinuousLinearMap.pi fun j : s => (√(l j))⁻¹ • innerSL ℝ (e j))
      have h' : (fun x : H => (ContinuousLinearMap.pi fun j : s =>
          (√(l j))⁻¹ • innerSL ℝ (e j)) (id x)) = fun x (j : s) => ⟪x, e j⟫ / √(l j) := by
        ext x j
        simp [real_inner_comm, div_eq_inv_mul]
      rwa [h'] at h
    · have h1 (i : s) : MemLp (fun x : H => ⟪x, e i⟫ / √(l i)) 2 γ := by
        simp only [div_eq_mul_inv]
        exact (hmem i).mul_const _
      change cov[fun x : H => ⟪x, e i⟫ / √(l i), fun x : H => ⟪x, e j⟫ / √(l j); γ] = 0
      rw [covariance_eq_sub (h1 i) (h1 j)]
      have h2 (x : H) : ⟪x, e i⟫ / √(l i) * (⟪x, e j⟫ / √(l j)) =
          ⟪x, e i⟫ * ⟪x, e j⟫ / (√(l i) * √(l j)) := div_mul_div_comm _ _ _ _
      simp only [Pi.mul_apply, h2]
      rw [integral_div, integral_div, hdiag, hmean, zero_div, zero_mul, sub_zero,
        ite_eq_right fun h => hij (Subtype.ext (Subtype.ext h)), zero_div]
  · have h0 : ∀ᵐ x ∂γ, ∀ i, l i = 0 → ⟪x, e i⟫ = 0 := by
      refine ae_all_iff.2 fun i => ?_
      by_cases hi : l i = 0
      · have h := hdiag i i
        rw [ite_eq_left rfl, hi, integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg _)
          ((hmem i).integrable_mul (hmem i))] at h
        filter_upwards [h] with x hx _ using mul_self_eq_zero.1 hx
      · exact ae_of_all _ fun x h => absurd h hi
    filter_upwards [h0] with x hx
    have h1 : HasSum (fun i => ⟪x, e i⟫ ^ 2) (‖x‖ ^ 2) := by
      have h := e.hasSum_inner_mul_inner x x
      rw [real_inner_self_eq_norm_sq] at h
      exact h.congr_fun fun i => by rw [real_inner_comm x, sq]
    have h2 : Function.support (fun i => ⟪x, e i⟫ ^ 2) ⊆ {i | 0 < l i} := fun i hi =>
      (hl0 i).lt_of_ne' fun h => hi (by
        change ⟪x, e i⟫ ^ 2 = 0
        rw [hx i h, zero_pow two_ne_zero])
    refine ((hasSum_subtype_iff_of_support_subset h2).2 h1).congr_fun fun j => ?_
    rw [Function.comp_apply, div_pow, Real.sq_sqrt (le_of_lt j.2), mul_div_cancel₀ _ (ne_of_gt j.2)]



theorem exists_weightedSq_expansion (hγ : ∫ x, x ∂γ = 0) (hγ0 : γ ≠ Measure.dirac 0) :
    ∃ (J : Type u) (_ : Countable J) (ν : J → ℝ) (Z : J → H → ℝ), Nonempty J ∧ (∀ j, 0 < ν j) ∧
      Summable ν ∧ 0 < ∑' j, ν j ∧ (∀ j, Measurable (Z j)) ∧
      (∀ j, γ.map (Z j) = gaussianReal 0 1) ∧ iIndepFun Z γ ∧
      ∀ᵐ x ∂γ, ∑' j, weightedSq (ν j) (Z j x) = ENNReal.ofReal (‖x‖ ^ 2) := by
  obtain ⟨J, hJ, e, ν, -, -, hν, hs, hlaw, hind, hP⟩ := exists_spectral_expansion hγ
  have hne : Nonempty J := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 : (fun x : H => x) =ᵐ[γ] fun _ => 0 := by
      filter_upwards [hP] with x hx
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (hx.unique hasSum_empty))
    refine hγ0 ?_
    rw [← Measure.map_id' (μ := γ), Measure.map_congr h1, Measure.map_const, measure_univ, one_smul]
  obtain ⟨j₀⟩ := id hne
  refine ⟨J, hJ, ν, fun j x => ⟪x, e j⟫ / √(ν j), hne, hν, hs.summable,
    hs.summable.tsum_pos (fun j => (hν j).le) j₀ (hν j₀), fun j => by fun_prop, hlaw, hind, ?_⟩
  filter_upwards [hP] with x hx
  rw [← hx.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun j => by have := hν j; positivity)
    hx.summable]
  rfl

 
theorem measure_norm_eq_of_expansion (hγ : ∫ x, x ∂γ = 0) (hγ0 : γ ≠ Measure.dirac 0) (r : ℝ) :
    γ {x | ‖x‖ = r} = 0 := by
  obtain ⟨J, _, ν, Z, ⟨j₀⟩, hν, -, -, hZ, hlaw, hind, hP⟩ := exists_weightedSq_expansion hγ hγ0
  refine measure_mono_null_ae ?_ (measure_sum_eq_zero (w := ν) hZ hlaw hind (hν j₀)
    (c := ENNReal.ofReal (r ^ 2)) ENNReal.ofReal_ne_top)
  filter_upwards [hP] with x hx h
  have h' : ‖x‖ = r := h
  exact hx.trans (by rw [h'])



theorem measure_shell_pos_of_expansion (hγ : ∫ x, x ∂γ = 0) (hγ0 : γ ≠ Measure.dirac 0) {r s : ℝ}
    (hr : 0 ≤ r) (hrs : r < s) : 0 < γ {x | r < ‖x‖ ∧ ‖x‖ < s} := by
  obtain ⟨J, _, ν, Z, ⟨j₀⟩, hν, hs, -, hZ, hlaw, hind, hP⟩ := exists_weightedSq_expansion hγ hγ0
  refine (measure_sum_mem_Ioo_pos (fun j => (hν j).le) hs hZ hlaw hind (hν j₀) (sq_nonneg r)
    (pow_lt_pow_left₀ hrs hr two_ne_zero)).trans_le (measure_mono_ae ?_)
  filter_upwards [hP] with x hx h
  have h' : ENNReal.ofReal (r ^ 2) < ENNReal.ofReal (‖x‖ ^ 2) ∧
      ENNReal.ofReal (‖x‖ ^ 2) < ENNReal.ofReal (s ^ 2) := hx ▸ h
  exact ⟨lt_of_pow_lt_pow_left₀ 2 (norm_nonneg x)
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sq_nonneg r)).1 h'.1),
    lt_of_pow_lt_pow_left₀ 2 (hr.trans hrs.le)
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sq_nonneg _)).1 h'.2)⟩

end Expansion

end CovarianceLoss.TraceClass

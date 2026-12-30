import CovarianceLoss.TransportRegion.FiberContinuation























open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Dirichlet
  CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

 
noncomputable def vertexLaw : Measure (Fin 3) :=
  ENNReal.ofReal (1 / 3) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2)

instance isProbabilityMeasure_vertexLaw : IsProbabilityMeasure vertexLaw := by
  refine ⟨?_⟩
  simp only [vertexLaw, smul_apply, add_apply, measure_univ, smul_eq_mul]
  rw [show (1 + 1 + 1 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one]
  congr 1
  norm_num

 
theorem integral_vertexLaw {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : Fin 3 → F) :
    ∫ i, f i ∂vertexLaw = (1 / 3 : ℝ) • (f 0 + f 1 + f 2) := by
  have i (μ : Measure (Fin 3)) [IsFiniteMeasure μ] : Integrable f μ := .of_finite
  rw [vertexLaw, integral_smul_measure, integral_add_measure (i _) (i _),
    integral_add_measure (i _) (i _), integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by norm_num)]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {e₀ e₁ : H}



theorem vertex_sum_of_condExp_eq {Z T : Fin 3 → H}
    (hreg : vertexLaw[Z | MeasurableSpace.comap T inferInstance] =ᵐ[vertexLaw] T) (t : H) :
    {i | T i = t}.indicator (fun i ↦ Z i - T i) 0 +
      {i | T i = t}.indicator (fun i ↦ Z i - T i) 1 +
        {i | T i = t}.indicator (fun i ↦ Z i - T i) 2 = 0 := by
  have hm : MeasurableSpace.comap T inferInstance ≤ (inferInstance : MeasurableSpace (Fin 3)) :=
    (measurable_of_finite T).comap_le
  have hint (f : Fin 3 → H) : Integrable f vertexLaw := .of_finite
  have hs : MeasurableSet[MeasurableSpace.comap T inferInstance] {i | T i = t} :=
    ⟨{t}, measurableSet_singleton t, rfl⟩
  have h1 := setIntegral_condExp hm (hint Z) hs
  rw [integral_congr_ae (ae_restrict_of_ae hreg)] at h1
  have h2 : ∫ i in {i | T i = t}, (Z i - T i) ∂vertexLaw = 0 := by
    rw [integral_sub (hint Z).integrableOn (hint T).integrableOn, h1, sub_self]
  rw [← integral_indicator MeasurableSet.of_discrete, integral_vertexLaw] at h2
  exact (smul_eq_zero.1 h2).resolve_left (by norm_num)




theorem vertex_condExp_eq {Z T : Fin 3 → H} (h01 : T 0 = T 1) (hsum : Z 0 + Z 1 = T 0 + T 1)
    (h2 : Z 2 = T 2) : vertexLaw[Z | MeasurableSpace.comap T inferInstance] =ᵐ[vertexLaw] T := by
  have hm : MeasurableSpace.comap T inferInstance ≤ (inferInstance : MeasurableSpace (Fin 3)) :=
    (measurable_of_finite T).comap_le
  have hint (f : Fin 3 → H) : Integrable f vertexLaw := .of_finite
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm (hint Z)
    (fun s _ _ ↦ (hint T).integrableOn) (fun s hs _ ↦ ?_)
    (comap_measurable T).stronglyMeasurable.aestronglyMeasurable).symm
  obtain ⟨B, -, rfl⟩ := hs
  rw [← integral_indicator MeasurableSet.of_discrete,
    ← integral_indicator MeasurableSet.of_discrete, integral_vertexLaw, integral_vertexLaw]
  congr 1
  have h1 : (1 : Fin 3) ∈ T ⁻¹' B ↔ (0 : Fin 3) ∈ T ⁻¹' B := by
    rw [Set.mem_preimage, Set.mem_preimage, h01]
  by_cases hB0 : (0 : Fin 3) ∈ T ⁻¹' B <;> by_cases hB2 : (2 : Fin 3) ∈ T ⁻¹' B
  · simp only [Set.indicator_of_mem hB0, Set.indicator_of_mem (h1.2 hB0),
      Set.indicator_of_mem hB2]
    rw [hsum, h2]
  · simp only [Set.indicator_of_mem hB0, Set.indicator_of_mem (h1.2 hB0),
      Set.indicator_of_notMem hB2]
    rw [hsum]
  · simp only [Set.indicator_of_notMem hB0, Set.indicator_of_notMem (mt h1.1 hB0),
      Set.indicator_of_mem hB2]
    rw [h2]
  · simp only [Set.indicator_of_notMem hB0, Set.indicator_of_notMem (mt h1.1 hB0),
      Set.indicator_of_notMem hB2]





theorem vertex_cases (Φ : Fin 3 → H) (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (hreg : vertexLaw[fun i ↦ Φ i - ∫ j, Φ j ∂vertexLaw |
        MeasurableSpace.comap (fun i ↦ K.starProjection (Φ i - ∫ j, Φ j ∂vertexLaw))
          inferInstance]
      =ᵐ[vertexLaw] fun i ↦ K.starProjection (Φ i - ∫ j, Φ j ∂vertexLaw)) :
    (∀ i, Φ i - ∫ j, Φ j ∂vertexLaw ∈ K) ∨ (∀ i, Φ i - ∫ j, Φ j ∂vertexLaw ∈ Kᗮ) ∨
      ⟪Φ 0 - Φ 1, Φ 2 - ∫ j, Φ j ∂vertexLaw⟫ = 0 ∨
      ⟪Φ 0 - Φ 2, Φ 1 - ∫ j, Φ j ∂vertexLaw⟫ = 0 ∨
      ⟪Φ 1 - Φ 2, Φ 0 - ∫ j, Φ j ∂vertexLaw⟫ = 0 := by
  have h3 (w : H) : (3 : ℝ) • w = w + w + w := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
  obtain ⟨m, hm⟩ : ∃ m : H, m = ∫ j, Φ j ∂vertexLaw := ⟨_, rfl⟩
  have hcen : (Φ 0 - m) + (Φ 1 - m) + (Φ 2 - m) = 0 := by
    have h : m + m + m = Φ 0 + Φ 1 + Φ 2 := by
      rw [← h3, hm, integral_vertexLaw, smul_smul]
      norm_num
    rw [show (Φ 0 - m) + (Φ 1 - m) + (Φ 2 - m) = (Φ 0 + Φ 1 + Φ 2) - (m + m + m) by abel, h,
      sub_self]
  rw [← hm] at hreg ⊢
  obtain ⟨T, hT⟩ : ∃ T : Fin 3 → H, T = fun i ↦ K.starProjection (Φ i - m) := ⟨_, rfl⟩
  rw [← hT] at hreg
  have hE := vertex_sum_of_condExp_eq hreg
  have hTi (i : Fin 3) : T i = K.starProjection (Φ i - m) := by rw [hT]
  have hin {i : Fin 3} (h : Φ i - m - T i = 0) : Φ i - m ∈ K := by
    rw [← Submodule.starProjection_eq_self_iff, ← hTi]
    exact (sub_eq_zero.1 h).symm
  have hperp {i j : Fin 3} (h : T i = T j) : Φ i - Φ j ∈ Kᗮ := by
    rw [← Submodule.starProjection_apply_eq_zero_iff,
      show Φ i - Φ j = (Φ i - m) - (Φ j - m) by abel, map_sub, ← hTi, ← hTi, h, sub_self]
  have hall (p : Fin 3 → Prop) (h0 : p 0) (h1 : p 1) (h2 : p 2) : ∀ i, p i := by
    intro i
    fin_cases i <;> assumption
  have hmem (i : Fin 3) : i ∈ {j | T j = T i} := rfl
  by_cases h01 : T 0 = T 1
  · by_cases h02 : T 0 = T 2
    · right
      left
      have h := hE (T 0)
      rw [Set.indicator_of_mem (hmem 0),
        Set.indicator_of_mem (show (1 : Fin 3) ∈ {j | T j = T 0} from h01.symm),
        Set.indicator_of_mem (show (2 : Fin 3) ∈ {j | T j = T 0} from h02.symm), ← h01,
        ← h02] at h
      have h4 : T 0 + T 0 + T 0 = 0 := by
        rw [show T 0 + T 0 + T 0 = ((Φ 0 - m) + (Φ 1 - m) + (Φ 2 - m)) -
          ((Φ 0 - m - T 0) + (Φ 1 - m - T 0) + (Φ 2 - m - T 0)) by abel, hcen, h, sub_self]
      have h0 : T 0 = 0 := by
        rw [← h3] at h4
        exact (smul_eq_zero.1 h4).resolve_left (by norm_num)
      refine hall _ ?_ ?_ ?_ <;> rw [← Submodule.starProjection_apply_eq_zero_iff, ← hTi]
      · exact h0
      · rw [← h01]
        exact h0
      · rw [← h02]
        exact h0
    · right
      right
      left
      have h12 : T 1 ≠ T 2 := fun h ↦ h02 (h01.trans h)
      have h := hE (T 2)
      rw [Set.indicator_of_notMem (show (0 : Fin 3) ∉ {j | T j = T 2} from h02),
        Set.indicator_of_notMem (show (1 : Fin 3) ∉ {j | T j = T 2} from h12),
        Set.indicator_of_mem (hmem 2), zero_add, zero_add] at h
      exact Submodule.inner_left_of_mem_orthogonal (hin h) (hperp h01)
  · by_cases h02 : T 0 = T 2
    · right
      right
      right
      left
      have h12 : T 1 ≠ T 2 := fun h ↦ h01 (h02.trans h.symm)
      have h := hE (T 1)
      rw [Set.indicator_of_notMem (show (0 : Fin 3) ∉ {j | T j = T 1} from h01),
        Set.indicator_of_mem (hmem 1),
        Set.indicator_of_notMem (show (2 : Fin 3) ∉ {j | T j = T 1} from h12.symm), zero_add,
        add_zero] at h
      exact Submodule.inner_left_of_mem_orthogonal (hin h) (hperp h02)
    · by_cases h12 : T 1 = T 2
      · right
        right
        right
        right
        have h := hE (T 0)
        rw [Set.indicator_of_mem (hmem 0),
          Set.indicator_of_notMem (show (1 : Fin 3) ∉ {j | T j = T 0} from Ne.symm h01),
          Set.indicator_of_notMem (show (2 : Fin 3) ∉ {j | T j = T 0} from Ne.symm h02),
          add_zero, add_zero] at h
        exact Submodule.inner_left_of_mem_orthogonal (hin h) (hperp h12)
      · left
        refine hall _ ?_ ?_ ?_
        · have h := hE (T 0)
          rw [Set.indicator_of_mem (hmem 0),
            Set.indicator_of_notMem (show (1 : Fin 3) ∉ {j | T j = T 0} from Ne.symm h01),
            Set.indicator_of_notMem (show (2 : Fin 3) ∉ {j | T j = T 0} from Ne.symm h02),
            add_zero, add_zero] at h
          exact hin h
        · have h := hE (T 1)
          rw [Set.indicator_of_notMem (show (0 : Fin 3) ∉ {j | T j = T 1} from h01),
            Set.indicator_of_mem (hmem 1),
            Set.indicator_of_notMem (show (2 : Fin 3) ∉ {j | T j = T 1} from Ne.symm h12),
            zero_add, add_zero] at h
          exact hin h
        · have h := hE (T 2)
          rw [Set.indicator_of_notMem (show (0 : Fin 3) ∉ {j | T j = T 2} from h02),
            Set.indicator_of_notMem (show (1 : Fin 3) ∉ {j | T j = T 2} from h12),
            Set.indicator_of_mem (hmem 2), zero_add, zero_add] at h
          exact hin h

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
 
theorem inner_pair_pair (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1) (h₀₁ : ⟪e₀, e₁⟫ = 0) (s t s' t' : ℝ) :
    ⟪s • e₀ + t • e₁, s' • e₀ + t' • e₁⟫ = s * s' + t * t' := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_pair_left h₀ h₀₁,
    inner_pair_right h₁ h₀₁]
  ring

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
 
theorem starProjection_span_pair (h₁ : ‖e₁‖ = 1) (h₀₁ : ⟪e₀, e₁⟫ = 0) (s t : ℝ) :
    (ℝ ∙ e₁).starProjection (s • e₀ + t • e₁) = t • e₁ := by
  rw [Submodule.starProjection_unit_singleton ℝ h₁, real_inner_comm,
    inner_pair_right h₁ h₀₁]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
 
theorem memLp_vertex (Φ : Fin 3 → H) (q : Measure (Fin 3)) [IsProbabilityMeasure q] :
    MemLp Φ 2 q :=
  MemLp.of_bound (measurable_of_finite Φ).aestronglyMeasurable (∑ i, ‖Φ i‖)
    (ae_of_all _ fun i ↦ Finset.single_le_sum (f := fun i ↦ ‖Φ i‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ i))



def scalene (e₀ e₁ : H) : Fin 3 → H :=
  ![(0 : ℝ) • e₀ + (0 : ℝ) • e₁, (1 : ℝ) • e₀ + (0 : ℝ) • e₁, (0 : ℝ) • e₀ + (2 : ℝ) • e₁]



noncomputable def isosceles (e₀ e₁ : H) : Fin 3 → H :=
  ![(-1 : ℝ) • e₀ + (-2 / 3 : ℝ) • e₁, (1 : ℝ) • e₀ + (-2 / 3 : ℝ) • e₁,
    (0 : ℝ) • e₀ + (4 / 3 : ℝ) • e₁]

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
 
theorem integral_scalene :
    ∫ j, scalene e₀ e₁ j ∂vertexLaw = (1 / 3 : ℝ) • e₀ + (2 / 3 : ℝ) • e₁ := by
  have s0 : scalene e₀ e₁ 0 = (0 : ℝ) • e₀ + (0 : ℝ) • e₁ := rfl
  have s1 : scalene e₀ e₁ 1 = (1 : ℝ) • e₀ + (0 : ℝ) • e₁ := rfl
  have s2 : scalene e₀ e₁ 2 = (0 : ℝ) • e₀ + (2 : ℝ) • e₁ := rfl
  rw [integral_vertexLaw, s0, s1, s2]
  module

 
theorem featureVariance_scalene (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1) (h₀₁ : ⟪e₀, e₁⟫ = 0) :
    featureVariance vertexLaw (scalene e₀ e₁) = 10 / 9 := by
  have s0 : scalene e₀ e₁ 0 = (0 : ℝ) • e₀ + (0 : ℝ) • e₁ := rfl
  have s1 : scalene e₀ e₁ 1 = (1 : ℝ) • e₀ + (0 : ℝ) • e₁ := rfl
  have s2 : scalene e₀ e₁ 2 = (0 : ℝ) • e₀ + (2 : ℝ) • e₁ := rfl
  rw [featureVariance_eq (memLp_vertex _ _), integral_vertexLaw, integral_scalene, s0, s1, s2,
    show ((0 : ℝ) • e₀ + (0 : ℝ) • e₁) - ((1 / 3 : ℝ) • e₀ + (2 / 3 : ℝ) • e₁) =
      (-1 / 3 : ℝ) • e₀ + (-2 / 3 : ℝ) • e₁ by module,
    show ((1 : ℝ) • e₀ + (0 : ℝ) • e₁) - ((1 / 3 : ℝ) • e₀ + (2 / 3 : ℝ) • e₁) =
      (2 / 3 : ℝ) • e₀ + (-2 / 3 : ℝ) • e₁ by module,
    show ((0 : ℝ) • e₀ + (2 : ℝ) • e₁) - ((1 / 3 : ℝ) • e₀ + (2 / 3 : ℝ) • e₁) =
      (-1 / 3 : ℝ) • e₀ + (4 / 3 : ℝ) • e₁ by module,
    norm_pair_sq h₀ h₁ h₀₁, norm_pair_sq h₀ h₁ h₀₁, norm_pair_sq h₀ h₁ h₀₁]
  norm_num

variable {a : ℝ} {n : ℕ}





theorem scalene_lower_edge (ha : 0 < a) (hn : 1 ≤ n) (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1)
    (h₀₁ : ⟪e₀, e₁⟫ = 0) (R : HarmonicRule (Fin 3) a) (x : Fin n → Fin 3)
    (hq : R.opinion n x = vertexLaw)
    (hW :
      let q := R.opinion n x
      let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, scalene e₀ e₁ z ∂q)
      let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature (scalene e₀ e₁) n x)
      let L' := (stickLaw (a + n) (by positivity) q).map
        (F ∘ fun p : ProbabilityMeasure (Fin 3) ↦ ∫ y, scalene e₀ e₁ y ∂(p : Measure (Fin 3)))
      let W := Real.sqrt (quadraticTransportSq L L').toReal
      W ^ 2 = R.featureLoss (scalene e₀ e₁) n x) :
    R.featureLoss (scalene e₀ e₁) n x = 0 ∨ R.featureLoss (scalene e₀ e₁) n x =
      n / (a + n + 1) * featureVariance (R.opinion n x) (scalene e₀ e₁) := by
  have hΦ : StronglyMeasurable (scalene e₀ e₁) := (measurable_of_finite _).stronglyMeasurable
  have hi : MemLp (scalene e₀ e₁) 2 (R.opinion n x) := by
    rw [hq]
    exact memLp_vertex _ _
  have s0 : scalene e₀ e₁ 0 = (0 : ℝ) • e₀ + (0 : ℝ) • e₁ := rfl
  have s1 : scalene e₀ e₁ 1 = (1 : ℝ) • e₀ + (0 : ℝ) • e₁ := rfl
  have s2 : scalene e₀ e₁ 2 = (0 : ℝ) • e₀ + (2 : ℝ) • e₁ := rfl
  have hmean : ∫ j, scalene e₀ e₁ j ∂vertexLaw = (1 / 3 : ℝ) • e₀ + (2 / 3 : ℝ) • e₁ :=
    integral_scalene
  obtain ⟨K, hK, hreg, hloss⟩ :=
    exists_regression_projection_of_equality_of_memLp R ha n hn x hΦ hi hW
  rw [hq] at hreg hloss
  rcases vertex_cases (scalene e₀ e₁) K hreg with h | h | h | h | h
  · left
    rw [hloss]
    simp only [Submodule.starProjection_orthogonal_apply_eq_zero (h _), norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero, mul_zero]
  · right
    rw [hloss, featureVariance_eq hi, hq]
    simp only [Submodule.starProjection_eq_self_iff.2 (h _)]
  · exfalso
    rw [hmean, s0, s1, s2,
      show ((0 : ℝ) • e₀ + (0 : ℝ) • e₁) - ((1 : ℝ) • e₀ + (0 : ℝ) • e₁) =
        (-1 : ℝ) • e₀ + (0 : ℝ) • e₁ by module,
      show ((0 : ℝ) • e₀ + (2 : ℝ) • e₁) - ((1 / 3 : ℝ) • e₀ + (2 / 3 : ℝ) • e₁) =
        (-1 / 3 : ℝ) • e₀ + (4 / 3 : ℝ) • e₁ by module, inner_pair_pair h₀ h₁ h₀₁] at h
    norm_num at h
  · exfalso
    rw [hmean, s0, s1, s2,
      show ((0 : ℝ) • e₀ + (0 : ℝ) • e₁) - ((0 : ℝ) • e₀ + (2 : ℝ) • e₁) =
        (0 : ℝ) • e₀ + (-2 : ℝ) • e₁ by module,
      show ((1 : ℝ) • e₀ + (0 : ℝ) • e₁) - ((1 / 3 : ℝ) • e₀ + (2 / 3 : ℝ) • e₁) =
        (2 / 3 : ℝ) • e₀ + (-2 / 3 : ℝ) • e₁ by module, inner_pair_pair h₀ h₁ h₀₁] at h
    norm_num at h
  · exfalso
    rw [hmean, s0, s1, s2,
      show ((1 : ℝ) • e₀ + (0 : ℝ) • e₁) - ((0 : ℝ) • e₀ + (2 : ℝ) • e₁) =
        (1 : ℝ) • e₀ + (-2 : ℝ) • e₁ by module,
      show ((0 : ℝ) • e₀ + (0 : ℝ) • e₁) - ((1 / 3 : ℝ) • e₀ + (2 / 3 : ℝ) • e₁) =
        (-1 / 3 : ℝ) • e₀ + (-2 / 3 : ℝ) • e₁ by module, inner_pair_pair h₀ h₁ h₀₁] at h
    norm_num at h






theorem isosceles_lower_edge (ha : 0 < a) (n : ℕ) (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1)
    (h₀₁ : ⟪e₀, e₁⟫ = 0) :
    ∃ R : HarmonicRule (Fin 3) a, ∀ x : Fin n → Fin 3, R.opinion n x = vertexLaw ∧
      (let q := R.opinion n x
       let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, isosceles e₀ e₁ z ∂q)
       let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature (isosceles e₀ e₁) n x)
       let L' := (stickLaw (a + n) (by positivity) q).map
         (F ∘ fun p : ProbabilityMeasure (Fin 3) ↦ ∫ y, isosceles e₀ e₁ y ∂(p : Measure (Fin 3)))
       let W := Real.sqrt (quadraticTransportSq L L').toReal
       W ^ 2 = R.featureLoss (isosceles e₀ e₁) n x) ∧
      featureVariance (R.opinion n x) (isosceles e₀ e₁) = 14 / 9 ∧
      R.featureLoss (isosceles e₀ e₁) n x =
        3 / 7 * (n / (a + n + 1) * featureVariance (R.opinion n x) (isosceles e₀ e₁)) := by
  have hΦ : StronglyMeasurable (isosceles e₀ e₁) := (measurable_of_finite _).stronglyMeasurable
  have i0 : isosceles e₀ e₁ 0 = (-1 : ℝ) • e₀ + (-2 / 3 : ℝ) • e₁ := rfl
  have i1 : isosceles e₀ e₁ 1 = (1 : ℝ) • e₀ + (-2 / 3 : ℝ) • e₁ := rfl
  have i2 : isosceles e₀ e₁ 2 = (0 : ℝ) • e₀ + (4 / 3 : ℝ) • e₁ := rfl
  have hmean : ∫ j, isosceles e₀ e₁ j ∂vertexLaw = 0 := by
    rw [integral_vertexLaw, i0, i1, i2]
    module
  have hP (s t : ℝ) : (ℝ ∙ e₁)ᗮ.starProjection (s • e₀ + t • e₁) = s • e₀ := by
    rw [Submodule.starProjection_orthogonal_val, starProjection_span_pair h₁ h₀₁,
      add_sub_cancel_right]
  have hnorm (s : ℝ) : ‖s • e₀‖ ^ 2 = s ^ 2 := by
    rw [norm_smul, h₀, mul_one, Real.norm_eq_abs, sq_abs]
  have hreg : vertexLaw[fun i ↦ isosceles e₀ e₁ i - ∫ j, isosceles e₀ e₁ j ∂vertexLaw |
      MeasurableSpace.comap (fun i ↦ (ℝ ∙ e₁).starProjection
        (isosceles e₀ e₁ i - ∫ j, isosceles e₀ e₁ j ∂vertexLaw)) inferInstance]
      =ᵐ[vertexLaw] fun i ↦ (ℝ ∙ e₁).starProjection
        (isosceles e₀ e₁ i - ∫ j, isosceles e₀ e₁ j ∂vertexLaw) := by
    refine vertex_condExp_eq ?_ ?_ ?_
    · rw [hmean, sub_zero, sub_zero, i0, i1, starProjection_span_pair h₁ h₀₁,
        starProjection_span_pair h₁ h₀₁]
    · rw [hmean, sub_zero, sub_zero, i0, i1, starProjection_span_pair h₁ h₀₁,
        starProjection_span_pair h₁ h₀₁]
      module
    · rw [hmean, sub_zero, i2, starProjection_span_pair h₁ h₀₁]
      module
  obtain ⟨R, hR⟩ := exists_rule_of_regression_projection (a := a) ha n hΦ
    (memLp_vertex _ _) (ℝ ∙ e₁) hreg
  refine ⟨R, fun x ↦ ?_⟩
  obtain ⟨hq, -, hW, hloss⟩ := hR x
  have hvar : featureVariance vertexLaw (isosceles e₀ e₁) = 14 / 9 := by
    rw [featureVariance_eq (memLp_vertex _ _), integral_vertexLaw, hmean]
    simp only [sub_zero]
    rw [i0, i1, i2, norm_pair_sq h₀ h₁ h₀₁, norm_pair_sq h₀ h₁ h₀₁, norm_pair_sq h₀ h₁ h₀₁]
    norm_num
  have hres : ∫ e, ‖(ℝ ∙ e₁)ᗮ.starProjection
      (isosceles e₀ e₁ e - ∫ z, isosceles e₀ e₁ z ∂vertexLaw)‖ ^ 2 ∂vertexLaw = 2 / 3 := by
    rw [integral_vertexLaw, hmean]
    simp only [sub_zero]
    rw [i0, i1, i2, hP, hP, hP, hnorm, hnorm, hnorm]
    norm_num
  refine ⟨hq, hW, by rw [hq, hvar], ?_⟩
  rw [hloss, hres, hq, hvar]
  ring

end CovarianceLoss.TransportRegion

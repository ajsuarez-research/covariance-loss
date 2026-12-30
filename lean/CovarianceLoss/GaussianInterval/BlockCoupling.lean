import CovarianceLoss.CellCoupling
import CovarianceLoss.GaussianInterval.BlockFill
import CovarianceLoss.GaussianInterval.CouplingGlue










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.HilbertCoupling
open scoped Topology NNReal ENNReal

section Oscillation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {b : ℝ≥0 → Ω → ℝ}



theorem tendsto_measure_modulus (hm : ∀ t, Measurable (b t)) (hc : ∀ ω, Continuous fun t => b t ω)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun K : ℕ => P {ω | ∃ s ≤ T, ∃ t ≤ T, dist s t ≤ 1 / (K + 1) ∧
      ε < |b s ω - b t ω|}) atTop (𝓝 0) := by
  have : CompactSpace (Set.Icc (0 : ℝ≥0) T) := isCompact_iff_compactSpace.1 isCompact_Icc
  have : Nonempty (Set.Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, zero_le⟩⟩
  let u : ℕ → Set.Icc (0 : ℝ≥0) T := TopologicalSpace.denseSeq _
  have hu : DenseRange u := TopologicalSpace.denseRange_denseSeq _
  let A : ℕ → Set Ω := fun K => ⋃ (i : ℕ) (j : ℕ) (_ : dist (u i) (u j) < 2 / (K + 1)),
    {ω | ε < |b (u i) ω - b (u j) ω|}
  have hA (K : ℕ) : MeasurableSet (A K) :=
    .iUnion fun i => .iUnion fun j => .iUnion fun _ =>
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp ((hm (u i)).sub (hm (u j))))
  have hpos (K : ℕ) : (0 : ℝ) < K + 1 := by positivity
  have hAa : Antitone A := by
    intro K L hKL ω hω
    simp only [A, Set.mem_iUnion] at hω ⊢
    obtain ⟨i, j, hij, h⟩ := hω
    refine ⟨i, j, hij.trans_le ?_, h⟩
    exact div_le_div_of_nonneg_left zero_le_two (hpos K) (by exact_mod_cast Nat.succ_le_succ hKL)
  have hAi : ⋂ K, A K = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
    have h0 : Continuous fun t : Set.Icc (0 : ℝ≥0) T => b t ω := (hc ω).comp continuous_subtypeVal
    obtain ⟨η, hη, h1⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous h0) ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / η)
    have h2 := Set.mem_iInter.1 hω K
    simp only [A, Set.mem_iUnion] at h2
    obtain ⟨i, j, hij, h⟩ := h2
    have h3 : 2 / ((K : ℝ) + 1) < η := by
      rw [div_lt_iff₀ (hpos K)]
      rw [div_lt_iff₀ hη] at hK
      nlinarith
    have h4 := h1 (hij.trans h3)
    rw [Real.dist_eq] at h4
    exact lt_asymm h h4
  have hAt := tendsto_measure_iInter_atTop (μ := P) (fun K => (hA K).nullMeasurableSet) hAa
    ⟨0, measure_ne_top P _⟩
  rw [hAi, measure_empty] at hAt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hAt (fun _ => zero_le)
    fun K => measure_mono ?_
  rintro ω ⟨s, hs, t, ht, hst, h⟩
  let U : Set (Set.Icc (0 : ℝ≥0) T × Set.Icc (0 : ℝ≥0) T) :=
    {p | dist p.1 p.2 < 2 / ((K : ℝ) + 1) ∧ ε < |b p.1 ω - b p.2 ω|}
  have hU : IsOpen U := by
    have h1 : Continuous fun p : Set.Icc (0 : ℝ≥0) T × Set.Icc (0 : ℝ≥0) T =>
        |b p.1 ω - b p.2 ω| :=
      (((hc ω).comp (continuous_subtypeVal.comp continuous_fst)).sub
        ((hc ω).comp (continuous_subtypeVal.comp continuous_snd))).abs
    exact (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).inter
      (isOpen_lt continuous_const h1)
  have hUn : U.Nonempty := by
    refine ⟨(⟨s, zero_le, hs⟩, ⟨t, zero_le, ht⟩), ?_, h⟩
    refine lt_of_le_of_lt (b := 1 / ((K : ℝ) + 1)) hst ?_
    exact div_lt_div_of_pos_right one_lt_two (hpos K)
  obtain ⟨⟨i, j⟩, hij⟩ := (hu.prodMap hu).exists_mem_open hU hUn
  simp only [A, Set.mem_iUnion]
  exact ⟨i, j, hij.1, hij.2⟩

end Oscillation

section Coupling

variable {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℕ (m n)} {D v : ∀ n, ℕ → Ω n → ℝ}
  {K : ℕ → ℕ} {δ : ℕ → ℝ} {T : ℝ} {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'}
  {B : ℝ≥0 → Ω' → ℝ}



theorem tendsto_integral_cexp_filled (h : ∀ n, DifferenceRow (μ n) (ℱ n) 1 (D n) (v n))
    (hδ0 : ∀ n, 0 ≤ δ n) (hδ : ∀ n, ∀ᵐ ω ∂(μ n), ∀ k, v n k ω ≤ δ n)
    (hδ1 : Tendsto δ atTop (𝓝 0)) (hT : ∀ n, ∀ᵐ ω ∂(μ n), clock (v n) (K n) ω ≤ T)
    (hβ : Tendsto (fun n => ∑ k ∈ range (K n), ∫ ω, |D n k ω| ^ 3 ∂(μ n)) atTop (𝓝 0))
    (hB : IsNormalizedBrownian B P) {η : ℝ≥0} (hη : 0 < η) {N : ℕ} (θ : Fin N → ℝ) :
    Tendsto (fun n => ∫ z, Complex.exp ((∑ j, θ j * filled η (δ n) (v n) (D n) (K n) N z j : ℝ) *
      Complex.I) ∂((μ n).prod (Measure.pi fun _ : Fin N => gaussianReal 0 1))) atTop
        (𝓝 (∫ ω, Complex.exp ((∑ j, θ j * gridIncrement B η N ω j : ℝ) * Complex.I) ∂P)) := by
  set C := Real.exp ((∑ j, |θ j|) ^ 2 * T / 2) * (4 * (∑ j, |θ j|) ^ 3 + (∑ j, |θ j|) ^ 4)
  have h1 : Tendsto (fun n => C * ∑ k ∈ range (K n), ∫ ω, |D n k ω| ^ 3 ∂(μ n)) atTop (𝓝 0) := by
    simpa using hβ.const_mul C
  have h2 : Tendsto (fun n => (Real.exp (-((∑ j, θ j ^ 2 * ((η : ℝ) + δ n)) / 2)) : ℂ)) atTop
      (𝓝 (Real.exp (-((∑ j, θ j ^ 2 * (η : ℝ)) / 2)) : ℂ)) := by
    have h3 : Continuous fun x : ℝ =>
        (Real.exp (-((∑ j, θ j ^ 2 * ((η : ℝ) + x)) / 2)) : ℂ) := by fun_prop
    have h4 := (h3.tendsto 0).comp hδ1
    simp only [add_zero] at h4
    exact h4
  rw [hB.integral_cexp_gridIncrement]
  have h3 := (squeeze_zero_norm (fun n => by
    have h4 := (h n).norm_integral_cexp_filled_sub_le (NNReal.coe_pos.2 hη) (hδ0 n) (hδ n) (hT n) θ
    rwa [← mul_assoc] at h4) h1).add h2
  rw [zero_add] at h3
  exact h3.congr fun n => sub_add_cancel _ _

variable [StandardBorelSpace Ω'] [Nonempty Ω']

 
theorem exists_block_couplings (h : ∀ n, DifferenceRow (μ n) (ℱ n) 1 (D n) (v n))
    (hδ0 : ∀ n, 0 ≤ δ n) (hδ : ∀ n, ∀ᵐ ω ∂(μ n), ∀ k, v n k ω ≤ δ n)
    (hδ1 : Tendsto δ atTop (𝓝 0)) (hT : ∀ n, ∀ᵐ ω ∂(μ n), clock (v n) (K n) ω ≤ T)
    (hβ : Tendsto (fun n => ∑ k ∈ range (K n), ∫ ω, |D n k ω| ^ 3 ∂(μ n)) atTop (𝓝 0))
    (hB : IsNormalizedBrownian B P) {η : ℝ≥0} (hη : 0 < η) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ π : ∀ n, Measure ((Ω n × (Fin N → ℝ)) × Ω'), (∀ n, IsProbabilityMeasure (π n)) ∧
      (∀ n, (π n).fst = (μ n).prod (Measure.pi fun _ : Fin N => gaussianReal 0 1)) ∧
      (∀ n, (π n).snd = P) ∧
      Tendsto (fun n => π n {z | ε < dist (filled η (δ n) (v n) (D n) (K n) N z.1)
        (gridIncrement B η N z.2)}) atTop (𝓝 0) := by
  have := hB.isProbabilityMeasure
  have hmY (n : ℕ) := (h n).measurable_filled (η : ℝ) (δ n) (K n) N
  have hmZ := hB.measurable_gridIncrement η N
  let ν : ∀ n, Measure (Ω n × (Fin N → ℝ)) := fun n =>
    (μ n).prod (Measure.pi fun _ : Fin N => gaussianReal 0 1)
  have hQ (n : ℕ) : IsProbabilityMeasure ((ν n).map (filled η (δ n) (v n) (D n) (K n) N)) :=
    (Measure.isProbabilityMeasure_map_iff (hmY n).aemeasurable).2 inferInstance
  have hR : IsProbabilityMeasure (P.map (gridIncrement B η N)) :=
    (Measure.isProbabilityMeasure_map_iff hmZ.aemeasurable).2 inferInstance
  have h1 : Tendsto (β := ProbabilityMeasure (Fin N → ℝ))
      (fun n => ⟨(ν n).map (filled η (δ n) (v n) (D n) (K n) N), hQ n⟩) atTop
        (𝓝 ⟨P.map (gridIncrement B η N), hR⟩) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun G => ?_
    simp only [ProbabilityMeasure.coe_mk]
    rw [integral_map hmZ.aemeasurable G.continuous.aestronglyMeasurable]
    refine (tendsto_integral_of_cexp (fun n => (hmY n).aemeasurable) hmZ.aemeasurable
      (tendsto_integral_cexp_filled h hδ0 hδ hδ1 hT hβ hB hη) G).congr fun n => ?_
    rw [integral_map (hmY n).aemeasurable G.continuous.aestronglyMeasurable]
  obtain ⟨γ, hγ, h2, h3, h4⟩ := exists_concentrated_couplings h1 hε
  choose π hπ h5 h6 h7 using fun n =>
    exists_lifted_coupling (ν n) P (hmY n) hmZ (γ n) (h2 n) (h3 n)
  refine ⟨π, hπ, h5, h6, h4.congr fun n => ?_⟩
  have hm2 : Measurable fun z : (Ω n × (Fin N → ℝ)) × Ω' =>
      (filled η (δ n) (v n) (D n) (K n) N z.1, gridIncrement B η N z.2) :=
    ((hmY n).comp measurable_fst).prodMk (hmZ.comp measurable_snd)
  have hs : MeasurableSet {z : (Fin N → ℝ) × (Fin N → ℝ) | ε < dist z.1 z.2} :=
    measurableSet_lt measurable_const (measurable_fst.dist measurable_snd)
  rw [← h7 n, Measure.map_apply hm2 hs]
  rfl

end Coupling

end CovarianceLoss.GaussianInterval

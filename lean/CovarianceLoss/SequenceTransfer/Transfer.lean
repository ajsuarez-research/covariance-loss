import CovarianceLoss.SequenceTransfer.ClassNorm
import CovarianceLoss.SequenceTransfer.DensityChange
import CovarianceLoss.SequenceTransfer.StableLimits























namespace CovarianceLoss.SequenceTransfer

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.FixedKernel CovarianceLoss.GaussianInterval CovarianceLoss.Interior
open scoped ENNReal Topology

universe u

 
theorem tendstoInMeasure_of_ae_abs_le {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} (h : ∀ n, ∀ᵐ ω ∂μ, |X n ω| ≤ Y n ω)
    (hY : TendstoInMeasure μ Y atTop fun _ => 0) : TendstoInMeasure μ X atTop fun _ => 0 := by
  rw [tendstoInMeasure_iff_norm] at hY ⊢
  refine fun ε hε => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hY ε hε)
    (fun _ => zero_le) fun n => measure_mono_ae ?_
  filter_upwards [h n] with ω h1 h2
  have h3 : ε ≤ ‖X n ω - 0‖ := h2
  rw [sub_zero, Real.norm_eq_abs] at h3
  change ε ≤ ‖Y n ω - 0‖
  rw [sub_zero, Real.norm_eq_abs]
  exact h3.trans (h1.trans (le_abs_self _))

variable {S : Type u} [MeasurableSpace S] {P Q : Measure (ℕ → S)} {D D₀ : Set (Set S)}
  {N : Kernel (ℕ → S) ℝ}

omit [MeasurableSpace S] in
 
theorem stableLimit_congr_ae {m₀ : MeasurableSpace S} {μ : Measure S} {K : Kernel S ℝ}
    {X Y : ℕ → S → ℝ} (h : ∀ n, X n =ᵐ[μ] Y n) (hX : StableLimit μ X K) : StableLimit μ Y K :=
  fun Z hZ C hC φ => (hX Z hZ C hC φ).congr fun n =>
    integral_congr_ae ((h n).mono fun ω hω => by beta_reduce; rw [hω])

 
noncomputable def errorNorm (D : Set (Set S)) (n : ℕ) (ω : ℕ → S) : ℝ :=
  classNorm D fun B => samplingError B n ω



noncomputable def meanErrorNorm (Q : Measure (ℕ → S)) (D : Set (Set S)) (n : ℕ) (ω : ℕ → S) : ℝ :=
  classNorm D fun B => (Q[samplingError B n | prefixFiltration S n]) ω

 
noncomputable def predictiveError (a : ∀ n, Kernel (Fin n → S) S) (D : Set (Set S)) (n : ℕ)
    (ω : ℕ → S) : ℝ :=
  √n * classNorm D fun B =>
    (empiricalLaw (samplePrefix n ω)).real B - (a n (samplePrefix n ω)).real B

theorem measurable_errorNorm (hD : Determines D₀ D) (n : ℕ) :
    Measurable (errorNorm D₀ n : (ℕ → S) → ℝ) :=
  measurable_classNorm hD.countable fun B hB =>
    measurable_samplingError (hD.measurableSet B (hD.subset hB)) n

theorem measurable_meanErrorNorm (Q : Measure (ℕ → S)) (hD : D₀.Countable) (n : ℕ) :
    Measurable (meanErrorNorm Q D₀ n) :=
  measurable_classNorm hD fun _ _ =>
    (stronglyMeasurable_condExp.mono ((prefixFiltration S).le n)).measurable

theorem measurable_predictiveError (hD : Determines D₀ D) (a : ∀ n, Kernel (Fin n → S) S)
    [∀ n, IsMarkovKernel (a n)] (n : ℕ) : Measurable (predictiveError a D n) := by
  have h1 : predictiveError a D n = fun ω => classNorm D₀ fun B =>
      √n * (frequency B n ω - (a n (samplePrefix n ω)).real B) :=
    funext fun ω => sqrt_mul_classNorm_eq hD (a n) ω
  rw [h1]
  refine measurable_classNorm hD.countable fun B hB => ?_
  have hB' := hD.measurableSet B (hD.subset hB)
  exact ((measurable_frequency hB' n).sub
    (((a n).measurable_coe hB').ennreal_toReal.comp (measurable_samplePrefix n))).const_mul _

omit [MeasurableSpace S] in
theorem errorNorm_nonneg (n : ℕ) (ω : ℕ → S) : 0 ≤ errorNorm D n ω := classNorm_nonneg _ _

omit [MeasurableSpace S] in
theorem errorNorm_le (n : ℕ) (ω : ℕ → S) : errorNorm D n ω ≤ √n :=
  classNorm_le (Real.sqrt_nonneg _) fun _ _ => abs_samplingError_le n ω

omit [MeasurableSpace S] in
theorem abs_samplingError_le_errorNorm {B : Set S} (hB : B ∈ D) (n : ℕ) (ω : ℕ → S) :
    |samplingError B n ω| ≤ errorNorm D n ω :=
  abs_le_classNorm (g := fun B => samplingError B n ω) (fun _ _ => abs_samplingError_le n ω) hB

omit [MeasurableSpace S] in
theorem errorNorm_mono (hD : D₀ ⊆ D) (n : ℕ) (ω : ℕ → S) : errorNorm D₀ n ω ≤ errorNorm D n ω :=
  classNorm_mono hD fun _ _ => abs_samplingError_le n ω



theorem uniformIntegrable_errorNorm_of_subset (hD : Determines D₀ D)
    (h : UniformIntegrable (errorNorm D) 1 P) : UniformIntegrable (errorNorm D₀) 1 P := by
  have h1 (n : ℕ) : ∀ᵐ ω ∂P, ‖errorNorm D₀ n ω‖ₑ ≤ ‖errorNorm D n ω‖ₑ := ae_of_all _ fun ω => by
    refine eNorm_le_iff_norm_le.2 ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (errorNorm_nonneg _ _),
      abs_of_nonneg (errorNorm_nonneg _ _)]
    exact errorNorm_mono hD.subset n ω
  have h2 (n : ℕ) : AEStronglyMeasurable (errorNorm D₀ n) P :=
    (measurable_errorNorm hD n).aestronglyMeasurable
  exact ⟨h.unifIntegrable.ae_mono h2 h1,
    (iSup_mono fun n => eLpNorm_mono_eNorm_ae (h2 n) (h1 n)).trans_lt h.iSup_eLpNorm_lt⟩

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {a : ∀ n, Kernel (Fin n → S) S}
  [∀ n, IsMarkovKernel (a n)]

 
theorem predictiveError_ae_eq (hP : IsCid P) (hD : Determines D₀ D)
    (ha : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (a n) P) (n : ℕ) :
    predictiveError a D n =ᵐ[P] meanErrorNorm P D₀ n := by
  have := hD.countable.to_subtype
  have h1 : ∀ᵐ ω ∂P, ∀ B : D₀, (P[samplingError B.1 n | prefixFiltration S n]) ω =
      √n * (frequency B.1 n ω - (a n (samplePrefix n ω)).real B.1) := by
    refine ae_all_iff.2 fun B => ?_
    have hB := hD.measurableSet B (hD.subset B.2)
    filter_upwards [condExp_samplingError_of_isCid hP hB n, prediction_ae_eq (ha n) hB]
      with ω h2 h3
    rw [h2, h3]
  filter_upwards [h1] with ω hω
  rw [predictiveError, sqrt_mul_classNorm_eq hD]
  exact classNorm_congr fun B hB => (hω ⟨B, hB⟩).symm



theorem tendstoInMeasure_predictiveError_sub (hP : IsCid P) (hPQ : P ≪ Q) (hD : Determines D₀ D)
    (ha : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (a n) P)
    (hWP : UniformIntegrable (errorNorm D₀) 1 P) (hWQ : UniformIntegrable (errorNorm D₀) 1 Q) :
    TendstoInMeasure P (fun n ω => predictiveError a D n ω - meanErrorNorm Q D₀ n ω) atTop
      fun _ => 0 := by
  have hc := hD.countable.to_subtype
  rcases isEmpty_or_nonempty D₀ with he | he
  · have h1 (n : ℕ) : (fun ω => predictiveError a D n ω - meanErrorNorm Q D₀ n ω) =ᵐ[P]
        fun _ => 0 := by
      filter_upwards [predictiveError_ae_eq hP hD ha n] with ω hω
      rw [hω, meanErrorNorm, meanErrorNorm, classNorm, classNorm, Real.iSup_of_isEmpty,
        Real.iSup_of_isEmpty, sub_self]
    exact (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => tendsto_const_nhds)).congr_left fun n => (h1 n).symm
  have h1 := tendstoInMeasure_iSup_condExp_sub (𝒢 := prefixFiltration S)
    (Agreement.Probability.iSup_prefixFiltration S) hPQ
    (W := fun n (B : D₀) => samplingError B.1 n) (V := errorNorm D₀) (b := fun n => √n)
    (fun n B => measurable_samplingError (hD.measurableSet B (hD.subset B.2)) n)
    (measurable_errorNorm hD) (fun n B ω => abs_samplingError_le_errorNorm B.2 n ω)
    errorNorm_le hWP hWQ
  refine tendstoInMeasure_of_ae_abs_le (fun n => ?_) h1
  filter_upwards [predictiveError_ae_eq hP hD ha n,
    ae_abs_condExp_le_all (Q := P) (m := prefixFiltration S n)
      (W := fun B : D₀ => samplingError B.1 n) fun B ω => abs_samplingError_le n ω,
    hPQ.ae_le (ae_abs_condExp_le_all (Q := Q) (m := prefixFiltration S n)
      (W := fun B : D₀ => samplingError B.1 n) fun B ω => abs_samplingError_le n ω)] with ω h2 h3 h4
  rw [h2]
  exact abs_classNorm_sub_le (fun B hB => h3 ⟨B, hB⟩) fun B hB => h4 ⟨B, hB⟩





theorem stableLimit_predictiveError [IsMarkovKernel N] (hP : IsCid P) (hPQ : P ≪ Q)
    (hD : Determines D₀ D) (ha : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (a n) P)
    (hWP : UniformIntegrable (errorNorm D₀) 1 P) (hWQ : UniformIntegrable (errorNorm D₀) 1 Q)
    (hN : StableLimit Q (meanErrorNorm Q D₀) N) : StableLimit P (predictiveError a D) N :=
  stableLimit_of_tendstoInMeasure_sub (fun n => measurable_meanErrorNorm Q hD.countable n)
    (fun n => measurable_predictiveError hD a n)
    (stableLimit_of_absolutelyContinuous (fun n => measurable_meanErrorNorm Q hD.countable n) hN
      hPQ)
    (tendstoInMeasure_predictiveError_sub hP hPQ hD ha hWP hWQ)

 
theorem stableLimit_predictiveError_of_uniformIntegrable [IsMarkovKernel N] (hP : IsCid P)
    (hPQ : P ≪ Q) (hD : Determines D₀ D)
    (ha : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (a n) P)
    (hWP : UniformIntegrable (errorNorm D) 1 P) (hWQ : UniformIntegrable (errorNorm D) 1 Q)
    (hN : StableLimit Q (meanErrorNorm Q D₀) N) : StableLimit P (predictiveError a D) N :=
  stableLimit_predictiveError hP hPQ hD ha (uniformIntegrable_errorNorm_of_subset hD hWP)
    (uniformIntegrable_errorNorm_of_subset hD hWQ) hN




theorem stableLimit_predictiveError_of_isCid [IsMarkovKernel N] {a' : ∀ n, Kernel (Fin n → S) S}
    [∀ n, IsMarkovKernel (a' n)] (hP : IsCid P) (hQ : IsCid Q) (hPQ : P ≪ Q)
    (hD : Determines D₀ D) (ha : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (a n) P)
    (ha' : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (a' n) Q)
    (hWP : UniformIntegrable (errorNorm D₀) 1 P) (hWQ : UniformIntegrable (errorNorm D₀) 1 Q)
    (hN : StableLimit Q (predictiveError a' D) N) : StableLimit P (predictiveError a D) N :=
  stableLimit_predictiveError hP hPQ hD ha hWP hWQ
    (stableLimit_congr_ae (fun n => predictiveError_ae_eq hQ hD ha' n) hN)



theorem tendstoInMeasure_predictiveError (hP : IsCid P) (hPQ : P ≪ Q) (hD : Determines D₀ D)
    (ha : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (a n) P)
    (hWP : UniformIntegrable (errorNorm D₀) 1 P) (hWQ : UniformIntegrable (errorNorm D₀) 1 Q)
    (hN : TendstoInMeasure Q (meanErrorNorm Q D₀) atTop fun _ => 0) :
    TendstoInMeasure P (predictiveError a D) atTop fun _ => 0 :=
  (stableLimit_dirac_zero_iff fun n => measurable_predictiveError hD a n).1
    (stableLimit_predictiveError hP hPQ hD ha hWP hWQ
      ((stableLimit_dirac_zero_iff fun n => measurable_meanErrorNorm Q hD.countable n).2 hN))

end CovarianceLoss.SequenceTransfer

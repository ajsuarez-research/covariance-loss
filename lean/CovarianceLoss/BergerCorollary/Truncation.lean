import CovarianceLoss.Intervention.Recursion
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner


















namespace CovarianceLoss.BergerCorollary

open MeasureTheory Filter Finset
open scoped Topology ENNReal RealInnerProductSpace

section CondMean

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} {f g : Ω → ℝ} {B : Set Ω}

 
theorem condLExp_indicator [IsFiniteMeasure μ] (hm : m ≤ m₀) (hB : MeasurableSet[m] B)
    (X : Ω → ℝ≥0∞) : μ⁻[B.indicator X | m] =ᵐ[μ] B.indicator (μ⁻[X | m]) := by
  refine (ae_eq_condLExp hm μ _ ((measurable_condLExp m μ X).indicator hB) fun s hs => ?_).symm
  rw [setLIntegral_indicator (hm _ hB), setLIntegral_indicator (hm _ hB),
    setLIntegral_condLExp hm μ X (hB.inter hs)]

 
noncomputable def condMean (μ : Measure Ω) (m : MeasurableSpace Ω) (f : Ω → ℝ) (ω : Ω) : ℝ :=
  (μ⁻[fun ω => ENNReal.ofReal (f ω) | m] ω).toReal

 
def CondFinite (μ : Measure Ω) (m : MeasurableSpace Ω) (f : Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂μ, μ⁻[fun ω => ENNReal.ofReal (f ω) | m] ω ≠ ∞

theorem condMean_nonneg (f : Ω → ℝ) (ω : Ω) : 0 ≤ condMean μ m f ω := ENNReal.toReal_nonneg

theorem stronglyMeasurable_condMean (f : Ω → ℝ) : StronglyMeasurable[m] (condMean μ m f) :=
  (measurable_condLExp m μ _).ennreal_toReal.stronglyMeasurable

theorem CondFinite.mono (hg : CondFinite μ m g) (h : ∀ ω, f ω ≤ g ω) : CondFinite μ m f := by
  filter_upwards [hg, condLExp_mono (P := μ) (mΩ := m)
    (ae_of_all μ fun ω => ENNReal.ofReal_le_ofReal (h ω))] with ω h1 h2
  exact ne_top_of_le_ne_top h1 h2

theorem condMean_mono (hg : CondFinite μ m g) (h : ∀ ω, f ω ≤ g ω) :
    condMean μ m f ≤ᵐ[μ] condMean μ m g := by
  filter_upwards [hg, condLExp_mono (P := μ) (mΩ := m)
    (ae_of_all μ fun ω => ENNReal.ofReal_le_ofReal (h ω))] with ω h1 h2
  exact ENNReal.toReal_mono h1 h2

theorem condMean_const_mul {c : ℝ} (hc : 0 ≤ c) (f : Ω → ℝ) :
    condMean μ m (fun ω => c * f ω) =ᵐ[μ] fun ω => c * condMean μ m f ω := by
  have e : (fun ω => ENNReal.ofReal (c * f ω)) =
      ENNReal.ofReal c • fun ω => ENNReal.ofReal (f ω) := by
    funext ω
    rw [ENNReal.ofReal_mul hc, Pi.smul_apply, smul_eq_mul]
  filter_upwards [condLExp_smul' (P := μ) (mΩ := m) (fun ω => ENNReal.ofReal (f ω))
    (ENNReal.ofReal_ne_top (r := c))] with ω hω
  rw [condMean, e, hω, Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc,
    condMean]

theorem CondFinite.const_mul {c : ℝ} (hc : 0 ≤ c) (hf : CondFinite μ m f) :
    CondFinite μ m fun ω => c * f ω := by
  have e : (fun ω => ENNReal.ofReal (c * f ω)) =
      ENNReal.ofReal c • fun ω => ENNReal.ofReal (f ω) := by
    funext ω
    rw [ENNReal.ofReal_mul hc, Pi.smul_apply, smul_eq_mul]
  filter_upwards [hf, condLExp_smul' (P := μ) (mΩ := m) (fun ω => ENNReal.ofReal (f ω))
    (ENNReal.ofReal_ne_top (r := c))] with ω h1 h2
  rw [e, h2, Pi.smul_apply, smul_eq_mul]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1

 
theorem condMean_eq_condExp (hf : Integrable f μ) (h0 : ∀ ω, 0 ≤ f ω) :
    condMean μ m f =ᵐ[μ] μ[f | m] := by
  have h1 : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ h0)]
    exact ENNReal.ofReal_ne_top
  have h2 := toReal_condLExp m hf.1.aemeasurable.ennreal_ofReal h1
  simp only [ENNReal.toReal_ofReal (h0 _)] at h2
  exact h2

variable [IsFiniteMeasure μ]

theorem condMean_indicator (hm : m ≤ m₀) (hB : MeasurableSet[m] B) (f : Ω → ℝ) :
    condMean μ m (B.indicator f) =ᵐ[μ] B.indicator (condMean μ m f) := by
  have e : (fun ω => ENNReal.ofReal (B.indicator f ω)) =
      B.indicator fun ω => ENNReal.ofReal (f ω) := by
    funext ω
    by_cases hω : ω ∈ B <;> simp [hω]
  filter_upwards [condLExp_indicator (μ := μ) hm hB fun ω => ENNReal.ofReal (f ω)] with ω h1
  rw [condMean, e, h1]
  by_cases hω : ω ∈ B <;> simp [hω, condMean]



theorem integrable_indicator_of_condMean_le (hm : m ≤ m₀) (hf : AEStronglyMeasurable f μ)
    (h0 : ∀ ω, 0 ≤ f ω) (hfin : CondFinite μ m f) (hB : MeasurableSet[m] B) {K : ℝ}
    (hK : ∀ᵐ ω ∂μ, ω ∈ B → condMean μ m f ω ≤ K) : Integrable (B.indicator f) μ := by
  rw [integrable_indicator_iff (hm _ hB)]
  refine ⟨hf.restrict, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0), ← setLIntegral_condLExp hm μ _ hB]
  have h1 : ∫⁻ ω in B, μ⁻[fun ω => ENNReal.ofReal (f ω) | m] ω ∂μ ≤
      ∫⁻ _ in B, ENNReal.ofReal K ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae hfin, ae_restrict_of_ae hK, ae_restrict_mem (hm _ hB)]
      with ω h2 h3 h4
    rw [← ENNReal.ofReal_toReal h2]
    exact ENNReal.ofReal_le_ofReal (h3 h4)
  refine h1.trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem condExp_indicator_eq (hm : m ≤ m₀) (hf : AEStronglyMeasurable f μ)
    (h0 : ∀ ω, 0 ≤ f ω) (hfin : CondFinite μ m f) (hB : MeasurableSet[m] B) {K : ℝ}
    (hK : ∀ᵐ ω ∂μ, ω ∈ B → condMean μ m f ω ≤ K) :
    μ[B.indicator f | m] =ᵐ[μ] B.indicator (condMean μ m f) :=
  (condMean_eq_condExp (integrable_indicator_of_condMean_le hm hf h0 hfin hB hK)
    fun ω => Set.indicator_nonneg (fun ω _ => h0 ω) ω).symm.trans (condMean_indicator hm hB f)

theorem integral_indicator_eq (hm : m ≤ m₀) (hf : AEStronglyMeasurable f μ)
    (h0 : ∀ ω, 0 ≤ f ω) (hfin : CondFinite μ m f) (hB : MeasurableSet[m] B) {K : ℝ}
    (hK : ∀ᵐ ω ∂μ, ω ∈ B → condMean μ m f ω ≤ K) :
    ∫ ω, B.indicator f ω ∂μ = ∫ ω, B.indicator (condMean μ m f) ω ∂μ := by
  rw [← integral_condExp hm, integral_congr_ae (condExp_indicator_eq hm hf h0 hfin hB hK)]

end CondMean

section Levels

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {ℱ : Filtration ℕ m₀} {s : ℕ → Ω → ℝ} {g : ℕ → ℝ}

 
def levelSet (s : ℕ → Ω → ℝ) (g : ℕ → ℝ) (k : ℕ) : Set Ω :=
  {ω | ∀ j ≤ k, ∑ i ∈ range (j + 1), s i ω ≤ g j}

omit m₀ in
theorem levelSet_antitone (s : ℕ → Ω → ℝ) (g : ℕ → ℝ) : Antitone (levelSet s g) :=
  fun _ _ h _ hω j hj => hω j (hj.trans h)

theorem measurableSet_levelSet (hs : ∀ i, StronglyMeasurable[ℱ i] (s i)) (g : ℕ → ℝ) (k : ℕ) :
    MeasurableSet[ℱ k] (levelSet s g k) := by
  have h : levelSet s g k = ⋂ j ∈ range (k + 1), {ω | ∑ i ∈ range (j + 1), s i ω ≤ g j} := by
    ext ω
    simp [levelSet]
  rw [h]
  refine Finset.measurableSet_biInter _ fun j hj => ?_
  refine measurableSet_le ?_ measurable_const
  refine Finset.measurable_fun_sum _ fun i hi => ?_
  have h1 := mem_range.1 hj
  have h2 := mem_range.1 hi
  exact (hs i).measurable.mono (ℱ.mono (by omega)) le_rfl

omit m₀ in
theorem le_level (h0 : ∀ i ω, 0 ≤ s i ω) {k : ℕ} {ω : Ω} (hω : ω ∈ levelSet s g k) :
    s k ω ≤ g k := by
  refine le_trans ?_ (hω k le_rfl)
  rw [sum_range_succ]
  exact le_add_of_nonneg_left (sum_nonneg fun i _ => h0 i ω)

omit m₀ in
 
theorem sum_indicator_levelSet_le {n : ℕ} {G : ℝ} (hG : 0 ≤ G) (hg : ∀ j < n, g j ≤ G) (ω : Ω) :
    ∑ k ∈ range n, (levelSet s g k).indicator (s k) ω ≤ G := by
  induction n with
  | zero => simpa using hG
  | succ n ih =>
    by_cases hω : ω ∈ levelSet s g n
    · have h1 : ∑ k ∈ range (n + 1), (levelSet s g k).indicator (s k) ω =
          ∑ k ∈ range (n + 1), s k ω :=
        sum_congr rfl fun k hk => Set.indicator_of_mem
          (levelSet_antitone s g (Nat.lt_succ_iff.1 (mem_range.1 hk)) hω) _
      rw [h1]
      exact (hω n le_rfl).trans (hg n n.lt_succ_self)
    · rw [sum_range_succ, Set.indicator_of_notMem hω, add_zero]
      exact ih fun j hj => hg j (hj.trans n.lt_succ_self)

end Levels

section Noise

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {ℱ : Filtration ℕ m₀} {V : ℕ → Ω → H}




structure LocalDifferences (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (V : ℕ → Ω → H) : Prop where
  adapted : ∀ i, StronglyMeasurable[ℱ (i + 1)] (V (i + 1))
  finite : ∀ i, CondFinite μ (ℱ i) fun ω => ‖V (i + 1) ω‖ ^ 2
  centred : ∀ i A, MeasurableSet[ℱ i] A → IntegrableOn (V (i + 1)) A μ →
    ∫ ω in A, V (i + 1) ω ∂μ = 0

 
noncomputable def condSq (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (V : ℕ → Ω → H) (i : ℕ) : Ω → ℝ :=
  condMean μ (ℱ i) fun ω => ‖V (i + 1) ω‖ ^ 2

 
noncomputable def cutNoise (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (V : ℕ → Ω → H) (g : ℕ → ℝ)
    (k : ℕ) : Ω → H :=
  (levelSet (condSq μ ℱ V) g k).indicator (V (k + 1))

omit [InnerProductSpace ℝ H] in
theorem condSq_nonneg (i : ℕ) (ω : Ω) : 0 ≤ condSq μ ℱ V i ω := condMean_nonneg _ _

omit [InnerProductSpace ℝ H] in
theorem stronglyMeasurable_condSq (i : ℕ) : StronglyMeasurable[ℱ i] (condSq μ ℱ V i) :=
  stronglyMeasurable_condMean _

omit [InnerProductSpace ℝ H] in
theorem measurableSet_level (g : ℕ → ℝ) (k : ℕ) :
    MeasurableSet[ℱ k] (levelSet (condSq μ ℱ V) g k) :=
  measurableSet_levelSet stronglyMeasurable_condSq g k

omit [InnerProductSpace ℝ H] in
theorem cutNoise_of_mem {g : ℕ → ℝ} {k n : ℕ} {ω : Ω} (hω : ω ∈ levelSet (condSq μ ℱ V) g n)
    (hk : k ≤ n) : cutNoise μ ℱ V g k ω = V (k + 1) ω :=
  Set.indicator_of_mem (levelSet_antitone _ _ hk hω) _

namespace LocalDifferences

variable [IsFiniteMeasure μ] {g : ℕ → ℝ} {C : ℝ} {φ : Ω → ℝ}

omit [IsFiniteMeasure μ] in
theorem stronglyMeasurable (h : LocalDifferences μ ℱ V) (i : ℕ) :
    StronglyMeasurable (V (i + 1)) := (h.adapted i).mono (ℱ.le _)

omit [IsFiniteMeasure μ] in
theorem adapted_cutNoise (h : LocalDifferences μ ℱ V) (g : ℕ → ℝ) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)] (cutNoise μ ℱ V g k) :=
  (h.adapted k).indicator (ℱ.mono k.le_succ _ (measurableSet_level g k))

omit [IsFiniteMeasure μ] in
theorem condMean_le (h : LocalDifferences μ ℱ V) {i : ℕ} (hC : 0 ≤ C)
    (hφ : ∀ ω, φ ω ≤ C * ‖V (i + 1) ω‖ ^ 2) :
    CondFinite μ (ℱ i) φ ∧ ∀ᵐ ω ∂μ, condMean μ (ℱ i) φ ω ≤ C * condSq μ ℱ V i ω := by
  have h1 := (h.finite i).const_mul hC
  refine ⟨h1.mono hφ, ?_⟩
  filter_upwards [condMean_mono h1 hφ, condMean_const_mul (μ := μ) (m := ℱ i) hC
    fun ω => ‖V (i + 1) ω‖ ^ 2] with ω h2 h3
  exact h2.trans h3.le

omit [IsFiniteMeasure μ] in
theorem condMean_le_level (h : LocalDifferences μ ℱ V) {i : ℕ} (hC : 0 ≤ C)
    (hφ : ∀ ω, φ ω ≤ C * ‖V (i + 1) ω‖ ^ 2) :
    ∀ᵐ ω ∂μ, ω ∈ levelSet (condSq μ ℱ V) g i → condMean μ (ℱ i) φ ω ≤ C * g i := by
  filter_upwards [(h.condMean_le hC hφ).2] with ω h1 h2
  exact h1.trans (mul_le_mul_of_nonneg_left (le_level condSq_nonneg h2) hC)

 
theorem integrable_cut (h : LocalDifferences μ ℱ V) {i : ℕ} (hC : 0 ≤ C)
    (hm : AEStronglyMeasurable φ μ) (h0 : ∀ ω, 0 ≤ φ ω)
    (hφ : ∀ ω, φ ω ≤ C * ‖V (i + 1) ω‖ ^ 2) (g : ℕ → ℝ) :
    Integrable ((levelSet (condSq μ ℱ V) g i).indicator φ) μ :=
  integrable_indicator_of_condMean_le (ℱ.le i) hm h0 (h.condMean_le hC hφ).1
    (measurableSet_level g i) (h.condMean_le_level hC hφ)

 
theorem condExp_cut (h : LocalDifferences μ ℱ V) {i : ℕ} (hC : 0 ≤ C)
    (hm : AEStronglyMeasurable φ μ) (h0 : ∀ ω, 0 ≤ φ ω)
    (hφ : ∀ ω, φ ω ≤ C * ‖V (i + 1) ω‖ ^ 2) (g : ℕ → ℝ) :
    μ[(levelSet (condSq μ ℱ V) g i).indicator φ | ℱ i] =ᵐ[μ]
      (levelSet (condSq μ ℱ V) g i).indicator (condMean μ (ℱ i) φ) :=
  condExp_indicator_eq (ℱ.le i) hm h0 (h.condMean_le hC hφ).1
    (measurableSet_level g i) (h.condMean_le_level hC hφ)

theorem integral_cut (h : LocalDifferences μ ℱ V) {i : ℕ} (hC : 0 ≤ C)
    (hm : AEStronglyMeasurable φ μ) (h0 : ∀ ω, 0 ≤ φ ω)
    (hφ : ∀ ω, φ ω ≤ C * ‖V (i + 1) ω‖ ^ 2) (g : ℕ → ℝ) :
    ∫ ω, (levelSet (condSq μ ℱ V) g i).indicator φ ω ∂μ =
      ∫ ω, (levelSet (condSq μ ℱ V) g i).indicator (condMean μ (ℱ i) φ) ω ∂μ :=
  integral_indicator_eq (ℱ.le i) hm h0 (h.condMean_le hC hφ).1
    (measurableSet_level g i) (h.condMean_le_level hC hφ)

omit [InnerProductSpace ℝ H] [IsFiniteMeasure μ] in
theorem norm_cutNoise_sq (g : ℕ → ℝ) (k : ℕ) (ω : Ω) :
    ‖cutNoise μ ℱ V g k ω‖ ^ 2 =
      (levelSet (condSq μ ℱ V) g k).indicator (fun ω => ‖V (k + 1) ω‖ ^ 2) ω := by
  by_cases hω : ω ∈ levelSet (condSq μ ℱ V) g k <;> simp [cutNoise, hω]

theorem memLp_cutNoise (h : LocalDifferences μ ℱ V) (g : ℕ → ℝ) (k : ℕ) :
    MemLp (cutNoise μ ℱ V g k) 2 μ := by
  refine (memLp_two_iff_integrable_sq_norm
    ((h.adapted_cutNoise g k).mono (ℱ.le _)).aestronglyMeasurable).2 ?_
  simp only [norm_cutNoise_sq]
  exact h.integrable_cut zero_le_one ((h.stronglyMeasurable k).norm.pow 2).aestronglyMeasurable
    (fun ω => sq_nonneg _) (fun ω => (one_mul _).ge) g

 
theorem integral_norm_cutNoise_sq (h : LocalDifferences μ ℱ V) (g : ℕ → ℝ) (k : ℕ) :
    ∫ ω, ‖cutNoise μ ℱ V g k ω‖ ^ 2 ∂μ =
      ∫ ω, (levelSet (condSq μ ℱ V) g k).indicator (condSq μ ℱ V k) ω ∂μ := by
  simp only [norm_cutNoise_sq]
  exact h.integral_cut zero_le_one ((h.stronglyMeasurable k).norm.pow 2).aestronglyMeasurable
    (fun ω => sq_nonneg _) (fun ω => (one_mul _).ge) g

theorem integrable_indicator_condSq (h : LocalDifferences μ ℱ V) (g : ℕ → ℝ) (k : ℕ) :
    Integrable ((levelSet (condSq μ ℱ V) g k).indicator (condSq μ ℱ V k)) μ := by
  refine (integrable_condExp (m := ℱ k)).congr (h.condExp_cut (φ := fun ω => ‖V (k + 1) ω‖ ^ 2)
    zero_le_one ((h.stronglyMeasurable k).norm.pow 2).aestronglyMeasurable (fun ω => sq_nonneg _)
    (fun ω => (one_mul _).ge) g)

 
theorem condExp_cutNoise [CompleteSpace H] (h : LocalDifferences μ ℱ V) (g : ℕ → ℝ) (k : ℕ) :
    μ[cutNoise μ ℱ V g k | ℱ k] =ᵐ[μ] 0 := by
  have hi : Integrable (cutNoise μ ℱ V g k) μ := (h.memLp_cutNoise g k).integrable one_le_two
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) hi
    (fun s _ _ => (integrable_zero _ _ _).integrableOn) (fun A hA _ => ?_)
    aestronglyMeasurable_zero).symm
  have hB := (ℱ.le k _ (measurableSet_level (μ := μ) (V := V) (ℱ := ℱ) g k))
  rw [cutNoise, setIntegral_indicator hB]
  have h1 : IntegrableOn (V (k + 1)) (A ∩ levelSet (condSq μ ℱ V) g k) μ :=
    ((integrable_indicator_iff hB).1 hi).mono_set Set.inter_subset_right
  rw [h.centred k _ (hA.inter (measurableSet_level g k)) h1]
  simp

 
theorem sum_integral_norm_cutNoise_sq_le [IsProbabilityMeasure μ] (h : LocalDifferences μ ℱ V)
    {n : ℕ} {G : ℝ} (hG : 0 ≤ G) (hg : ∀ j < n, g j ≤ G) :
    ∑ k ∈ range n, ∫ ω, ‖cutNoise μ ℱ V g k ω‖ ^ 2 ∂μ ≤ G := by
  simp only [h.integral_norm_cutNoise_sq]
  rw [← integral_finsetSum _ fun k _ => h.integrable_indicator_condSq g k]
  refine (integral_mono (integrable_finsetSum _ fun k _ => h.integrable_indicator_condSq g k)
    (integrable_const G) fun ω => sum_indicator_levelSet_le hG hg ω).trans (by simp)

end LocalDifferences

 
theorem integral_norm_sum_sq_le [IsFiniteMeasure μ] [CompleteSpace H] {D : ℕ → Ω → H}
    (hD : ∀ k, MemLp (D k) 2 μ) (had : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k))
    (h0 : ∀ k, μ[D k | ℱ k] =ᵐ[μ] 0) (A : ℕ → H →L[ℝ] H) (n : ℕ) :
    ∫ ω, ‖∑ k ∈ range n, A k (D k ω)‖ ^ 2 ∂μ ≤
      ∑ k ∈ range n, ‖A k‖ ^ 2 * ∫ ω, ‖D k ω‖ ^ 2 ∂μ := by
  have hL (k : ℕ) : MemLp (fun ω => A k (D k ω)) 2 μ := (A k).comp_memLp' (hD k)
  have hS (n : ℕ) : MemLp (fun ω => ∑ k ∈ range n, A k (D k ω)) 2 μ :=
    memLp_finsetSum _ fun k _ => hL k
  induction n with
  | zero => simp
  | succ n ih =>
    have hSm : StronglyMeasurable[ℱ n] fun ω => ∑ k ∈ range n, A k (D k ω) :=
      Finset.stronglyMeasurable_fun_sum _ fun k hk => ((A k).continuous.comp_stronglyMeasurable
        (had k)).mono (ℱ.mono (mem_range.1 hk))
    have hin : Integrable (fun ω => ⟪∑ k ∈ range n, A k (D k ω), A n (D n ω)⟫) μ :=
      GaussianInterval.integrable_inner_of_memLp (hS n) (hL n)
    have horth : ∫ ω, ⟪∑ k ∈ range n, A k (D k ω), A n (D n ω)⟫ ∂μ = 0 := by
      have h1 := Intervention.integral_inner_eq_zero (ℱ.le n)
        ((ContinuousLinearMap.adjoint (A n)).continuous.comp_stronglyMeasurable hSm)
        ((hD n).integrable one_le_two) (by
          simpa only [ContinuousLinearMap.adjoint_inner_left] using hin) (h0 n)
      simpa only [ContinuousLinearMap.adjoint_inner_left] using h1
    have h2 : ∫ ω, ‖A n (D n ω)‖ ^ 2 ∂μ ≤ ‖A n‖ ^ 2 * ∫ ω, ‖D n ω‖ ^ 2 ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono ((hL n).integrable_norm_pow two_ne_zero)
        (((hD n).integrable_norm_pow two_ne_zero).const_mul _) fun ω => ?_
      simp only
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((A n).le_opNorm _) 2
    simp only [sum_range_succ, norm_add_sq_real]
    have i1 := (hS n).integrable_norm_pow two_ne_zero
    have i2 := (hL n).integrable_norm_pow two_ne_zero
    have i3 : Integrable (fun ω => ‖∑ k ∈ range n, A k (D k ω)‖ ^ 2 +
        2 * ⟪∑ k ∈ range n, A k (D k ω), A n (D n ω)⟫) μ := i1.add (hin.const_mul 2)
    rw [integral_add i3 i2, integral_add i1 (hin.const_mul 2), integral_const_mul, horth,
      mul_zero, add_zero]
    exact add_le_add ih h2

end Noise

end CovarianceLoss.BergerCorollary

import CovarianceLoss.Intervention.DensityConsistency
import CovarianceLoss.Intervention.RootDensity
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Measure.MutuallySingular















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath
open scoped ENNReal NNReal Topology

universe u



theorem mutuallySingular_of_forall_exists {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ s, μ s ≤ ε ∧ ν sᶜ ≤ ε) : μ ⟂ₘ ν := by
  refine Measure.mutuallySingular_of_disjoint fun ρ h1 h2 => ?_
  refine (Measure.measure_univ_eq_zero.1 (le_antisymm
    (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le)).le.trans (Measure.zero_le _)
  obtain ⟨s, hs, hs'⟩ := h (ε / 2) (ENNReal.half_pos (by exact_mod_cast hε.ne'))
  calc ρ Set.univ = ρ (s ∪ sᶜ) := by rw [Set.union_compl_self]
    _ ≤ ρ s + ρ sᶜ := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add ((h1 s).trans hs) ((h2 sᶜ).trans hs')
    _ = 0 + ε := by rw [ENNReal.add_halves, zero_add]

section Harmonic

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a)

 
theorem future_real_ae_eq_condExp (n : ℕ) (x : Fin n → E) {A : Set E} (hA : MeasurableSet A)
    (k : ℕ) : (fun ω => (R.future n k (withStart x k ω)).real A)
      =ᵐ[continuation (R.future n) x] (continuation (R.future n) x)[fun ω =>
        (R.posteriorMean ha n x ω).real A | futureFiltration E x k] := by
  set f : E → ℝ := A.indicator fun _ => 1 with hf
  have hfm : Measurable f := measurable_const.indicator hA
  have hB (y : E) : |f y| ≤ 1 := by
    by_cases hy : y ∈ A <;> simp [hf, hy]
  have hP := (R.harmonicSteps n).harmonicPath (by positivity) hfm hB x
  have hX (k : ℕ) (ω : ℕ → E) :
      pathMean (R.future n) f x k ω = (R.future n k (withStart x k ω)).real A :=
    integral_indicator_one hA
  have hT : ∀ᵐ ω ∂(continuation (R.future n) x),
      Tendsto (fun k => pathMean (R.future n) f x k ω) atTop
        (𝓝 ((R.posteriorMean ha n x ω).real A)) := by
    filter_upwards [R.ae_posteriorMean_mass ha n x hA] with ω hω
    simpa only [hX] using hω.1
  have h1 := HarmonicPath.eq_condExp_of_shift ((hP.memLp_terminal hT 1).integrable le_rfl)
    (hP.meanMartingale.eq_condExp_limit (C := 2 * 1) (fun k => by
      filter_upwards [hP.mean_bound k] with ω hω
      rw [Real.norm_eq_abs]
      linarith [abs_sub (pathMean (R.future n) f x k ω) (∫ y, f y ∂(R.future n 0 (start x))),
        hP.abs_center_le]) (hT.mono fun ω hω => hω.sub_const _) k)
  exact EventuallyEq.trans (ae_of_all _ fun ω => (hX k ω).symm) h1

 
theorem integral_sqrt_posteriorMean_le (n : ℕ) (x : Fin n → E) {A : Set E} (hA : MeasurableSet A)
    (k : ℕ) : ∫ ω, √((R.posteriorMean ha n x ω).real A) ∂(continuation (R.future n) x) ≤
      ∫ ω, √((R.future n k (withStart x k ω)).real A) ∂(continuation (R.future n) x) := by
  have hm : Measurable fun ω => (R.posteriorMean ha n x ω).real A :=
    ((R.posteriorMean ha n x).measurable_coe hA).ennreal_toReal
  have hm' : Measurable fun ω => (R.future n k (withStart x k ω)).real A :=
    (((R.future n k).measurable_coe hA).comp (measurable_withStart x k)).ennreal_toReal
  have hb (p : Measure E) [IsProbabilityMeasure p] : ‖√(p.real A)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.2 measureReal_le_one
  have h1 := Real.strictConcaveOn_sqrt.concaveOn.condExp_map_le
    (μ := continuation (R.future n) x) ((futureFiltration E x).le k)
    (Real.continuous_sqrt.upperSemicontinuous.upperSemicontinuousOn _)
    (f := fun ω => (R.posteriorMean ha n x ω).real A)
    (ae_of_all _ fun ω => measureReal_nonneg) isClosed_Ici
    (Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one))
    (Integrable.of_bound hm.sqrt.aestronglyMeasurable 1 (ae_of_all _ fun ω => hb _))
  rw [← integral_condExp ((futureFiltration E x).le k)]
  refine integral_mono_ae integrable_condExp
    (Integrable.of_bound hm'.sqrt.aestronglyMeasurable 1 (ae_of_all _ fun ω => hb _)) ?_
  filter_upwards [h1, future_real_ae_eq_condExp R ha n x hA k] with ω h2 h3
  refine h2.trans_eq ?_
  rw [Function.comp_apply, ← h3]

end Harmonic

namespace RefiningPartition

variable {E : Type u} [MeasurableSpace E] {J : Type*} [Countable J] [MeasurableSpace J]
  [MeasurableSingletonClass J] {Q₀ : Measure E} [IsProbabilityMeasure Q₀]
  (𝒜 : RefiningPartition Q₀ J) {a : ℝ}

omit [IsProbabilityMeasure Q₀] in
theorem measurable_cellRatio_kernel {Ω : Type*} [MeasurableSpace Ω] (Q : Kernel Ω E) (i : ℕ) :
    Measurable fun p : Ω × E => 𝒜.cellRatio (Q p.1) i p.2 := by
  have h1 (j : J) : Measurable fun ω : Ω =>
      (Q ω).real (𝒜.index i ⁻¹' {j}) / Q₀.real (𝒜.index i ⁻¹' {j}) :=
    (Q.measurable_coe ((𝒜.charges i).measurable
      (measurableSet_singleton j))).ennreal_toReal.div_const (Q₀.real (𝒜.index i ⁻¹' {j}))
  have h2 : Measurable fun p : Ω × J =>
      (Q p.1).real (𝒜.index i ⁻¹' {p.2}) / Q₀.real (𝒜.index i ⁻¹' {p.2}) :=
    measurable_from_prod_countable_left h1
  exact h2.comp (measurable_fst.prodMk ((𝒜.charges i).measurable.comp measurable_snd))

 
noncomputable def cellAffinity (P : Measure E) (i : ℕ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (√(𝒜.cellRatio P i y)) ∂Q₀



theorem exists_measure_le_cellAffinity (P : Measure E) [IsProbabilityMeasure P] (i : ℕ) :
    ∃ s, P s ≤ 𝒜.cellAffinity P i ∧ Q₀ sᶜ ≤ 𝒜.cellAffinity P i := by
  set S : Set J := {j | P.real (𝒜.index i ⁻¹' {j}) / Q₀.real (𝒜.index i ⁻¹' {j}) < 1} with hS
  have hSm (T : Set J) : MeasurableSet (𝒜.index i ⁻¹' T) :=
    (𝒜.charges i).measurable (Set.to_countable T).measurableSet
  refine ⟨𝒜.index i ⁻¹' S, ?_, ?_⟩
  · rw [← 𝒜.setLIntegral_cellRatio i S]
    refine (setLIntegral_mono' (hSm S) fun y hy => ENNReal.ofReal_le_ofReal ?_).trans
      (setLIntegral_le_lintegral _ _)
    have h0 := 𝒜.cellRatio_nonneg P i y
    have h1 : 𝒜.cellRatio P i y < 1 := hy
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  · rw [← Set.preimage_compl, ← setLIntegral_one]
    refine (setLIntegral_mono' (hSm Sᶜ) fun y hy => ?_).trans (setLIntegral_le_lintegral _ _)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_sqrt.2 (not_lt.1 hy))



theorem mutuallySingular_of_cellAffinity {P : Measure E} [IsProbabilityMeasure P]
    (h : liminf (fun k => 𝒜.cellAffinity P k) atTop = 0) : P ⟂ₘ Q₀ := by
  refine mutuallySingular_of_forall_exists fun ε hε => ?_
  obtain ⟨k, hk⟩ := (frequently_lt_of_liminf_lt (by isBoundedDefault) (h ▸ hε)).exists
  obtain ⟨s, h1, h2⟩ := 𝒜.exists_measure_le_cellAffinity P k
  exact ⟨s, h1.trans hk.le, h2.trans hk.le⟩

theorem cellRatio_le (P : Measure E) [IsProbabilityMeasure P] (i : ℕ) (y : E) :
    𝒜.cellRatio P i y ≤ (Q₀.real (𝒜.cell i y))⁻¹ := by
  rw [cellRatio, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.2 (𝒜.cell_real_pos i y).le) measureReal_le_one

theorem integrable_sqrt_cellRatio {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (Q : Kernel Ω E) [IsMarkovKernel Q] (i : ℕ) (y : E) :
    Integrable (fun ω => √(𝒜.cellRatio (Q ω) i y)) μ := by
  have hm : Measurable fun ω => 𝒜.cellRatio (Q ω) i y :=
    (𝒜.measurable_cellRatio_kernel Q i).comp
      (g := fun p : Ω × E => 𝒜.cellRatio (Q p.1) i p.2) (f := fun ω => (ω, y))
      (measurable_id.prodMk measurable_const)
  refine Integrable.of_bound hm.sqrt.aestronglyMeasurable (√(Q₀.real (𝒜.cell i y))⁻¹)
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (𝒜.cellRatio_le (Q ω) i y)

theorem lintegral_cellAffinity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (Q : Kernel Ω E) [IsMarkovKernel Q] (i : ℕ) :
    ∫⁻ ω, 𝒜.cellAffinity (Q ω) i ∂μ =
      ∫⁻ y, ENNReal.ofReal (∫ ω, √(𝒜.cellRatio (Q ω) i y) ∂μ) ∂Q₀ := by
  simp only [cellAffinity]
  rw [lintegral_lintegral_swap (f := fun ω y => ENNReal.ofReal (√(𝒜.cellRatio (Q ω) i y)))
    (𝒜.measurable_cellRatio_kernel Q i).sqrt.ennreal_ofReal.aemeasurable]
  exact lintegral_congr fun y => (ofReal_integral_eq_lintegral_ofReal
    (𝒜.integrable_sqrt_cellRatio μ Q i y) (ae_of_all _ fun ω => Real.sqrt_nonneg _)).symm

section Terminal

variable [StandardBorelSpace E] [Nonempty E]



theorem integral_sqrt_cellRatio_le (ha : 0 < a) (n : ℕ) (x : Fin n → E) (k : ℕ) (y : E) :
    ∫ ω, √(𝒜.cellRatio ((𝒜.rule ha).posteriorMean ha n x ω) (n + k) y)
        ∂(continuation ((𝒜.rule ha).future n) x) ≤
      ∫ ω, √(𝒜.pathDensity a n x k ω y) ∂(continuation ((𝒜.rule ha).future n) x) := by
  have hA : MeasurableSet (𝒜.cell (n + k) y) := (𝒜.charges (n + k)).measurableSet_cell _
  have h1 (p : Measure E) : √(p.real (𝒜.cell (n + k) y) / Q₀.real (𝒜.cell (n + k) y)) =
      √(p.real (𝒜.cell (n + k) y)) / √(Q₀.real (𝒜.cell (n + k) y)) :=
    Real.sqrt_div measureReal_nonneg _
  have h2 := integral_sqrt_posteriorMean_le (𝒜.rule ha) ha n x hA k
  have h3 (ω : ℕ → E) : √(𝒜.pathDensity a n x k ω y) =
      √(((𝒜.rule ha).future n k (withStart x k ω)).real (𝒜.cell (n + k) y)) /
        √(Q₀.real (𝒜.cell (n + k) y)) := by
    rw [← h1]
    exact congrArg _ (𝒜.density_eq_div ha (n + k) _ y)
  simp only [cellRatio, h1, h3, integral_div]
  exact div_le_div_of_nonneg_right h2 (Real.sqrt_nonneg _)

 
theorem lintegral_cellAffinity_le (ha : 0 < a) (n : ℕ) (x : Fin n → E) (k : ℕ) :
    ∫⁻ ω, 𝒜.cellAffinity ((𝒜.rule ha).posteriorMean ha n x ω) (n + k)
        ∂(continuation ((𝒜.rule ha).future n) x) ≤
      ∫⁻ y, ENNReal.ofReal (∫ ω, √(𝒜.pathDensity a n x k ω y)
        ∂(continuation ((𝒜.rule ha).future n) x)) ∂Q₀ := by
  rw [𝒜.lintegral_cellAffinity]
  exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal
    (𝒜.integral_sqrt_cellRatio_le ha n x k y)

 
theorem tendsto_lintegral_cellAffinity (ha : 0 < a) (n : ℕ) (x : Fin n → E)
    (hS : ∀ᵐ y ∂Q₀, ¬ Summable fun i : ℕ => ((a + i + 1) ^ 2 * Q₀.real (𝒜.cell i y))⁻¹) :
    Tendsto (fun k => ∫⁻ ω, 𝒜.cellAffinity ((𝒜.rule ha).posteriorMean ha n x ω) (n + k)
      ∂(continuation ((𝒜.rule ha).future n) x)) atTop (𝓝 0) := by
  set μ := continuation ((𝒜.rule ha).future n) x with hμ
  have h1 : Tendsto (fun k => ∫⁻ y, ENNReal.ofReal (∫ ω, √(𝒜.pathDensity a n x k ω y) ∂μ) ∂Q₀)
      atTop (𝓝 (∫⁻ _, 0 ∂Q₀)) := by
    refine tendsto_lintegral_of_dominated_convergence
      (fun y => ENNReal.ofReal (1 + 𝒜.density a n x y)) (fun k => ?_) (fun k => ?_) ?_ ?_
    · have h2 : StronglyMeasurable fun p : E × (ℕ → E) => √(𝒜.pathDensity a n x k p.2 p.1) :=
        (((𝒜.measurable_pathDensity (a := a) n x k).comp measurable_swap).sqrt).stronglyMeasurable
      exact (h2.integral_prod_right (ν := μ)).measurable.ennreal_ofReal
    · refine ae_of_all _ fun y => ENNReal.ofReal_le_ofReal ?_
      have hg := (𝒜.memLp_pathDensity ha n x k y 1 μ).integrable le_rfl
      have h2 : ∫ ω, √(𝒜.pathDensity a n x k ω y) ∂μ ≤ ∫ ω, (1 + 𝒜.pathDensity a n x k ω y) ∂μ := by
        refine integral_mono (𝒜.integrable_sqrt_pathDensity ha n x k y μ)
          ((integrable_const _).add hg) fun ω => ?_
        have h3 := 𝒜.pathDensity_pos ha n x k ω y
        exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
      rwa [integral_add (integrable_const _) hg, integral_const, probReal_univ, one_smul,
        𝒜.integral_pathDensity ha] at h2
    · have h2 (y : E) : ENNReal.ofReal (1 + 𝒜.density a n x y) =
          1 + ENNReal.ofReal (𝒜.density a n x y) := by
        rw [ENNReal.ofReal_add zero_le_one (𝒜.density_pos ha n x y).le, ENNReal.ofReal_one]
      simp only [h2]
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        ← setLIntegral_univ (fun y => ENNReal.ofReal (𝒜.density a n x y)),
        ← withDensity_apply _ MeasurableSet.univ, ← 𝒜.opinion_eq_withDensity ha, measure_univ]
      exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.one_ne_top⟩
    · filter_upwards [hS] with y hy
      have h2 := (ENNReal.continuous_ofReal.tendsto _).comp
        (𝒜.tendsto_integral_sqrt_pathDensity ha n x hy)
      rwa [ENNReal.ofReal_zero] at h2
  rw [lintegral_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    (𝒜.lintegral_cellAffinity_le ha n x)



theorem ae_posteriorMean_mutuallySingular (ha : 0 < a) (n : ℕ) (x : Fin n → E)
    (hS : ∀ᵐ y ∂Q₀, ¬ Summable fun i : ℕ => ((a + i + 1) ^ 2 * Q₀.real (𝒜.cell i y))⁻¹) :
    ∀ᵐ ω ∂(continuation ((𝒜.rule ha).future n) x),
      (𝒜.rule ha).posteriorMean ha n x ω ⟂ₘ Q₀ := by
  set μ := continuation ((𝒜.rule ha).future n) x with hμ
  set Q := (𝒜.rule ha).posteriorMean ha n x with hQ
  have hm (k : ℕ) : Measurable fun ω => 𝒜.cellAffinity (Q ω) (n + k) :=
    (𝒜.measurable_cellRatio_kernel Q (n + k)).sqrt.ennreal_ofReal.lintegral_prod_right'
  have h1 : ∫⁻ ω, liminf (fun k => 𝒜.cellAffinity (Q ω) (n + k)) atTop ∂μ = 0 := by
    refine le_antisymm ((lintegral_liminf_le hm).trans ?_) zero_le
    rw [(𝒜.tendsto_lintegral_cellAffinity ha n x hS).liminf_eq]
  filter_upwards [(lintegral_eq_zero_iff (Measurable.liminf hm)).1 h1] with ω hω
  refine 𝒜.mutuallySingular_of_cellAffinity ?_
  have h2 : liminf (fun k => 𝒜.cellAffinity (Q ω) (k + n)) atTop =
      liminf (fun k => 𝒜.cellAffinity (Q ω) k) atTop := liminf_nat_add _ n
  rw [← h2]
  simp only [add_comm n] at hω
  exact hω

end Terminal

end RefiningPartition

end CovarianceLoss.Intervention

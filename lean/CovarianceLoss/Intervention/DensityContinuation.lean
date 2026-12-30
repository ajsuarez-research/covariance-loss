import CovarianceLoss.EmpiricalWeak
import CovarianceLoss.GaussianInterval.DisplacementTest
import CovarianceLoss.GaussianInterval.HarmonicContinuation
import CovarianceLoss.Intervention.DensityTools
import CovarianceLoss.Intervention.RefiningPartition














namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath
open scoped ENNReal Topology

universe u

 
theorem tendsto_of_tendsto_half_tvDist {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace E] {p : ℕ → ProbabilityMeasure E} {q : ProbabilityMeasure E}
    (h : Tendsto (fun k => tvDist (p k : Measure E) (q : Measure E) / 2) atTop (𝓝 0)) :
    Tendsto p atTop (𝓝 q) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun k => tvDist (p k : Measure E) (q : Measure E) * ‖f‖) atTop (𝓝 0) := by
    simpa [mul_comm, mul_div_cancel₀] using (h.const_mul 2).mul_const ‖f‖
  exact squeeze_zero (fun _ => norm_nonneg _) (fun k =>
    norm_integral_sub_le_tvDist f.continuous.stronglyMeasurable fun y => f.norm_coe_le_norm y) h1

namespace RefiningPartition

variable {E : Type u} [MeasurableSpace E] {J : Type*} [Countable J] [MeasurableSpace J]
  [MeasurableSingletonClass J] {Q₀ : Measure E} [IsProbabilityMeasure Q₀]
  (𝒜 : RefiningPartition Q₀ J) {a : ℝ}

 
noncomputable def pathDensity (a : ℝ) (n : ℕ) (x : Fin n → E) (k : ℕ) (ω : ℕ → E) (y : E) : ℝ :=
  𝒜.density a (n + k) (Fin.append x (withStart x k ω).2) y

theorem future_eq_withDensity (ha : 0 < a) (n : ℕ) (x : Fin n → E) (k : ℕ) (ω : ℕ → E) :
    (𝒜.rule ha).future n k (withStart x k ω) =
      Q₀.withDensity fun y => ENNReal.ofReal (𝒜.pathDensity a n x k ω y) :=
  𝒜.opinion_eq_withDensity ha (n + k) _

omit [IsProbabilityMeasure Q₀] in
theorem pathDensity_pos (ha : 0 < a) (n : ℕ) (x : Fin n → E) (k : ℕ) (ω : ℕ → E) (y : E) :
    0 < 𝒜.pathDensity a n x k ω y :=
  𝒜.density_pos ha _ _ _

omit [IsProbabilityMeasure Q₀] in
theorem pathDensity_zero (n : ℕ) (x : Fin n → E) (ω : ℕ → E) (y : E) :
    𝒜.pathDensity a n x 0 ω y = 𝒜.density a n x y := by
  change 𝒜.density a n (Fin.append x (withStart x 0 ω).2) y = _
  rw [show (withStart x 0 ω).2 = Fin.elim0 from Subsingleton.elim _ _, Fin.append_elim0]
  rfl

omit [IsProbabilityMeasure Q₀] in
theorem pathDensity_succ (ha : 0 < a) (n : ℕ) (x : Fin n → E) (k : ℕ) (ω : ℕ → E) (y : E) :
    𝒜.pathDensity a n x (k + 1) ω y - 𝒜.pathDensity a n x k ω y =
      (a + (n + k : ℕ) + 1)⁻¹ *
        (cellDensity Q₀ (𝒜.index (n + k)) (ω k) y - 𝒜.pathDensity a n x k ω y) := by
  have h := 𝒜.density_snoc ha (n + k) (Fin.append x (withStart x k ω).2) (ω k) y
  rw [← Fin.append_snoc] at h
  rw [pathDensity, pathDensity, withStart_succ]
  exact h

omit [IsProbabilityMeasure Q₀] in
theorem measurable_pathDensity (n : ℕ) (x : Fin n → E) (k : ℕ) :
    Measurable fun p : (ℕ → E) × E => 𝒜.pathDensity a n x k p.1 p.2 :=
  (𝒜.measurable_density (a := a) (n + k)).comp
    (g := fun q : (Fin (n + k) → E) × E => 𝒜.density a (n + k) q.1 q.2)
    (f := fun p : (ℕ → E) × E => (Fin.append x (withStart x k p.1).2, p.2))
    ((((measurable_fin_append n k).comp (measurable_withStart x k)).comp measurable_fst).prodMk
      measurable_snd)

section Martingale

variable [StandardBorelSpace E] [Nonempty E]

 
theorem condExp_continuation (R : HarmonicRule E a) (n : ℕ) (x : Fin n → E) (k : ℕ)
    {g : History (Fin n → E) E k × E → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ p, |g p| ≤ C) :
    (continuation (R.future n) x)[fun ω => g (withStart x k ω, ω k) | futureFiltration E x k]
      =ᵐ[continuation (R.future n) x]
        fun ω => ∫ e, g (withStart x k ω, e) ∂(R.future n k (withStart x k ω)) :=
  condExp_of_hasCondDistrib (measurable_withStart x k) (measurable_pi_apply k)
    (continuation_draw (R.future n) x k) hg.stronglyMeasurable
    (Integrable.of_bound (hg.comp ((measurable_withStart x k).prodMk
      (measurable_pi_apply k))).aestronglyMeasurable C (ae_of_all _ fun _ => hC _))

 
noncomputable def innovation (a : ℝ) (n k : ℕ) (y : E) (p : History (Fin n → E) E k × E) : ℝ :=
  (a + (n + k : ℕ) + 1)⁻¹ *
    (cellDensity Q₀ (𝒜.index (n + k)) p.2 y - 𝒜.density a (n + k) (Fin.append p.1.1 p.1.2) y)

omit [IsProbabilityMeasure Q₀] [StandardBorelSpace E] [Nonempty E] in
theorem measurable_innovation (n k : ℕ) (y : E) :
    Measurable (𝒜.innovation a n k y) := by
  have h1 : Measurable fun p : History (Fin n → E) E k × E =>
      cellDensity Q₀ (𝒜.index (n + k)) p.2 y :=
    (measurable_cellDensity (Q₀ := Q₀) (𝒜.charges (n + k)).measurable).comp
      (g := fun q : E × E => cellDensity Q₀ (𝒜.index (n + k)) q.1 q.2)
      (f := fun p : History (Fin n → E) E k × E => (p.2, y))
      (measurable_snd.prodMk measurable_const)
  have h2 : Measurable fun p : History (Fin n → E) E k × E =>
      𝒜.density a (n + k) (Fin.append p.1.1 p.1.2) y :=
    (𝒜.measurable_density (a := a) (n + k)).comp
      (g := fun q : (Fin (n + k) → E) × E => 𝒜.density a (n + k) q.1 q.2)
      (f := fun p : History (Fin n → E) E k × E => (Fin.append p.1.1 p.1.2, y))
      (((measurable_fin_append n k).comp measurable_fst).prodMk measurable_const)
  exact (h1.sub h2).const_mul _

omit [StandardBorelSpace E] [Nonempty E] in
theorem abs_innovation_le (ha : 0 < a) (n k : ℕ) (y : E) (p : History (Fin n → E) E k × E) :
    |𝒜.innovation a n k y p| ≤ (a + (n + k : ℕ) + 1)⁻¹ * (Q₀.real (𝒜.cell (n + k) y))⁻¹ := by
  have h1 : (0 : ℝ) < (a + (n + k : ℕ) + 1)⁻¹ := by positivity
  rw [innovation, abs_mul, abs_of_pos h1]
  refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) h1.le
  · linarith [cellDensity_nonneg (Q₀ := Q₀) (c := 𝒜.index (n + k)) p.2 y,
      𝒜.density_le ha le_rfl (Fin.append p.1.1 p.1.2) y]
  · linarith [𝒜.cellDensity_le (n + k) p.2 y,
      𝒜.density_pos ha (n + k) (Fin.append p.1.1 p.1.2) y]

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem integral_innovation (ha : 0 < a) (n k : ℕ) (y : E) (z : History (Fin n → E) E k) :
    ∫ e, 𝒜.innovation a n k y (z, e) ∂((𝒜.rule ha).future n k z) = 0 := by
  have h1 : 𝒜.density a (n + k) (Fin.append z.1 z.2) y =
      ∫ e, cellDensity Q₀ (𝒜.index (n + k)) e y ∂((𝒜.rule ha).future n k z) := by
    rw [𝒜.integral_cellDensity]
    exact 𝒜.density_eq_div ha (n + k) (Fin.append z.1 z.2) y
  have hm : Measurable fun e => cellDensity Q₀ (𝒜.index (n + k)) e y :=
    (measurable_cellDensity (𝒜.charges (n + k)).measurable).comp
      (measurable_id.prodMk measurable_const)
  have hi : Integrable (fun e => cellDensity Q₀ (𝒜.index (n + k)) e y)
      ((𝒜.rule ha).future n k z) :=
    Integrable.of_bound hm.aestronglyMeasurable _ (ae_of_all _ fun e => by
      rw [Real.norm_of_nonneg (cellDensity_nonneg _ _)]
      exact 𝒜.cellDensity_le (n + k) e y)
  simp only [innovation]
  rw [integral_const_mul, integral_sub hi (integrable_const _), integral_const, probReal_univ,
    one_smul, ← h1, sub_self, mul_zero]

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem integral_innovation_sq_le (ha : 0 < a) (n k : ℕ) (y : E) (z : History (Fin n → E) E k) :
    ∫ e, 𝒜.innovation a n k y (z, e) ^ 2 ∂((𝒜.rule ha).future n k z) ≤
      (a + (n + k : ℕ) + 1)⁻¹ ^ 2 * (Q₀.real (𝒜.cell (n + k) y))⁻¹ *
        𝒜.density a (n + k) (Fin.append z.1 z.2) y := by
  have h1 := 𝒜.density_eq_div ha (n + k) (Fin.append z.1 z.2) y
  have h2 := 𝒜.integral_sq_cellDensity_sub_le ((𝒜.rule ha).future n k z) (n + k) y
  have h3 : ((𝒜.rule ha).future n k z).real (𝒜.cell (n + k) y) / Q₀.real (𝒜.cell (n + k) y) =
      𝒜.density a (n + k) (Fin.append z.1 z.2) y := h1.symm
  rw [h3] at h2
  simp only [innovation, mul_pow]
  rw [integral_const_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left (h2.trans_eq (mul_comm _ _)) (sq_nonneg _)

omit [IsProbabilityMeasure Q₀] [StandardBorelSpace E] [Nonempty E] in
theorem pathDensity_step (ha : 0 < a) (n : ℕ) (x : Fin n → E) (k : ℕ) (ω : ℕ → E) (y : E) :
    𝒜.pathDensity a n x (k + 1) ω y - 𝒜.pathDensity a n x k ω y =
      𝒜.innovation a n k y (withStart x k ω, ω k) :=
  𝒜.pathDensity_succ ha n x k ω y

 
theorem boundedMartingale_pathDensity (ha : 0 < a) (n : ℕ) (x : Fin n → E) (y : E) :
    BoundedMartingale (continuation ((𝒜.rule ha).future n) x) (futureFiltration E x)
      (fun k ω => 𝒜.pathDensity a n x k ω y - 𝒜.density a n x y)
      fun k => (a + (n + k : ℕ) + 1)⁻¹ * (Q₀.real (𝒜.cell (n + k) y))⁻¹ where
  start := ae_of_all _ fun ω => by
    rw [𝒜.pathDensity_zero, sub_self]
  adapted k := by
    have h1 : Measurable fun z : History (Fin n → E) E k =>
        𝒜.density a (n + k) (Fin.append z.1 z.2) y :=
      (𝒜.measurable_density (a := a) (n + k)).comp
        (g := fun q : (Fin (n + k) → E) × E => 𝒜.density a (n + k) q.1 q.2)
        (f := fun z : History (Fin n → E) E k => (Fin.append z.1 z.2, y))
        ((measurable_fin_append n k).prodMk measurable_const)
    exact ((h1.sub_const _).stronglyMeasurable).comp_measurable
      (show Measurable[futureFiltration E x k] (withStart x k : (ℕ → E) → _) from
        Measurable.of_comap_le le_rfl)
  bound k := ae_of_all _ fun ω => by
    rw [sub_sub_sub_cancel_right, 𝒜.pathDensity_step ha, Real.norm_eq_abs]
    exact 𝒜.abs_innovation_le ha n k y _
  centred k := by
    simp_rw [sub_sub_sub_cancel_right, 𝒜.pathDensity_step ha]
    refine (condExp_continuation (𝒜.rule ha) n x k (𝒜.measurable_innovation n k y)
      (𝒜.abs_innovation_le ha n k y)).trans (ae_of_all _ fun ω => ?_)
    exact 𝒜.integral_innovation ha n k y (withStart x k ω)

omit [StandardBorelSpace E] [Nonempty E] in
theorem memLp_pathDensity (ha : 0 < a) (n : ℕ) (x : Fin n → E) (k : ℕ) (y : E) (p : ℝ≥0∞)
    (μ : Measure (ℕ → E)) [IsFiniteMeasure μ] :
    MemLp (fun ω => 𝒜.pathDensity a n x k ω y) p μ := by
  have hm : Measurable fun ω => 𝒜.pathDensity a n x k ω y :=
    (𝒜.measurable_pathDensity (a := a) n x k).comp
      (g := fun q : (ℕ → E) × E => 𝒜.pathDensity a n x k q.1 q.2)
      (f := fun ω : ℕ → E => (ω, y)) (measurable_id.prodMk measurable_const)
  refine MemLp.of_bound hm.aestronglyMeasurable (Q₀.real (𝒜.cell (n + k) y))⁻¹
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (𝒜.pathDensity_pos ha n x k ω y).le]
  exact 𝒜.density_le ha le_rfl _ y

 
theorem integral_pathDensity (ha : 0 < a) (n : ℕ) (x : Fin n → E) (k : ℕ) (y : E) :
    ∫ ω, 𝒜.pathDensity a n x k ω y ∂(continuation ((𝒜.rule ha).future n) x) =
      𝒜.density a n x y := by
  have h := 𝒜.boundedMartingale_pathDensity ha n x y
  have h1 := h.martingale.setIntegral_eq (Nat.zero_le k) MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ, integral_eq_zero_of_ae h.start,
    integral_sub ((𝒜.memLp_pathDensity ha n x k y 1 _).integrable le_rfl) (integrable_const _),
    integral_const, probReal_univ, one_smul] at h1
  linarith



theorem integral_sq_pathDensity_step_le (ha : 0 < a) (n : ℕ) (x : Fin n → E) (k : ℕ) (y : E) :
    ∫ ω, (𝒜.pathDensity a n x (k + 1) ω y - 𝒜.pathDensity a n x k ω y) ^ 2
        ∂(continuation ((𝒜.rule ha).future n) x) ≤
      (a + (n + k : ℕ) + 1)⁻¹ ^ 2 * (Q₀.real (𝒜.cell (n + k) y))⁻¹ * 𝒜.density a n x y := by
  have hm := 𝒜.measurable_innovation (a := a) n k y
  have hC (p : History (Fin n → E) E k × E) : |𝒜.innovation a n k y p ^ 2| ≤
      ((a + (n + k : ℕ) + 1)⁻¹ * (Q₀.real (𝒜.cell (n + k) y))⁻¹) ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (𝒜.abs_innovation_le ha n k y p) 2
  have h1 := condExp_continuation (𝒜.rule ha) n x k (hm.pow_const 2) hC
  have h2 := integral_condExp ((futureFiltration E x).le k)
    (μ := continuation ((𝒜.rule ha).future n) x)
    (f := fun ω => 𝒜.innovation a n k y (withStart x k ω, ω k) ^ 2)
  simp_rw [𝒜.pathDensity_step ha]
  rw [← h2, integral_congr_ae h1, ← 𝒜.integral_pathDensity ha n x k y, ← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun ω => integral_nonneg fun e => sq_nonneg _)
    (((𝒜.memLp_pathDensity ha n x k y 1 _).integrable le_rfl).const_mul _)
    (ae_of_all _ fun ω => 𝒜.integral_innovation_sq_le ha n k y (withStart x k ω))



theorem exists_limit_pathDensity (ha : 0 < a) (n : ℕ) (x : Fin n → E) (y : E)
    (hS : Summable fun i : ℕ => ((a + i + 1) ^ 2 * Q₀.real (𝒜.cell i y))⁻¹) :
    ∃ T : (ℕ → E) → ℝ,
      (∀ᵐ ω ∂(continuation ((𝒜.rule ha).future n) x),
        Tendsto (fun k => 𝒜.pathDensity a n x k ω y) atTop (𝓝 (T ω))) ∧
      ∫⁻ ω, ENNReal.ofReal (T ω) ∂(continuation ((𝒜.rule ha).future n) x) =
        ENNReal.ofReal (𝒜.density a n x y) := by
  set μ := continuation ((𝒜.rule ha).future n) x
  set v : ℕ → ℝ := fun k =>
    (a + (n + k : ℕ) + 1)⁻¹ ^ 2 * (Q₀.real (𝒜.cell (n + k) y))⁻¹ * 𝒜.density a n x y with hv
  have hsv : Summable v := by
    refine Summable.mul_right _ (((summable_nat_add_iff n).2 hS).congr fun k => ?_)
    rw [mul_inv, inv_pow, add_comm k n]
  have h := 𝒜.boundedMartingale_pathDensity ha n x y
  have h2 (k : ℕ) : ∫ ω, ((𝒜.pathDensity a n x (k + 1) ω y - 𝒜.density a n x y) -
      (𝒜.pathDensity a n x k ω y - 𝒜.density a n x y)) ^ 2 ∂μ ≤ v k := by
    simp_rw [sub_sub_sub_cancel_right]
    exact 𝒜.integral_sq_pathDensity_step_le ha n x k y
  obtain ⟨T, hT⟩ := exists_limit_of_summable h h2 hsv
  refine ⟨fun ω => T ω + 𝒜.density a n x y, ?_, ?_⟩
  · filter_upwards [hT] with ω hω
    simpa using hω.add_const (𝒜.density a n x y)
  · have hv0 (k : ℕ) : 0 ≤ v k := (integral_nonneg fun ω => sq_nonneg _).trans (h2 k)
    refine lintegral_limit_eq (X := fun k ω => 𝒜.pathDensity a n x k ω y)
      (C := ∑' k, v k + 𝒜.density a n x y ^ 2)
      (fun k => 𝒜.memLp_pathDensity ha n x k y 2 μ)
      (fun k => ae_of_all _ fun ω => (𝒜.pathDensity_pos ha n x k ω y).le)
      (fun k => 𝒜.integral_pathDensity ha n x k y) (fun k => ?_) ?_
    · have h3 := integral_sq_le_sum h h2 k
      have h4 : ∫ ω, 𝒜.pathDensity a n x k ω y ^ 2 ∂μ =
          ∫ ω, (𝒜.pathDensity a n x k ω y - 𝒜.density a n x y) ^ 2 ∂μ +
            𝒜.density a n x y ^ 2 := by
        have hL := 𝒜.memLp_pathDensity ha n x k y 2 μ
        have h5 := variance_eq_sub hL
        have h6 := variance_eq_integral hL.aestronglyMeasurable.aemeasurable
        rw [𝒜.integral_pathDensity ha n x k y] at h5 h6
        simp only [Pi.pow_apply] at h5
        linarith
      rw [h4]
      gcongr
      exact h3.trans (hsv.sum_le_tsum _ fun j _ => hv0 j)
    · filter_upwards [hT] with ω hω
      simpa using hω.add_const (𝒜.density a n x y)

end Martingale

section Terminal

 
noncomputable def terminalDensity (a : ℝ) (n : ℕ) (x : Fin n → E) (ω : ℕ → E) (y : E) : ℝ≥0∞ :=
  liminf (fun k => ENNReal.ofReal (𝒜.pathDensity a n x k ω y)) atTop

omit [IsProbabilityMeasure Q₀] in
theorem measurable_terminalDensity (n : ℕ) (x : Fin n → E) :
    Measurable fun p : (ℕ → E) × E => 𝒜.terminalDensity a n x p.1 p.2 :=
  Measurable.liminf fun k => (𝒜.measurable_pathDensity n x k).ennreal_ofReal

theorem lintegral_pathDensity (ha : 0 < a) (n : ℕ) (x : Fin n → E) (k : ℕ) (ω : ℕ → E) :
    ∫⁻ y, ENNReal.ofReal (𝒜.pathDensity a n x k ω y) ∂Q₀ = 1 := by
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← 𝒜.future_eq_withDensity ha, measure_univ]

variable [StandardBorelSpace E] [Nonempty E]

theorem ae_tendsto_terminalDensity (ha : 0 < a) (n : ℕ) (x : Fin n → E)
    (hS : ∀ᵐ y ∂Q₀, Summable fun i : ℕ => ((a + i + 1) ^ 2 * Q₀.real (𝒜.cell i y))⁻¹) :
    ∀ᵐ ω ∂(continuation ((𝒜.rule ha).future n) x), ∀ᵐ y ∂Q₀,
      Tendsto (fun k => ENNReal.ofReal (𝒜.pathDensity a n x k ω y)) atTop
        (𝓝 (𝒜.terminalDensity a n x ω y)) := by
  rw [Measure.ae_ae_comm (measurableSet_tendsto_fun
    (fun k => (𝒜.measurable_pathDensity n x k).ennreal_ofReal) (𝒜.measurable_terminalDensity n x))]
  filter_upwards [hS] with y hy
  obtain ⟨T, hT, -⟩ := 𝒜.exists_limit_pathDensity ha n x y hy
  filter_upwards [hT] with ω hω
  have h := (ENNReal.continuous_ofReal.tendsto _).comp hω
  have h1 : 𝒜.terminalDensity a n x ω y = ENNReal.ofReal (T ω) := h.liminf_eq
  rw [h1]
  exact h

theorem ae_lintegral_terminalDensity (ha : 0 < a) (n : ℕ) (x : Fin n → E)
    (hS : ∀ᵐ y ∂Q₀, Summable fun i : ℕ => ((a + i + 1) ^ 2 * Q₀.real (𝒜.cell i y))⁻¹) :
    ∀ᵐ ω ∂(continuation ((𝒜.rule ha).future n) x),
      ∫⁻ y, 𝒜.terminalDensity a n x ω y ∂Q₀ = 1 := by
  have hm := 𝒜.measurable_terminalDensity (a := a) n x
  have h1 (ω : ℕ → E) : ∫⁻ y, 𝒜.terminalDensity a n x ω y ∂Q₀ ≤ 1 := by
    have h3 : liminf (fun k => ∫⁻ y, ENNReal.ofReal (𝒜.pathDensity a n x k ω y) ∂Q₀) atTop = 1 := by
      simp only [𝒜.lintegral_pathDensity ha, liminf_const]
    exact (lintegral_liminf_le fun k => ((𝒜.measurable_pathDensity n x k).comp
      (g := fun q : (ℕ → E) × E => 𝒜.pathDensity a n x k q.1 q.2) (f := fun y => (ω, y))
      measurable_prodMk_left).ennreal_ofReal).trans h3.le
  have h2 : ∫⁻ ω, ∫⁻ y, 𝒜.terminalDensity a n x ω y ∂Q₀
      ∂(continuation ((𝒜.rule ha).future n) x) = 1 := by
    rw [lintegral_lintegral_swap hm.aemeasurable]
    have h3 : ∀ᵐ y ∂Q₀, ∫⁻ ω, 𝒜.terminalDensity a n x ω y
        ∂(continuation ((𝒜.rule ha).future n) x) = ENNReal.ofReal (𝒜.density a n x y) := by
      filter_upwards [hS] with y hy
      obtain ⟨T, hT, hT1⟩ := 𝒜.exists_limit_pathDensity ha n x y hy
      rw [← hT1]
      refine lintegral_congr_ae ?_
      filter_upwards [hT] with ω hω
      exact ((ENNReal.continuous_ofReal.tendsto _).comp hω).liminf_eq
    rw [lintegral_congr_ae h3, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← 𝒜.opinion_eq_withDensity ha, measure_univ]
  refine ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ h1) (h2 ▸ ENNReal.one_ne_top)
    aemeasurable_const ?_
  rw [h2, lintegral_const, measure_univ, mul_one]





theorem ae_posteriorMean_eq_withDensity (ha : 0 < a) (n : ℕ) (x : Fin n → E)
    (hS : ∀ᵐ y ∂Q₀, Summable fun i : ℕ => ((a + i + 1) ^ 2 * Q₀.real (𝒜.cell i y))⁻¹) :
    ∀ᵐ ω ∂(continuation ((𝒜.rule ha).future n) x),
      (𝒜.rule ha).posteriorMean ha n x ω = Q₀.withDensity (𝒜.terminalDensity a n x ω) ∧
      Tendsto (fun k => tvDist ((𝒜.rule ha).future n k (withStart x k ω))
        ((𝒜.rule ha).posteriorMean ha n x ω) / 2) atTop (𝓝 0) := by
  let _ := upgradeStandardBorel E
  filter_upwards [𝒜.ae_tendsto_terminalDensity ha n x hS, 𝒜.ae_lintegral_terminalDensity ha n x hS,
    (𝒜.rule ha).ae_weak_limits ha n x] with ω h1 h2 h3
  have hp : IsProbabilityMeasure (Q₀.withDensity (𝒜.terminalDensity a n x ω)) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, h2]⟩
  have hk (k : ℕ) : IsProbabilityMeasure
      (Q₀.withDensity fun y => ENNReal.ofReal (𝒜.pathDensity a n x k ω y)) := by
    rw [← 𝒜.future_eq_withDensity ha]
    infer_instance
  have hm (k : ℕ) : Measurable fun y => ENNReal.ofReal (𝒜.pathDensity a n x k ω y) :=
    ((𝒜.measurable_pathDensity n x k).comp
      (g := fun q : (ℕ → E) × E => 𝒜.pathDensity a n x k q.1 q.2) (f := fun y => (ω, y))
      measurable_prodMk_left).ennreal_ofReal
  have hg : Measurable (𝒜.terminalDensity a n x ω) :=
    (𝒜.measurable_terminalDensity (a := a) n x).comp
      (g := fun q : (ℕ → E) × E => 𝒜.terminalDensity a n x q.1 q.2) (f := fun y => (ω, y))
      measurable_prodMk_left
  have h4 := tendsto_half_tvDist_withDensity hm hg h1
  have h5 : Tendsto (fun k => (𝒜.rule ha).futureProbability n x k ω) atTop
      (𝓝 ⟨Q₀.withDensity (𝒜.terminalDensity a n x ω), hp⟩) := by
    refine tendsto_of_tendsto_half_tvDist (h4.congr fun k => ?_)
    rw [← 𝒜.future_eq_withDensity ha]
    rfl
  have h6 := tendsto_nhds_unique h3.2 h5
  have h7 : (𝒜.rule ha).posteriorMean ha n x ω = Q₀.withDensity (𝒜.terminalDensity a n x ω) :=
    congrArg (fun p : ProbabilityMeasure E => (p : Measure E)) h6
  refine ⟨h7, ?_⟩
  simp_rw [h7, 𝒜.future_eq_withDensity ha]
  exact h4

end Terminal

end RefiningPartition

end CovarianceLoss.Intervention

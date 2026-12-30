import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Weierstrass















namespace CovarianceLoss.ExceedanceLimit

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal BoundedContinuousFunction

variable {ι Ω Ω' : Type*} {l : Filter ι} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {m' : MeasurableSpace Ω'} {ν : Measure Ω'} [IsProbabilityMeasure ν]
  {Y : ι → Ω → ℝ} {Z : Ω' → ℝ} {T : ℝ}

section Moments

theorem integrable_pow_of_mem_Icc {X : Ω → ℝ} (hX : AEMeasurable X μ)
    (hT : ∀ ω, X ω ∈ Set.Icc 0 T) (k : ℕ) : Integrable (fun ω => X ω ^ k) μ := by
  refine .of_bound (hX.pow_const k).aestronglyMeasurable (T ^ k) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (hT ω).1 k)]
  exact pow_le_pow_left₀ (hT ω).1 (hT ω).2 k

 
theorem integral_eval_eq (p : Polynomial ℝ) {X : Ω → ℝ} (hX : AEMeasurable X μ)
    (hT : ∀ ω, X ω ∈ Set.Icc 0 T) : ∫ ω, p.eval (X ω) ∂μ =
      ∑ k ∈ range (p.natDegree + 1), p.coeff k * ∫ ω, X ω ^ k ∂μ := by
  simp only [Polynomial.eval_eq_sum_range]
  rw [integral_finsetSum _ fun k _ => (integrable_pow_of_mem_Icc hX hT k).const_mul _]
  exact sum_congr rfl fun k _ => integral_const_mul _ _

theorem dist_integral_eval_le (f : ℝ →ᵇ ℝ) {p : Polynomial ℝ} {ε : ℝ}
    (hp : ∀ x ∈ Set.Icc 0 T, |p.eval x - f x| < ε) {X : Ω → ℝ} (hX : AEMeasurable X μ)
    (hT : ∀ ω, X ω ∈ Set.Icc 0 T) :
    dist (∫ ω, p.eval (X ω) ∂μ) (∫ ω, f (X ω) ∂μ) ≤ ε := by
  have h1 : Integrable (fun ω => p.eval (X ω)) μ := by
    simp only [Polynomial.eval_eq_sum_range]
    exact integrable_finsetSum _ fun k _ => (integrable_pow_of_mem_Icc hX hT k).const_mul _
  have h2 : Integrable (fun ω => f (X ω)) μ :=
    .of_bound (f.continuous.measurable.comp_aemeasurable hX).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun ω => f.norm_coe_le_norm _)
  rw [dist_eq_norm, ← integral_sub h1 h2]
  have h3 := norm_integral_le_of_norm_le_const (μ := μ)
    (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hp (X ω) (hT ω)).le)
  rwa [probReal_univ, mul_one] at h3



theorem tendstoInDistribution_of_moments (hY : ∀ i, AEMeasurable (Y i) μ) (hZ : AEMeasurable Z ν)
    (hYT : ∀ i ω, Y i ω ∈ Set.Icc 0 T) (hZT : ∀ ω, Z ω ∈ Set.Icc 0 T)
    (h : ∀ k : ℕ, Tendsto (fun i => ∫ ω, Y i ω ^ k ∂μ) l (𝓝 (∫ ω, Z ω ^ k ∂ν))) :
    TendstoInDistribution Y l Z (fun _ => μ) ν := by
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hY hZ).2 fun f => ?_
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 T f f.continuous.continuousOn (ε / 3)
    (by positivity)
  have h1 : Tendsto (fun i => ∫ ω, p.eval (Y i ω) ∂μ) l (𝓝 (∫ ω, p.eval (Z ω) ∂ν)) := by
    simp only [integral_eval_eq p (hY _) (hYT _), integral_eval_eq p hZ hZT]
    exact tendsto_finsetSum _ fun k _ => (h k).const_mul _
  filter_upwards [Metric.tendsto_nhds.1 h1 (ε / 3) (by positivity)] with i hi
  have h2 := dist_integral_eval_le f hp (hY i) (hYT i)
  have h3 := dist_integral_eval_le f hp hZ hZT
  have h4 := dist_triangle4 (∫ ω, f (Y i ω) ∂μ) (∫ ω, p.eval (Y i ω) ∂μ)
    (∫ ω, p.eval (Z ω) ∂ν) (∫ ω, f (Z ω) ∂ν)
  rw [dist_comm] at h2
  linarith

end Moments

section Occupation

variable {X : Type*} [MeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]

theorem measurableSet_forall_section {S : Set (X × Ω)} (hS : MeasurableSet S) (k : ℕ) :
    MeasurableSet {p : (Fin k → X) × Ω | ∀ j, (p.1 j, p.2) ∈ S} := by
  have h1 : {p : (Fin k → X) × Ω | ∀ j, (p.1 j, p.2) ∈ S} =
      ⋂ j, (fun p : (Fin k → X) × Ω => (p.1 j, p.2)) ⁻¹' S := by
    ext p
    simp
  rw [h1]
  exact MeasurableSet.iInter fun j =>
    (((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd) hS

 
theorem lintegral_measure_section_pow {S : Set (X × Ω)} (hS : MeasurableSet S) (k : ℕ) :
    ∫⁻ ω, ρ {x | (x, ω) ∈ S} ^ k ∂μ =
      ∫⁻ x, μ {ω | ∀ j, (x j, ω) ∈ S} ∂(Measure.pi fun _ : Fin k => ρ) := by
  have hU := measurableSet_forall_section hS k
  have h1 (ω : Ω) : ρ {x | (x, ω) ∈ S} ^ k = (Measure.pi fun _ : Fin k => ρ)
      ((fun x => (x, ω)) ⁻¹' {p : (Fin k → X) × Ω | ∀ j, (p.1 j, p.2) ∈ S}) := by
    have h2 : (fun x => (x, ω)) ⁻¹' {p : (Fin k → X) × Ω | ∀ j, (p.1 j, p.2) ∈ S} =
        Set.univ.pi fun _ : Fin k => {x | (x, ω) ∈ S} := by
      ext x
      simp
    rw [h2, Measure.pi_pi, prod_const, card_univ, Fintype.card_fin]
  simp only [h1]
  rw [← Measure.prod_apply_symm hU, Measure.prod_apply hU]
  rfl

 
theorem integral_measureReal_section_pow {S : Set (X × Ω)} (hS : MeasurableSet S) (k : ℕ) :
    ∫ ω, ρ.real {x | (x, ω) ∈ S} ^ k ∂μ =
      (∫⁻ x, μ {ω | ∀ j, (x j, ω) ∈ S} ∂(Measure.pi fun _ : Fin k => ρ)).toReal := by
  have hm : Measurable fun ω => ρ {x | (x, ω) ∈ S} ^ k :=
    (measurable_measure_prodMk_right hS).pow_const k
  rw [← lintegral_measure_section_pow hS k, ← integral_toReal hm.aemeasurable
    (ae_of_all _ fun ω => ENNReal.pow_lt_top (measure_lt_top _ _))]
  simp only [ENNReal.toReal_pow]
  rfl




theorem tendstoInDistribution_measure_section [l.IsCountablyGenerated] {S : ι → Set (X × Ω)}
    {S' : Set (X × Ω')} (hS : ∀ i, MeasurableSet (S i)) (hS' : MeasurableSet S')
    (h : ∀ k : ℕ, ∀ᵐ x ∂(Measure.pi fun _ : Fin k => ρ),
      Tendsto (fun i => μ {ω | ∀ j, (x j, ω) ∈ S i}) l (𝓝 (ν {ω | ∀ j, (x j, ω) ∈ S'}))) :
    TendstoInDistribution (fun i ω => ρ.real {x | (x, ω) ∈ S i}) l
      (fun ω => ρ.real {x | (x, ω) ∈ S'}) (fun _ => μ) ν := by
  refine tendstoInDistribution_of_moments (T := ρ.real Set.univ)
    (fun i => (measurable_measure_prodMk_right (hS i)).ennreal_toReal.aemeasurable)
    (measurable_measure_prodMk_right hS').ennreal_toReal.aemeasurable
    (fun i ω => ⟨measureReal_nonneg, measureReal_mono (Set.subset_univ _)⟩)
    (fun ω => ⟨measureReal_nonneg, measureReal_mono (Set.subset_univ _)⟩) fun k => ?_
  simp only [integral_measureReal_section_pow (hS _) k, integral_measureReal_section_pow hS' k]
  have hfin : ∫⁻ _, 1 ∂(Measure.pi fun _ : Fin k => ρ) ≠ ∞ := by
    rw [lintegral_one]
    exact measure_ne_top _ _
  refine (ENNReal.tendsto_toReal (ne_top_of_le_ne_top hfin
    (lintegral_mono fun x => prob_le_one))).comp
      (tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1) (.of_forall fun i => ?_)
        (.of_forall fun i => ae_of_all _ fun x => prob_le_one) hfin (h k))
  exact measurable_measure_prodMk_left (measurableSet_forall_section (hS i) k)

end Occupation

section Windows



theorem tendstoInDistribution_of_windows [l.IsCountablyGenerated] {U : ℕ → ι → Ω → ℝ}
    {V : ℕ → Ω' → ℝ}
    (h : ∀ N, TendstoInDistribution (U N) l (V N) (fun _ => μ) ν)
    (hY : ∀ i, AEMeasurable (Y i) μ) (hV : ∀ᵐ ω ∂ν, Tendsto (fun N => V N ω) atTop (𝓝 (Z ω)))
    (htail : ∀ δ : ℝ, 0 < δ → ∀ᶠ N in atTop, ∀ᶠ i in l,
      μ.real {ω | δ < |Y i ω - U N i ω|} ≤ δ) :
    TendstoInDistribution Y l Z (fun _ => μ) ν := by
  have hZ : AEMeasurable Z ν :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun N => (h N).aemeasurable_limit) hV
  refine ⟨hY, hZ, ?_⟩
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro F ⟨M, hM⟩ ⟨L, hL⟩
  have hFm : Measurable F := hL.continuous.measurable
  have hM0 : 0 ≤ M := dist_nonneg.trans (hM 0 0)
  have hF (x : ℝ) : ‖F x‖ ≤ ‖F 0‖ + M := by
    have h1 := norm_le_norm_add_norm_sub' (F x) (F 0)
    rw [← dist_eq_norm] at h1
    linarith [hM x 0]
  have hv : Tendsto (fun N => ∫ ω, F (V N ω) ∂ν) atTop (𝓝 (∫ ω, F (Z ω) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖F 0‖ + M)
      (fun N => (hFm.comp_aemeasurable (h N).aemeasurable_limit).aestronglyMeasurable)
      (integrable_const _) (fun N => ae_of_all _ fun ω => hF _) ?_
    filter_upwards [hV] with ω hω
    exact (hL.continuous.tendsto _).comp hω
  have hu (N : ℕ) : Tendsto (fun i => ∫ ω, F (U N i ω) ∂μ) l (𝓝 (∫ ω, F (V N ω) ∂ν)) := by
    have h1 := (tendsto_iff_forall_lipschitz_integral_tendsto.1 (h N).tendsto) F ⟨M, hM⟩ ⟨L, hL⟩
    simp only [Measure.coe_toProbabilityMeasure] at h1
    rw [integral_map (h N).aemeasurable_limit hFm.aestronglyMeasurable] at h1
    refine h1.congr fun i => ?_
    exact integral_map ((h N).forall_aemeasurable i) hFm.aestronglyMeasurable
  simp only [Measure.coe_toProbabilityMeasure]
  rw [integral_map hZ hFm.aestronglyMeasurable]
  have e (i : ι) : ∫ y, F y ∂(μ.map (Y i)) = ∫ ω, F (Y i ω) ∂μ :=
    integral_map (hY i) hFm.aestronglyMeasurable
  simp only [e]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set δ := ε / (4 * (L + M + 1)) with hδ
  have hLM : (0 : ℝ) < L + M + 1 := by positivity
  have hδ0 : 0 < δ := by positivity
  have hδε : (L + M) * δ ≤ ε / 4 := by
    rw [hδ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨N, hN1, hN2⟩ := ((htail δ hδ0).and
    (Metric.tendsto_nhds.1 hv (ε / 4) (by positivity))).exists
  filter_upwards [hN1, Metric.tendsto_nhds.1 (hu N) (ε / 4) (by positivity)] with i hi1 hi2
  have iY : Integrable (fun ω => F (Y i ω)) μ :=
    .of_bound (hFm.comp_aemeasurable (hY i)).aestronglyMeasurable _ (ae_of_all _ fun ω => hF _)
  have iU : Integrable (fun ω => F (U N i ω)) μ :=
    .of_bound (hFm.comp_aemeasurable ((h N).forall_aemeasurable i)).aestronglyMeasurable _
      (ae_of_all _ fun ω => hF _)
  have h1 : dist (∫ ω, F (Y i ω) ∂μ) (∫ ω, F (U N i ω) ∂μ) ≤ (L + M) * δ := by
    have hA : NullMeasurableSet {ω | δ < |Y i ω - U N i ω|} μ :=
      nullMeasurableSet_lt aemeasurable_const (continuous_abs.measurable.comp_aemeasurable
        ((hY i).sub ((h N).forall_aemeasurable i)))
    have h2 : Integrable
        (fun ω => L * δ + {ω | δ < |Y i ω - U N i ω|}.indicator (fun _ => M) ω) μ :=
      (integrable_const _).add ((integrable_const M).indicator₀ hA)
    rw [dist_eq_norm, ← integral_sub iY iU]
    refine (norm_integral_le_of_norm_le h2 (ae_of_all _ fun ω => ?_)).trans ?_
    · rw [← dist_eq_norm]
      by_cases h3 : δ < |Y i ω - U N i ω|
      · rw [Set.indicator_of_mem (show ω ∈ {ω | δ < |Y i ω - U N i ω|} from h3)]
        exact (hM _ _).trans (le_add_of_nonneg_left (by positivity))
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | δ < |Y i ω - U N i ω|} from h3), add_zero]
        refine (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
        rw [Real.dist_eq]
        exact not_lt.1 h3
    · rw [integral_add (integrable_const _) ((integrable_const M).indicator₀ hA),
        integral_const, probReal_univ, one_smul, integral_indicator₀ hA, setIntegral_const,
        smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_right hi1 hM0]
  have h4 := dist_triangle4 (∫ ω, F (Y i ω) ∂μ) (∫ ω, F (U N i ω) ∂μ) (∫ ω, F (V N ω) ∂ν)
    (∫ ω, F (Z ω) ∂ν)
  linarith

end Windows

section HalfLine

 
theorem forall_sort_mem {k : ℕ} (x : Fin k → ℝ) (R : Set (ℝ × Ω)) :
    {ω | ∀ j, ((x ∘ Tuple.sort x) j, ω) ∈ R} = {ω | ∀ j, (x j, ω) ∈ R} := by
  ext ω
  exact (Tuple.sort x).forall_congr_right (q := fun j => (x j, ω) ∈ R)

variable {S : ι → Set (ℝ × Ω)} {S' : Set (ℝ × Ω')} {a : ℝ} {good : ℝ → Prop}






theorem tendstoInDistribution_volume_section [l.IsCountablyGenerated]
    (hS : ∀ i, MeasurableSet (S i)) (hS' : MeasurableSet S')
    (hfin : ∀ᵐ ω ∂ν, volume (Set.Ioi a ∩ {x | (x, ω) ∈ S'}) < ∞)
    (hgood : ∀ᵐ x ∂volume.restrict (Set.Ioi a), good x)
    (h : ∀ (k : ℕ) (x : Fin k → ℝ), Monotone x → (∀ j, good (x j)) →
      Tendsto (fun i => μ {ω | ∀ j, (x j, ω) ∈ S i}) l (𝓝 (ν {ω | ∀ j, (x j, ω) ∈ S'})))
    (htail : ∀ δ : ℝ, 0 < δ → ∃ T, ∀ᶠ i in l,
      μ {ω | ENNReal.ofReal δ < volume (Set.Ioi T ∩ {x | (x, ω) ∈ S i})} ≤ ENNReal.ofReal δ) :
    TendstoInDistribution (fun i ω => volume.real (Set.Ioi a ∩ {x | (x, ω) ∈ S i})) l
      (fun ω => volume.real (Set.Ioi a ∩ {x | (x, ω) ∈ S'})) (fun _ => μ) ν := by
  have hsec (i : ι) (ω : Ω) : MeasurableSet {x | (x, ω) ∈ S i} := measurable_prodMk_right (hS i)
  have hsec' (ω : Ω') : MeasurableSet {x | (x, ω) ∈ S'} := measurable_prodMk_right hS'
  have hwin (N : ℕ) : TendstoInDistribution
      (fun i ω => (volume.restrict (Set.Ioc a N)).real {x | (x, ω) ∈ S i}) l
      (fun ω => (volume.restrict (Set.Ioc a N)).real {x | (x, ω) ∈ S'}) (fun _ => μ) ν := by
    refine tendstoInDistribution_measure_section hS hS' fun k => ?_
    have h1 : ∀ᵐ x ∂volume.restrict (Set.Ioc a (N : ℝ)), good x :=
      ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Ioi_self hgood
    have h2 : ∀ᵐ x ∂(Measure.pi fun _ : Fin k => volume.restrict (Set.Ioc a (N : ℝ))),
        ∀ j, good (x j) := eventually_all.2 fun j => Measure.tendsto_eval_ae_ae.eventually h1
    filter_upwards [h2] with x hx
    have h3 := h k (x ∘ Tuple.sort x) (Tuple.monotone_sort x) fun j => hx _
    simpa only [forall_sort_mem] using h3
  refine tendstoInDistribution_of_windows hwin (fun i => ?_) ?_ fun δ hδ => ?_
  · have h1 := measurable_measure_prodMk_right (μ := volume.restrict (Set.Ioi a)) (hS i)
    have h2 : (fun ω => volume.real (Set.Ioi a ∩ {x | (x, ω) ∈ S i})) = fun ω =>
        (volume.restrict (Set.Ioi a) ((fun x => (x, ω)) ⁻¹' S i)).toReal := by
      funext ω
      rw [Measure.restrict_apply (measurable_prodMk_right (hS i)), Set.inter_comm]
      rfl
    rw [h2]
    exact h1.ennreal_toReal.aemeasurable
  · filter_upwards [hfin] with ω hω
    have h1 : Set.Ioi a ∩ {x | (x, ω) ∈ S'} = ⋃ N : ℕ, Set.Ioc a (N : ℝ) ∩ {x | (x, ω) ∈ S'} := by
      rw [← Set.iUnion_inter]
      congr 1
      ext x
      simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc, exists_and_left]
      exact ⟨fun h2 => ⟨h2, exists_nat_ge x⟩, fun h2 => h2.1⟩
    have h2 : Tendsto (fun N : ℕ => volume (Set.Ioc a (N : ℝ) ∩ {x | (x, ω) ∈ S'})) atTop
        (𝓝 (volume (Set.Ioi a ∩ {x | (x, ω) ∈ S'}))) := by
      rw [h1]
      refine tendsto_measure_iUnion_atTop fun N N' hN => ?_
      exact Set.inter_subset_inter_left _ (Set.Ioc_subset_Ioc_right (by exact_mod_cast hN))
    refine ((ENNReal.tendsto_toReal hω.ne).comp h2).congr fun N => ?_
    rw [Function.comp_apply, measureReal_restrict_apply (hsec' ω), Set.inter_comm]
    rfl
  · obtain ⟨T, hT⟩ := htail δ hδ
    filter_upwards [eventually_ge_atTop ⌈max T a⌉₊] with N hN
    have hN' : max T a ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
    filter_upwards [hT] with i hi
    refine ENNReal.toReal_le_of_le_ofReal hδ.le ((measure_mono fun ω hω => ?_).trans hi)
    by_contra h1
    have h2 : volume (Set.Ioi (N : ℝ) ∩ {x | (x, ω) ∈ S i}) ≤ ENNReal.ofReal δ :=
      (measure_mono (Set.inter_subset_inter_left _
        (Set.Ioi_subset_Ioi ((le_max_left _ _).trans hN')))).trans (not_lt.1 h1)
    have h3 : Set.Ioi a ∩ {x | (x, ω) ∈ S i} = Set.Ioc a (N : ℝ) ∩ {x | (x, ω) ∈ S i} ∪
        Set.Ioi (N : ℝ) ∩ {x | (x, ω) ∈ S i} := by
      rw [← Set.union_inter_distrib_right, Set.Ioc_union_Ioi_eq_Ioi ((le_max_right _ _).trans hN')]
    have h4 : volume.real (Set.Ioi a ∩ {x | (x, ω) ∈ S i}) =
        volume.real (Set.Ioc a (N : ℝ) ∩ {x | (x, ω) ∈ S i}) +
          volume.real (Set.Ioi (N : ℝ) ∩ {x | (x, ω) ∈ S i}) := by
      rw [h3]
      refine measureReal_union ?_ (measurableSet_Ioi.inter (hsec i ω))
        (ne_top_of_le_ne_top (by simp) (measure_mono Set.inter_subset_left))
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2)
      exact Set.disjoint_left.2 fun x hx hx' => not_lt.2 hx.1.2 hx'.1
    rw [Set.mem_ofPred_eq, measureReal_restrict_apply (hsec i ω), Set.inter_comm _ (Set.Ioc _ _),
      h4, add_sub_cancel_left, abs_of_nonneg measureReal_nonneg] at hω
    exact not_lt.2 (ENNReal.toReal_le_of_le_ofReal hδ.le h2) hω

end HalfLine

end CovarianceLoss.ExceedanceLimit

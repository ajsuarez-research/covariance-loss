import CovarianceLoss.HorizonQuantile
import CovarianceLoss.Intervention.RedrawProposition


















namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.Intervention
open scoped ENNReal Topology

universe u

section Slutsky

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ν : Measure Ω'} [IsProbabilityMeasure ν] {T L U : ℕ → Ω → ℝ}
  {Z : Ω' → ℝ} {l u : ℝ}




theorem tendsto_measure_mem_Icc_of_ae (hT : TendstoInDistribution T atTop Z (fun _ => μ) ν)
    (hL : ∀ᵐ ω ∂μ, Tendsto (fun n => L n ω) atTop (𝓝 l))
    (hU : ∀ᵐ ω ∂μ, Tendsto (fun n => U n ω) atTop (𝓝 u)) (hLm : ∀ n, AEMeasurable (L n) μ)
    (hUm : ∀ n, AEMeasurable (U n) μ) (hl : ν {ω | Z ω = l} = 0) (hu : ν {ω | Z ω = u} = 0) :
    Tendsto (fun n => μ {ω | T n ω ∈ Set.Icc (L n ω) (U n ω)}) atTop
      (𝓝 (ν {ω | Z ω ∈ Set.Icc l u})) := by
  have h1 : TendstoInMeasure μ (fun n ω => (L n ω, U n ω)) atTop fun _ => (l, u) :=
    tendstoInMeasure_of_tendsto_ae (fun n => ((hLm n).prodMk (hUm n)).aestronglyMeasurable) (by
      filter_upwards [hL, hU] with ω h1 h2 using h1.prodMk_nhds h2)
  have h2 := hT.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun z : ℝ × ℝ × ℝ => min (z.1 - z.2.1) (z.2.2 - z.1)) (by fun_prop) h1
      fun n => (hLm n).prodMk (hUm n)
  have hs (t l u : ℝ) : min (t - l) (u - t) ∈ Set.Ici (0 : ℝ) ↔ t ∈ Set.Icc l u := by
    rw [Set.mem_Ici, le_min_iff, sub_nonneg, sub_nonneg, Set.mem_Icc]
  have h3 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h2.tendsto
    (E := Set.Ici 0) (by
      rw [Measure.coe_toProbabilityMeasure, frontier_Ici,
        Measure.map_apply_of_aemeasurable h2.aemeasurable_limit (measurableSet_singleton 0)]
      refine measure_mono_null (fun ω hω => ?_) (measure_union_null hl hu)
      have h4 : min (Z ω - l) (u - Z ω) = 0 := hω
      rcases min_choice (Z ω - l) (u - Z ω) with h5 | h5
      · exact Or.inl (by rw [Set.mem_ofPred_eq]; linarith)
      · exact Or.inr (by rw [Set.mem_ofPred_eq]; linarith))
  simp only [Measure.coe_toProbabilityMeasure] at h3
  rw [Measure.map_apply_of_aemeasurable h2.aemeasurable_limit measurableSet_Ici] at h3
  refine (h3.congr fun n => ?_).trans_eq ?_
  · rw [Measure.map_apply_of_aemeasurable (h2.forall_aemeasurable n) measurableSet_Ici]
    exact congrArg μ (Set.ext fun ω => hs _ _ _)
  · exact congrArg 𝓝 (congrArg ν (Set.ext fun ω => hs _ _ _))



theorem tendsto_measure_mem_Icc_zero_of_escape
    (hT : ∀ K : ℝ, Tendsto (fun n => μ {ω | |T n ω| ≤ K}) atTop (𝓝 0))
    (hL : ∀ᵐ ω ∂μ, Tendsto (fun n => L n ω) atTop (𝓝 l))
    (hU : ∀ᵐ ω ∂μ, Tendsto (fun n => U n ω) atTop (𝓝 u)) (hLm : ∀ n, AEMeasurable (L n) μ)
    (hUm : ∀ n, AEMeasurable (U n) μ) :
    Tendsto (fun n => μ {ω | T n ω ∈ Set.Icc (L n ω) (U n ω)}) atTop (𝓝 0) := by
  have h1 := tendstoInMeasure_iff_norm.1 (tendstoInMeasure_of_tendsto_ae
    (fun n => (hLm n).aestronglyMeasurable) hL) 1 one_pos
  have h2 := tendstoInMeasure_iff_norm.1 (tendstoInMeasure_of_tendsto_ae
    (fun n => (hUm n).aestronglyMeasurable) hU) 1 one_pos
  have h3 := (hT (max |l| |u| + 1)).add (h1.add h2)
  rw [add_zero, add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
    fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (measure_union_le _ _)))
  rw [Set.mem_ofPred_eq, Set.mem_Icc] at hω
  by_cases h4 : 1 ≤ ‖L n ω - l‖
  · exact Or.inr (Or.inl h4)
  by_cases h5 : 1 ≤ ‖U n ω - u‖
  · exact Or.inr (Or.inr h5)
  refine Or.inl ?_
  rw [Real.norm_eq_abs, not_le, abs_lt] at h4 h5
  rw [Set.mem_ofPred_eq, abs_le]
  constructor
  · linarith [neg_abs_le l, le_max_left |l| |u|]
  · linarith [le_abs_self u, le_max_right |l| |u|]

end Slutsky

section Endpoints

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a B : ℝ} {f : E → ℝ}




theorem tendsto_scaled_quantile (R : HarmonicRule E a) (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) {v : ℝ} (hv : 0 < v) {x : ∀ n, Fin n → E}
    (h : Tendsto (fun n => wassersteinTwo (centredErrorLaw (R.terminalLaw f) n (x n))
      (gaussianReal 0 v.toNNReal)) atTop (𝓝 0)) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => √n * (lawQuantile (R.terminalLaw f n (x n)) p -
      ∫ y, f y ∂(R.opinion n (x n)))) atTop (𝓝 (√v * normalQuantile p)) := by
  have : ∀ n, IsMarkovKernel (R.terminalLaw f n) := R.isMarkovKernel_terminalLaw hf
  have h1 (n : ℕ) : IsProbabilityMeasure (centredErrorLaw (R.terminalLaw f) n (x n)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have h2 := tendsto_weak_of_wassersteinTwo (P := (gaussianReal 0 v.toNNReal).toProbabilityMeasure)
    (Q := fun n => (centredErrorLaw (R.terminalLaw f) n (x n)).toProbabilityMeasure) h
  have h3 := HarmonicRule.tendsto_normal_lawQuantile (Real.sqrt_pos.2 hv)
    (by simpa only [Real.sq_sqrt hv.le] using h2) hp
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Measure.coe_toProbabilityMeasure, centredErrorLaw,
    lawQuantile_rescale _ (Real.sqrt_pos.2 (Nat.cast_pos.2 hn)) _ hp,
    R.integral_terminalLaw ha hf hB]



private theorem mem_equalTailed_iff_scaled (R : HarmonicRule E a) (c : ℝ) {α : ℝ} {n : ℕ}
    (hn : 0 < n) (x : Fin n → E) :
    c ∈ equalTailed (R.terminalLaw f n x) α ↔ √n * (∫ y, f y ∂(R.opinion n x) - c) ∈
      Set.Icc (-(√n * (lawQuantile (R.terminalLaw f n x) (1 - α / 2) -
        ∫ y, f y ∂(R.opinion n x)))) (-(√n * (lawQuantile (R.terminalLaw f n x) (α / 2) -
          ∫ y, f y ∂(R.opinion n x)))) := by
  have hn' : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  rw [equalTailed, Set.mem_Icc, Set.mem_Icc, ← mul_neg, ← mul_neg, mul_le_mul_iff_right₀ hn',
    mul_le_mul_iff_right₀ hn']
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private theorem aemeasurable_neg_scaled_quantile (R : HarmonicRule E a) (hf : Measurable f)
    (P : Measure E) [IsProbabilityMeasure P] (p : ℝ) (n : ℕ) :
    AEMeasurable (fun ω : ℕ → E => -(√n * (lawQuantile (R.terminalLaw f n (samplePrefix n ω)) p -
      ∫ y, f y ∂(R.opinion n (samplePrefix n ω))))) (Measure.infinitePi fun _ : ℕ => P) := by
  have : ∀ n, IsMarkovKernel (R.terminalLaw f n) := R.isMarkovKernel_terminalLaw hf
  have h1 : Measurable fun x : Fin n → E => lawQuantile (R.terminalLaw f n x) p :=
    measurable_lawQuantile.comp (f := fun x : Fin n → E =>
      ((⟨R.terminalLaw f n x, inferInstance⟩ : ProbabilityMeasure ℝ), p))
        ((Kernel.measurable _).subtype_mk.prodMk measurable_const)
  exact (((h1.sub (R.measurable_integral_opinion hf n)).const_mul _).neg.comp
    (measurable_samplePrefix n)).aemeasurable

variable {R : HarmonicRule E a} (M : Mixture R) {m : ℕ → ℝ} (ha : 0 < a) (hm : M.WithinBudget m)
  (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
  {P : Measure E} [IsProbabilityMeasure P] (hσ : 0 < Var[f; P])

include hm hmn hB hσ ha hf




theorem ae_tendsto_scaled_quantile :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ p ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun n : ℕ => √n *
      (lawQuantile (R.terminalLaw f n (samplePrefix n ω)) p -
        ∫ y, f y ∂(R.opinion n (samplePrefix n ω)))) atTop (𝓝 (√Var[f; P] * normalQuantile p)) := by
  filter_upwards [(M.vanishes_wassersteinTwo ha hm hmn hf hB).1] with ω hω p hp
  exact tendsto_scaled_quantile R ha hf hB hσ hω hp



theorem ae_tendsto_scaled_endpoints :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n : ℕ => √n * (lawQuantile (R.terminalLaw f n (samplePrefix n ω)) (α / 2) -
        ∫ y, f y ∂(R.opinion n (samplePrefix n ω)))) atTop
          (𝓝 (-(√Var[f; P] * normalQuantile (1 - α / 2)))) ∧
      Tendsto (fun n : ℕ => √n * (lawQuantile (R.terminalLaw f n (samplePrefix n ω)) (1 - α / 2) -
        ∫ y, f y ∂(R.opinion n (samplePrefix n ω)))) atTop
          (𝓝 (√Var[f; P] * normalQuantile (1 - α / 2))) := by
  filter_upwards [ae_tendsto_scaled_quantile M ha hm hmn hf hB hσ] with ω hω α hα
  have h1 : 0 < α / 2 := by linarith [hα.1]
  have h2 : α / 2 < 1 := by linarith [hα.2]
  refine ⟨?_, hω _ ⟨by linarith, by linarith⟩⟩
  rw [normalQuantile_one_sub h1 h2, mul_neg, neg_neg]
  exact hω _ ⟨h1, h2⟩





theorem tendsto_coverage_of_tendstoInDistribution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ν : Measure Ω} [IsProbabilityMeasure ν] {Z : Ω → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hT : TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) => √n *
      (∫ y, f y ∂(R.opinion n (samplePrefix n ω)) - ∫ y, f y ∂P)) atTop Z
        (fun _ => Measure.infinitePi fun _ : ℕ => P) ν)
    (hl : ν {ω | Z ω = -(√Var[f; P] * normalQuantile (1 - α / 2))} = 0)
    (hu : ν {ω | Z ω = √Var[f; P] * normalQuantile (1 - α / 2)} = 0) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P) {ω | ∫ y, f y ∂P ∈
      equalTailed (R.terminalLaw f n (samplePrefix n ω)) α}) atTop
        (𝓝 (ν {ω | |Z ω| ≤ √Var[f; P] * normalQuantile (1 - α / 2)})) := by
  have hae := ae_tendsto_scaled_endpoints M ha hm hmn hf hB hσ
  have h1 := tendsto_measure_mem_Icc_of_ae hT
    (by filter_upwards [hae] with ω hω using (hω α hα).2.neg)
    (by filter_upwards [hae] with ω hω using (hω α hα).1.neg)
    (aemeasurable_neg_scaled_quantile R hf P (1 - α / 2))
    (aemeasurable_neg_scaled_quantile R hf P (α / 2)) hl (by simpa only [neg_neg] using hu)
  have h2 : {ω | Z ω ∈ Set.Icc (-(√Var[f; P] * normalQuantile (1 - α / 2)))
      (- -(√Var[f; P] * normalQuantile (1 - α / 2)))} =
        {ω | |Z ω| ≤ √Var[f; P] * normalQuantile (1 - α / 2)} := Set.ext fun ω => by
    simp only [neg_neg, Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact congrArg _ (Set.ext fun ω => (mem_equalTailed_iff_scaled R _ hn _).symm)




theorem tendsto_coverage_zero_of_endpoints {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hT : ∀ K : ℝ, Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P) {ω : ℕ → E | |√n *
      (∫ y, f y ∂(R.opinion n (samplePrefix n ω)) - ∫ y, f y ∂P)| ≤ K}) atTop (𝓝 0)) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P) {ω | ∫ y, f y ∂P ∈
      equalTailed (R.terminalLaw f n (samplePrefix n ω)) α}) atTop (𝓝 0) := by
  have hae := ae_tendsto_scaled_endpoints M ha hm hmn hf hB hσ
  have h1 := tendsto_measure_mem_Icc_zero_of_escape hT
    (by filter_upwards [hae] with ω hω using (hω α hα).2.neg)
    (by filter_upwards [hae] with ω hω using (hω α hα).1.neg)
    (aemeasurable_neg_scaled_quantile R hf P (1 - α / 2))
    (aemeasurable_neg_scaled_quantile R hf P (α / 2))
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact congrArg _ (Set.ext fun ω => (mem_equalTailed_iff_scaled R _ hn _).symm)

end Endpoints

section Redraw

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {Q₀ P : Measure E}
  [IsProbabilityMeasure Q₀] [IsProbabilityMeasure P] [NullSingletonClass Q₀] {f : E → ℝ} {B a : ℝ}
  {u : ℕ → ℝ} (ha : 0 < a) (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1) (hf : Measurable f)
  (hB : ∀ y, |f y| ≤ B) (hσ : 0 < Var[f; P])

include hf hB hσ




theorem redraw_ae_tendsto_scaled_endpoints
    (hmn : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, u i) / n) atTop (𝓝 0)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n : ℕ => √n * (lawQuantile ((redrawRule Q₀ ha.le h0 h1).terminalLaw f n
        (samplePrefix n ω)) (α / 2) - ∫ y, f y ∂((redrawRule Q₀ ha.le h0 h1).opinion n
          (samplePrefix n ω)))) atTop (𝓝 (-(√Var[f; P] * normalQuantile (1 - α / 2)))) ∧
      Tendsto (fun n : ℕ => √n * (lawQuantile ((redrawRule Q₀ ha.le h0 h1).terminalLaw f n
        (samplePrefix n ω)) (1 - α / 2) - ∫ y, f y ∂((redrawRule Q₀ ha.le h0 h1).opinion n
          (samplePrefix n ω)))) atTop (𝓝 (√Var[f; P] * normalQuantile (1 - α / 2))) :=
  ae_tendsto_scaled_endpoints (redrawMixture Q₀ ha.le h0 h1) ha (withinBudget_redraw Q₀ ha.le h0 h1)
    hmn hf hB hσ

variable [NullSingletonClass P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)

include hα





theorem redraw_tendsto_coverage_of_endpoints {c β : ℝ} (hβ : β = ∫ y, f y ∂Q₀ - ∫ y, f y ∂P)
    (hc : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, u i) / √n) atTop (𝓝 c)) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P) {ω | ∫ y, f y ∂P ∈
      equalTailed ((redrawRule Q₀ ha.le h0 h1).terminalLaw f n (samplePrefix n ω)) α}) atTop
        (𝓝 (ENNReal.ofReal (stdCDF (normalQuantile (1 - α / 2) - c * β / √Var[f; P]) -
          stdCDF (-normalQuantile (1 - α / 2) - c * β / √Var[f; P])))) := by
  subst hβ
  have hmn := tendsto_div_of_tendsto_div_sqrt hc
  have hv : Var[f; P].toNNReal ≠ 0 := (Real.toNNReal_pos.2 hσ).ne'
  have hs : 0 < √Var[f; P] := Real.sqrt_pos.2 hσ
  have hz : 0 < normalQuantile (1 - α / 2) := (gaussianReal_Icc_normalQuantile hα).2
  set b := c * (∫ y, f y ∂Q₀ - ∫ y, f y ∂P) with hb
  have hna := nullSingletonClass_gaussianReal (μ := b) hv
  have h2 := tendsto_coverage_of_tendstoInDistribution (redrawMixture Q₀ ha.le h0 h1) ha
    (withinBudget_redraw Q₀ ha.le h0 h1) hmn hf hB hσ hα
    (redraw_tendstoInDistribution ha h0 h1 hmn hf hB hc (HasLaw.id (μ := gaussianReal b _)))
    (measure_singleton _) (measure_singleton _)
  have h3 : {ω : ℝ | |id ω| ≤ √Var[f; P] * normalQuantile (1 - α / 2)} =
      Set.Icc (-(√Var[f; P] * normalQuantile (1 - α / 2)))
        (√Var[f; P] * normalQuantile (1 - α / 2)) := Set.ext fun ω => by
    simp only [id, Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
  rw [h3, ← ofReal_measureReal (measure_ne_top _ _), gaussianReal_real_Icc b hv
    (by nlinarith [mul_pos hs hz])] at h2
  convert h2 using 5 <;> rw [Real.coe_toNNReal _ hσ.le] <;> field_simp




theorem redraw_tendsto_coverage_zero_of_endpoints
    (hmn : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, u i) / n) atTop (𝓝 0))
    (hβ : ∫ y, f y ∂Q₀ ≠ ∫ y, f y ∂P)
    (hc : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, u i) / √n) atTop atTop) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P) {ω | ∫ y, f y ∂P ∈
      equalTailed ((redrawRule Q₀ ha.le h0 h1).terminalLaw f n (samplePrefix n ω)) α}) atTop
        (𝓝 0) :=
  tendsto_coverage_zero_of_endpoints (redrawMixture Q₀ ha.le h0 h1) ha
    (withinBudget_redraw Q₀ ha.le h0 h1) hmn hf hB hσ hα
    (tendsto_measure_escape ha h0 h1 hmn hf hB tendsto_id
      (hc.const_mul_atTop (abs_pos.2 (sub_ne_zero.2 hβ))))

end Redraw

end CovarianceLoss.PrintedSteps

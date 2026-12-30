import CovarianceLoss.GaussianInterval.LoCoupling
import CovarianceLoss.Intervention.GammaRandomMeasure





















namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Filter Set
open CovarianceLoss.Dirichlet CovarianceLoss.GaussianInterval CovarianceLoss.Intervention
open CovarianceLoss.JointPath
open scoped ENNReal Topology

 
theorem map_prod_prod_comm {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ)
    (μ₄ : Measure δ) [SFinite μ₁] [SFinite μ₂] [SFinite μ₃] [SFinite μ₄] :
    ((μ₁.prod μ₂).prod (μ₃.prod μ₄)).map (fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))) =
      (μ₁.prod μ₃).prod (μ₂.prod μ₄) := by
  have hT : Measurable fun p : (α × β) × (γ × δ) => ((p.1.1, p.2.1), (p.1.2, p.2.2)) := by
    fun_prop
  refine Measure.ext_of_lintegral _ fun h hh => ?_
  have h1 : Measurable fun p : (α × β) × (γ × δ) => h ((p.1.1, p.2.1), (p.1.2, p.2.2)) :=
    hh.comp hT
  rw [lintegral_map hh hT, lintegral_prod _ h1.aemeasurable, lintegral_prod _ hh.aemeasurable,
    lintegral_prod _ h1.lintegral_prod_right'.aemeasurable,
    lintegral_prod _ hh.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun s => ?_
  have e1 (b : β) : ∫⁻ q : γ × δ, h ((s, q.1), (b, q.2)) ∂(μ₃.prod μ₄) =
      ∫⁻ m, ∫⁻ g, h ((s, m), (b, g)) ∂μ₄ ∂μ₃ :=
    lintegral_prod _ (hh.comp (by fun_prop)).aemeasurable
  have e2 (m : γ) : ∫⁻ q : β × δ, h ((s, m), q) ∂(μ₂.prod μ₄) =
      ∫⁻ b, ∫⁻ g, h ((s, m), (b, g)) ∂μ₄ ∂μ₂ :=
    lintegral_prod _ (hh.comp (by fun_prop)).aemeasurable
  simp only [e1, e2]
  refine lintegral_lintegral_swap ?_
  exact (Measurable.lintegral_prod_right' (f := fun p : (β × γ) × δ => h ((s, p.1.2), (p.1.1, p.2)))
    (hh.comp (by fun_prop))).aemeasurable

universe u

section Bootstrap

variable {E : Type u} [MeasurableSpace E] [Nonempty E] {n : ℕ} (x : Fin n → E)



noncomputable def loBootstrap (Y : Fin n → ℝ) : ProbabilityMeasure E :=
  bootstrapMeasure x (gammaNormalized Y)

 
theorem ae_loBootstrap_eq [NeZero n] : ∀ᵐ Y ∂(unitExponentials n),
    (loBootstrap x Y : Measure E) = weightedAtoms x fun i => Y i / ∑ j, Y j := by
  have h := ae_bootstrapMeasure_eq x
  rw [← map_gammaNormalized_unitExponentials] at h
  filter_upwards [ae_of_ae_map measurable_gammaNormalized.aemeasurable h] with Y hY
  exact hY.2.2

theorem measurable_sum_loBootstrap : Measurable fun Y : Fin n → ℝ => (∑ i, Y i, loBootstrap x Y) :=
  (Finset.univ.measurable_sum fun i _ => measurable_pi_apply i).prodMk
    ((measurable_bootstrapMeasure x).comp measurable_gammaNormalized)

 
theorem map_sum_loBootstrap [StandardBorelSpace E] [NeZero n] :
    (unitExponentials n).map (fun Y => (∑ i, Y i, loBootstrap x Y)) =
      (gammaMeasure n 1).prod (stickLaw n (Nat.cast_pos.2 (NeZero.pos n)) (empiricalLaw x)) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have h1 : unitExponentials n = gammaVectorMeasure fun _ : Fin n => (1 : ℝ) := by
    rw [gammaVectorMeasure, show gammaMeasure0 1 1 = expMeasure 1 from ite_eq_right one_ne_zero,
      unitExponentials]
  have h2 := finiteGammaAggregation (fun _ : Fin n => (1 : ℝ)) fun _ => zero_le_one
  rw [FiniteGammaAggregation, show gammaTotal (fun _ : Fin n => (1 : ℝ)) = n by simp [gammaTotal],
    gammaMeasure0, ite_eq_right hn.ne'] at h2
  have := isProbabilityMeasure_gammaMeasure hn zero_lt_one
  have := isProbabilityMeasure_gammaNormalizedLaw fun _ : Fin n => zero_le_one (α := ℝ)
  have h3 : (fun Y : Fin n → ℝ => (∑ i, Y i, loBootstrap x Y)) =
      Prod.map id (bootstrapMeasure x) ∘ gammaJoint := rfl
  rw [h3, ← Measure.map_map (measurable_id.prodMap (measurable_bootstrapMeasure x))
    measurable_gammaJoint, h1, h2, ← Measure.map_prod_map _ _ measurable_id
      (measurable_bootstrapMeasure x), Measure.map_id, map_bootstrapMeasure]

end Bootstrap

variable {E : Type u} [MeasurableSpace E] (Q₀ : Measure E) [IsProbabilityMeasure Q₀] {a : ℝ}
  (ha : 0 < a) {n : ℕ} (x : Fin n → E)



noncomputable def loVariables (n : ℕ) : Measure ((Fin n → ℝ) × ℝ × ProbabilityMeasure E) :=
  (unitExponentials n).prod (gammaRandomLaw a ha Q₀)

 
noncomputable def loPosterior [Nonempty E] (t : (Fin n → ℝ) × ℝ × ProbabilityMeasure E) :
    ProbabilityMeasure E :=
  combine ((∑ i, t.1 i) / (∑ i, t.1 i + t.2.1)) (loBootstrap x t.1) t.2.2

variable [StandardBorelSpace E] [Nonempty E] [NeZero n]



theorem map_loVariables : (loVariables Q₀ ha n).map
    (fun t => ((∑ i, t.1 i) / (∑ i, t.1 i + t.2.1), loBootstrap x t.1, t.2.2)) =
      loCoupling Q₀ ha x := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have i1 := isProbabilityMeasure_gammaMeasure hn zero_lt_one
  have i2 := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  have i3 := isProbabilityMeasureBeta hn ha
  have i4 := isProbabilityMeasure_gammaMeasure (add_pos hn ha) zero_lt_one
  have i5 : IsProbabilityMeasure (unitExponentials n) := by
    unfold unitExponentials
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
    infer_instance
  have h1 : (loVariables Q₀ ha n).map
      (Prod.map (fun Y : Fin n → ℝ => (∑ i, Y i, loBootstrap x Y)) id) =
      ((gammaMeasure n 1).prod (stickLaw n hn (empiricalLaw x))).prod
        ((gammaMeasure a 1).prod (stickLaw a ha Q₀)) := by
    rw [loVariables, gammaRandomLaw, gammaMeasure0, ite_eq_right ha.ne',
      ← Measure.map_prod_map _ _ (measurable_sum_loBootstrap x) measurable_id, map_sum_loBootstrap,
      Measure.map_id]
  have h2 : ((gammaMeasure n 1).prod (gammaMeasure a 1)).map (fun p => p.1 / (p.1 + p.2)) =
      betaMeasure n a := by
    have h := map_gammaPairSumRatio0 hn.le ha.le (add_pos hn ha)
    rw [gammaMeasure0, gammaMeasure0, gammaMeasure0, betaMeasure0, ite_eq_right hn.ne',
      ite_eq_right ha.ne', ite_eq_right (add_pos hn ha).ne', ite_eq_right hn.ne',
      ite_eq_right ha.ne'] at h
    have h3 := congrArg (Measure.map Prod.snd) h
    rw [Measure.map_map measurable_snd measurable_gammaPairSumRatio] at h3
    have h4 := Measure.snd_prod (μ := gammaMeasure (n + a) 1) (ν := betaMeasure n a)
    rw [Measure.snd] at h4
    rw [h4] at h3
    exact h3
  have m1 : Measurable (Prod.map (fun Y : Fin n → ℝ => (∑ i, Y i, loBootstrap x Y))
      (id : ℝ × ProbabilityMeasure E → _)) := (measurable_sum_loBootstrap x).prodMap measurable_id
  have m2 : Measurable fun p : (ℝ × ProbabilityMeasure E) × (ℝ × ProbabilityMeasure E) =>
      ((p.1.1, p.2.1), (p.1.2, p.2.2)) := by fun_prop
  have m3 : Measurable fun p : ℝ × ℝ => p.1 / (p.1 + p.2) := by fun_prop
  have h5 : (fun t : (Fin n → ℝ) × ℝ × ProbabilityMeasure E =>
      ((∑ i, t.1 i) / (∑ i, t.1 i + t.2.1), loBootstrap x t.1, t.2.2)) =
      Prod.map (fun p : ℝ × ℝ => p.1 / (p.1 + p.2)) id ∘
        (fun p : (ℝ × ProbabilityMeasure E) × (ℝ × ProbabilityMeasure E) =>
          ((p.1.1, p.2.1), (p.1.2, p.2.2))) ∘
          Prod.map (fun Y : Fin n → ℝ => (∑ i, Y i, loBootstrap x Y)) id := rfl
  rw [h5, ← Measure.map_map (m3.prodMap measurable_id) (m2.comp m1), ← Measure.map_map m2 m1, h1,
    map_prod_prod_comm, ← Measure.map_prod_map _ _ m3 measurable_id, h2, Measure.map_id, loCoupling]

omit [StandardBorelSpace E] [NeZero n] in
theorem measurable_loWeight : Measurable fun t : (Fin n → ℝ) × ℝ × ProbabilityMeasure E =>
    ((∑ i, t.1 i) / (∑ i, t.1 i + t.2.1), loBootstrap x t.1, t.2.2) := by
  have h1 := (measurable_sum_loBootstrap x).comp
    (measurable_fst : Measurable (Prod.fst : (Fin n → ℝ) × ℝ × ProbabilityMeasure E → _))
  exact (h1.fst.div (h1.fst.add measurable_snd.fst)).prodMk (h1.snd.prodMk measurable_snd.snd)



theorem map_loPosterior [TopologicalSpace E] [PolishSpace E] [BorelSpace E] :
    (loVariables Q₀ ha n).map (loPosterior x) =
      (HarmonicRule.polyaRule Q₀ ha).occupationPosterior n x := by
  have h : Measurable fun t : ℝ × ProbabilityMeasure E × ProbabilityMeasure E =>
      combine t.1 t.2.1 t.2.2 :=
    measurable_combine measurable_fst measurable_snd.fst measurable_snd.snd
  rw [← map_combine_loCoupling Q₀ ha x, ← map_loVariables Q₀ ha x,
    Measure.map_map h (measurable_loWeight x)]
  rfl

 
theorem ae_loWeight : ∀ᵐ t ∂(loVariables Q₀ ha n),
    (0 < (∑ i, t.1 i) / (∑ i, t.1 i + t.2.1) ∧ (∑ i, t.1 i) / (∑ i, t.1 i + t.2.1) < 1) ∧
      ∀ A : Set E, (scaledMeasure t.2).real A = t.2.1 * (t.2.2 : Measure E).real A := by
  set x : Fin n → E := fun _ => Classical.arbitrary E
  have h1 := ae_open_loCoupling Q₀ ha x
  rw [← map_loVariables Q₀ ha x] at h1
  have := isProbabilityMeasure_gammaRandomLaw ha Q₀
  have h2 : ∀ᵐ t ∂(loVariables Q₀ ha n), 0 < t.2.1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_fst_pos_gammaRandomLaw ha Q₀)
  filter_upwards [ae_of_ae_map (measurable_loWeight x).aemeasurable h1, h2] with t ht1 ht2
  refine ⟨ht1, fun A => ?_⟩
  rw [Measure.real, scaledMeasure_apply, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht2.le]
  rfl



theorem ae_loPosterior_eq : ∀ᵐ t ∂(loVariables Q₀ ha n), ∀ A : Set E,
    (loPosterior x t : Measure E).real A =
      ((scaledMeasure t.2).real A + (∑ i, t.1 i) * (loBootstrap x t.1 : Measure E).real A) /
        ((scaledMeasure t.2).real univ + ∑ i, t.1 i) := by
  filter_upwards [ae_loWeight Q₀ ha] with t ht A
  have h1 := cell_combine A _ ht.1 (loBootstrap x t.1) t.2.2
  have h2 : ∑ i, t.1 i + t.2.1 ≠ 0 := by
    intro h
    have h3 := ht.1.1
    rw [h, div_zero] at h3
    exact lt_irrefl _ h3
  rw [ht.2 A, ht.2 univ, probReal_univ, mul_one, add_comm t.2.1 (∑ i, t.1 i)]
  refine h1.trans ?_
  simp only [cell]
  field_simp
  ring



theorem ae_abs_loPosterior_sub_le : ∀ᵐ t ∂(loVariables Q₀ ha n), ∀ A : Set E,
    |√n * ((loPosterior x t : Measure E).real A - (empiricalLaw x).real A) -
        √n * ((loBootstrap x t.1 : Measure E).real A - (empiricalLaw x).real A)| ≤
      (scaledMeasure t.2).real univ * √n / ((scaledMeasure t.2).real univ + ∑ i, t.1 i) := by
  filter_upwards [ae_loWeight Q₀ ha] with t ht A
  have h1 := abs_cell_combine_sub_le ht.1 (loBootstrap x t.1) t.2.2 A
  have h2 : ∑ i, t.1 i + t.2.1 ≠ 0 := by
    intro h
    have h3 := ht.1.1
    rw [h, div_zero] at h3
    exact lt_irrefl _ h3
  rw [ht.2 univ, probReal_univ, mul_one, ← mul_sub, sub_sub_sub_cancel_right, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), add_comm t.2.1, mul_comm t.2.1, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (h1.trans_eq ?_) (Real.sqrt_nonneg _)
  field_simp
  ring

 
theorem ae_iSup_loPosterior_sub_le (Q₀ : Measure ℝ) [IsProbabilityMeasure Q₀] {a : ℝ} (ha : 0 < a)
    {n : ℕ} [NeZero n] (x : Fin n → ℝ) : ∀ᵐ t ∂(loVariables Q₀ ha n),
      ⨆ s : ℝ, |√n * ((loPosterior x t : Measure ℝ).real (Iic s) - (empiricalLaw x).real (Iic s)) -
          √n * ((loBootstrap x t.1 : Measure ℝ).real (Iic s) - (empiricalLaw x).real (Iic s))| ≤
        (scaledMeasure t.2).real univ * √n / ((scaledMeasure t.2).real univ + ∑ i, t.1 i) := by
  filter_upwards [ae_abs_loPosterior_sub_le Q₀ ha x] with t ht
  exact ciSup_le fun s => ht (Iic s)

end CovarianceLoss.PrintedSteps

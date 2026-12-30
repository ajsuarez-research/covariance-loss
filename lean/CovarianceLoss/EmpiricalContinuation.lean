import CovarianceLoss.EmpiricalMartingale
import CovarianceLoss.IntegrableContinuation
import Mathlib.Probability.StrongLaw

open MeasureTheory ProbabilityTheory Filter Topology Finset
open CovarianceLoss.JointPath

namespace CovarianceLoss.GaussianInterval

universe u

variable {E X : Type u} [MeasurableSpace E] [MeasurableSpace X] [StandardBorelSpace E] [Nonempty E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Φ : E → H} {B : ℝ}

theorem continuation_residuals (q : (k : ℕ) → Kernel (History X E k) E)
    [∀ k, IsMarkovKernel (q k)] (x : X) (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) :
    ∀ᵐ y ∂continuation q x,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ •
        ∑ i ∈ range n, (Φ (y i) - ∫ z, Φ z ∂q i (withStart x i y))) atTop (𝓝 0) := by
  let μ := continuation q x
  let ℱ := futureFiltration E x
  let U := fun (i : ℕ) (y : ℕ → E) ↦ Φ (y i)
  let V := fun i y ↦ ∫ z, Φ z ∂q i (withStart x i y)
  let S := fun n y ↦ ∑ i ∈ range n, (U i y - V i y)
  have he (n : ℕ) (y : ℕ → E) : S (n + 1) y - S n y = U n y - V n y := by
    simp only [S, sum_range_succ, add_sub_cancel_left]
  have hV (i : ℕ) : StronglyMeasurable[ℱ i] (V i) :=
    (hΦ.integral_kernel (κ := q i)).comp_measurable (Measurable.of_comap_le le_rfl)
  have hVb (i : ℕ) (y : ℕ → E) : ‖V i y‖ ≤ B := by
    unfold V
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ hB)).trans (by simp)
  suffices BoundedMartingale μ ℱ S (fun _ ↦ 2 * B) from this.ae_average
  constructor
  · exact ae_of_all _ fun y ↦ by simp [S]
  · intro n
    refine Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ ?_
    have hin := mem_range.mp hi
    have hm : Measurable[ℱ n] (withStart x n : (ℕ → E) → _) :=
      Measurable.of_comap_le le_rfl
    exact (hΦ.comp_measurable ((measurable_pi_apply (⟨i, hin⟩ : Fin n)).comp
      (measurable_snd.comp hm))).sub ((hV i).mono (ℱ.mono hin.le))
  · intro n
    refine ae_of_all _ fun y ↦ ?_
    rw [he, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hB (y n)) (hVb n y))
  · intro n
    have hu : Integrable (U n) μ :=
      Integrable.of_bound (hΦ.comp_measurable (measurable_pi_apply n)).aestronglyMeasurable B
        (ae_of_all _ fun y ↦ hB (y n))
    have hv : Integrable (V n) μ :=
      Integrable.of_bound ((hV n).mono (ℱ.le n)).aestronglyMeasurable B (ae_of_all _ (hVb n))
    have hu' : μ[U n | ℱ n] =ᵐ[μ] V n := by
      have h₁ := condExp_ae_eq_integral_condDistrib (measurable_withStart x n)
        (measurable_pi_apply n).aemeasurable hΦ hu
      have h₂ := ae_of_ae_map (measurable_withStart x n).aemeasurable
        ((hasCondDistrib_iff_condDistrib_ae_eq (measurable_withStart x n).aemeasurable
          (measurable_pi_apply n).aemeasurable).mp (continuation_draw q x n))
      filter_upwards [h₁, h₂] with y hy hz
      exact hy.trans (congrArg (fun p : Measure E ↦ ∫ z, Φ z ∂p) hz)
    simp_rw [he]
    refine (condExp_sub hu hv (ℱ n)).trans ?_
    rw [condExp_of_stronglyMeasurable (ℱ.le n) (hV n) hv]
    filter_upwards [hu'] with y hy
    simp [hy]

theorem HarmonicRule.ae_empirical_future {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) :
    ∀ᵐ y ∂continuation (R.future n) x,
      Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ • ∑ i ∈ range k, Φ (y i)) atTop
        (𝓝 (R.terminalFeature Φ n x y)) := by
  have hi : Integrable Φ (R.opinion n x) :=
    Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  filter_upwards [continuation_residuals (R.future n) x hΦ hB,
    R.tendsto_terminalFeature ha n x hΦ hi] with y hs ht
  have h := hs.add ht.cesaro_smul
  simpa only [Finset.sum_sub_distrib, smul_sub, sub_add_cancel, zero_add] using h

def joinedPath {n : ℕ} (x : Fin n → E) (y : ℕ → E) (i : ℕ) :=
  if h : i < n then x ⟨i, h⟩ else y (i - n)

omit [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] in
theorem joinedPath_tail {n : ℕ} (x : Fin n → E) (y : ℕ → E) (i : ℕ) :
    joinedPath x y (n + i) = y i := by
  simp [joinedPath]

omit [StandardBorelSpace E] [Nonempty E] in
theorem measurable_joinedPath (n : ℕ) :
    Measurable (fun p : (Fin n → E) × (ℕ → E) ↦ joinedPath p.1 p.2) := by
  refine Measurable.of_eval fun i ↦ ?_
  by_cases hi : i < n
  · simp only [joinedPath, hi]
    exact (measurable_pi_apply (⟨i, hi⟩ : Fin n)).comp measurable_fst
  · simp only [joinedPath, hi]
    exact (measurable_pi_apply (i - n)).comp measurable_snd

omit [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] in
theorem tendsto_average_joinedPath {n : ℕ} (x : Fin n → E) (y : ℕ → E) {u : H}
    (h : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ • ∑ i ∈ range k, Φ (y i)) atTop (𝓝 u)) :
    Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ • ∑ i ∈ range k, Φ (joinedPath x y i)) atTop (𝓝 u) := by
  rw [← tendsto_add_atTop_iff_nat n]
  let c := ∑ i ∈ range n, Φ (joinedPath x y i)
  have h₀ : Tendsto (fun k : ℕ ↦ ((k + n : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat (f := fun k ↦ (k : ℝ)⁻¹) n).mpr
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have he := (h₀.smul (tendsto_const_nhds (x := c))).add
    ((tendsto_natCast_div_add_atTop (n : ℝ)).smul h)
  rw [zero_smul, one_smul, zero_add] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (k : ℝ) ≠ 0 := by positivity
  simp only [Nat.add_comm k n, sum_range_add, joinedPath_tail, smul_add, smul_smul, Nat.cast_add]
  rw [add_comm (n : ℝ), show (k : ℝ) / (k + (n : ℝ)) * (k : ℝ)⁻¹ =
    (k + (n : ℝ))⁻¹ by field_simp]

theorem HarmonicRule.ae_empirical_joined {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) :
    ∀ᵐ y ∂continuation (R.future n) x,
      Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ • ∑ i ∈ range k, Φ (joinedPath x y i)) atTop
        (𝓝 (R.terminalFeature Φ n x y)) := by
  filter_upwards [R.ae_empirical_future ha n x hΦ hB] with y hy
  exact tendsto_average_joinedPath x y hy

noncomputable def empiricalFeature (Φ : E → H) : (ℕ → E) → H :=
  let f := fun (k : ℕ) (y : ℕ → E) ↦ (k : ℝ)⁻¹ • ∑ i ∈ range k, Φ (y i)
  {y | ∃ u, Tendsto (fun k ↦ f k y) atTop (𝓝 u)}.indicator
    (fun y ↦ limUnder atTop (fun k ↦ f k y))

omit [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] in
theorem empiricalFeature_eq {y : ℕ → E} {u : H}
    (hy : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ • ∑ i ∈ range k, Φ (y i)) atTop (𝓝 u)) :
    empiricalFeature Φ y = u := by
  unfold empiricalFeature
  exact (Set.indicator_of_mem (show y ∈ {z : ℕ → E | ∃ v,
    Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ • ∑ i ∈ range k, Φ (z i)) atTop (𝓝 v)}
    from ⟨u, hy⟩) _).trans hy.limUnder_eq

omit [StandardBorelSpace E] [Nonempty E] in
theorem stronglyMeasurable_empiricalFeature [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (hΦ : StronglyMeasurable Φ) :
    StronglyMeasurable (empiricalFeature Φ) := by
  have hm (k : ℕ) : StronglyMeasurable (fun y : ℕ → E ↦
      (k : ℝ)⁻¹ • ∑ i ∈ range k, Φ (y i)) :=
    (Finset.stronglyMeasurable_fun_sum _ (fun i _ ↦
      hΦ.comp_measurable (measurable_pi_apply i))).const_smul _
  exact (StronglyMeasurable.limUnder hm).indicator
    (measurableSet_exists_tendsto fun k ↦ (hm k).measurable)

theorem HarmonicRule.empiricalFeature_eq_terminal {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) :
    empiricalFeature Φ ∘ joinedPath x =ᵐ[continuation (R.future n) x] R.terminalFeature Φ n x := by
  filter_upwards [R.ae_empirical_joined ha n x hΦ hB] with y hy
  exact empiricalFeature_eq hy

omit [StandardBorelSpace E] [Nonempty E] in
theorem empiricalFeature_iid [MeasurableSpace H] [BorelSpace H]
    (P : Measure E) [IsProbabilityMeasure P] (hΦ : Measurable Φ) (hi : Integrable Φ P) :
    ∀ᵐ y ∂Measure.infinitePi (fun _ : ℕ ↦ P),
      Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ • ∑ i ∈ range k, Φ (y i)) atTop (𝓝 (∫ z, Φ z ∂P)) ∧
      empiricalFeature Φ y = ∫ z, Φ z ∂P := by
  let μ := Measure.infinitePi (fun _ : ℕ ↦ P)
  let Z := fun (i : ℕ) (y : ℕ → E) ↦ Φ (y i)
  have he (i : ℕ) : IdentDistrib (Z i) Φ μ P := by
    have hp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) i
    have hx : IdentDistrib (Function.eval i) id μ P :=
      ⟨hp.measurable.aemeasurable, measurable_id.aemeasurable, hp.map_eq.trans Measure.map_id.symm⟩
    exact hx.comp hΦ
  have hind : iIndepFun Z μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ P) (X := fun _ ↦ Φ) (fun _ ↦ hΦ)
  have hs := strong_law_ae Z ((he 0).integrable_iff.mpr hi) (fun _ _ hij ↦ hind.indepFun hij)
    (fun i ↦ (he i).trans (he 0).symm)
  rw [(he 0).integral_eq] at hs
  filter_upwards [hs] with y hy
  exact ⟨hy, empiricalFeature_eq hy⟩

end CovarianceLoss.GaussianInterval

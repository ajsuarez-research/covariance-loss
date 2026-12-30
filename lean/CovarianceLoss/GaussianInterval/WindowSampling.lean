import CovarianceLoss.GaussianInterval.WindowCounts










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.Interior
open HarmonicRule (cellCount)
open scoped ENNReal NNReal Topology

universe u

section Law

variable {k : ℕ}

theorem categorical_singleton (w : Fin k → ℝ) (j : Fin k) :
    categorical w {j} = ENNReal.ofReal (w j) := by
  have h (i : Fin k) : ENNReal.ofReal (w i) * Measure.dirac (id i) {j} =
      if i = j then ENNReal.ofReal (w i) else 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton j)]
    by_cases hi : i = j
    · rw [ite_eq_left hi, indicator_of_mem (show id i ∈ ({j} : Set (Fin k)) from hi), Pi.one_apply,
        mul_one]
    · rw [ite_eq_right hi, indicator_of_notMem (show id i ∉ ({j} : Set (Fin k)) from hi), mul_zero]
  simp only [categorical, weightedAtoms, sum_apply, smul_apply, smul_eq_mul, h]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j)]

instance isFiniteMeasure_categorical (w : Fin k → ℝ) : IsFiniteMeasure (categorical w) :=
  ⟨by
    simp only [categorical, weightedAtoms, sum_apply, smul_apply, smul_eq_mul]
    exact ENNReal.sum_lt_top.2 fun i _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (measure_lt_top _ _)⟩



noncomputable def multinomialLaw (n : ℕ) (w : Fin k → ℝ) : Measure (Fin k → ℕ) :=
  (Measure.pi fun _ : Fin n => categorical w).map fun z => cellCount id z

theorem lintegral_multinomialLaw (n : ℕ) (w : Fin k → ℝ) (g : (Fin k → ℕ) → ℝ≥0∞) :
    ∫⁻ r, g r ∂(multinomialLaw n w) =
      ∑ z : Fin n → Fin k, g (cellCount id z) * ∏ i, ENNReal.ofReal (w (z i)) := by
  rw [multinomialLaw, lintegral_map (measurable_of_countable g) (measurable_of_finite _),
    lintegral_fintype]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Measure.pi_singleton]
  simp only [categorical_singleton]

end Law

section Counts

variable {J : ℕ}



theorem multinomialCharFun_eq (n : ℕ) (w v : Fin (J + 1) → ℝ) : multinomialCharFun n w v =
    ∫ r, Complex.exp (((∑ j, v j * (√n * ((r j : ℝ) / n - w j)) : ℝ) : ℂ) * Complex.I)
      ∂(multinomialLaw n w) := by
  rw [multinomialLaw, integral_map (measurable_of_finite _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable, multinomialCharFun]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have h1 : ∑ i, v (z i) = ∑ j, (cellCount id z j : ℝ) * v j := sum_comp_eq_sum_cellCount z id v
  have h2 : √n * ((n : ℝ)⁻¹ * ∑ i, v (z i) - ∑ j, w j * v j) =
      ∑ j, v j * (√n * ((cellCount id z j : ℝ) / n - w j)) := by
    rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [h2]

variable {E : Type u} [MeasurableSpace E] {c : E → Fin (J + 1)}

theorem cellVector_nonneg (c : E → Fin (J + 1)) (m : ProbabilityMeasure E) (j : Fin (J + 1)) :
    0 ≤ cellVector c m j := measureReal_nonneg

theorem sum_cellVector (hc : Measurable c) (m : ProbabilityMeasure E) :
    ∑ j, cellVector c m j = 1 := by
  have h := integral_comp_cell (m : Measure E) hc fun _ => (1 : ℝ)
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  exact h.symm

 
theorem map_cell_eq_categorical (hc : Measurable c) (m : ProbabilityMeasure E) :
    (m : Measure E).map c = categorical (cellVector c m) := by
  refine Measure.ext_of_singleton fun j => ?_
  rw [Measure.map_apply hc (measurableSet_singleton j), categorical_singleton]
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

 
theorem variance_comp_cell (P : Measure E) [IsProbabilityMeasure P] (hc : Measurable c)
    (v : Fin (J + 1) → ℝ) :
    Var[fun y => v (c y); P] = cellForm (fun j => P.real (c ⁻¹' {j})) v := by
  have hm : Measurable fun y => v (c y) := (measurable_of_finite v).comp hc
  have hb (y : E) : |v (c y)| ≤ ∑ j, |v j| :=
    Finset.single_le_sum (f := fun j => |v j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (c y))
  rw [variance_eq_sub (memLp_two_of_abs_le hm hb), cellForm]
  simp only [Pi.pow_apply]
  rw [integral_comp_cell P hc v, integral_comp_cell P hc fun j => v j ^ 2]

variable [StandardBorelSpace E] [Nonempty E]

 
theorem map_labels (hc : Measurable c) (m : ProbabilityMeasure E) (n : ℕ) :
    (drawSequence E m).map (fun y (i : Fin n) => c (samplePrefix n y i)) =
      Measure.pi fun _ : Fin n => categorical (cellVector c m) := by
  have h1 : Measurable fun (x : Fin n → E) (i : Fin n) => c (x i) :=
    Measurable.of_eval fun i => hc.comp (measurable_pi_apply i)
  have h2 := Measure.map_map (μ := drawSequence E m) h1 (measurable_samplePrefix n)
  have h3 : (fun (x : Fin n → E) (i : Fin n) => c (x i)) ∘ samplePrefix n =
      fun y (i : Fin n) => c (samplePrefix n y i) := rfl
  rw [h3] at h2
  rw [← h2, drawSequence_apply, map_samplePrefix, Measure.pi_map_pi fun _ => hc.aemeasurable]
  simp only [map_cell_eq_categorical hc]



theorem map_cellCount_drawSequence (hc : Measurable c) (m : ProbabilityMeasure E) (n : ℕ) :
    (drawSequence E m).map (fun y => cellCount c (samplePrefix n y)) =
      multinomialLaw n (cellVector c m) := by
  have h1 : Measurable fun y : ℕ → E => fun i : Fin n => c (samplePrefix n y i) :=
    Measurable.of_eval fun i =>
      hc.comp ((measurable_pi_apply i).comp (measurable_samplePrefix n))
  have h2 := Measure.map_map (μ := drawSequence E m)
    (measurable_of_finite fun z : Fin n → Fin (J + 1) => cellCount id z) h1
  rw [multinomialLaw, ← map_labels hc m n, h2]
  rfl

 
theorem integral_window_eq_multinomialCharFun (hc : Measurable c) (m : ProbabilityMeasure E)
    (n : ℕ) (v : Fin (J + 1) → ℝ) :
    ∫ y, Complex.exp ((samplingError (m : Measure E) (fun e => v (c e)) (samplePrefix n y) : ℝ) *
      Complex.I) ∂(drawSequence E m) = multinomialCharFun n (cellVector c m) v := by
  have h1 : Measurable fun y : ℕ → E => fun i : Fin n => c (samplePrefix n y i) :=
    Measurable.of_eval fun i =>
      hc.comp ((measurable_pi_apply i).comp (measurable_samplePrefix n))
  rw [multinomialCharFun, ← map_labels hc m n, integral_map h1.aemeasurable
    (measurable_of_finite _).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [samplingError, empMean]
  rw [integral_comp_cell (m : Measure E) hc v]
  rfl

end Counts

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a) {P : Measure E} [IsProbabilityMeasure P]
  {J : ℕ} {c : E → Fin (J + 1)}





theorem lintegral_latentLaw_cells (hc : Measurable c) (n : ℕ)
    {G : (Fin n → E) × (Fin (J + 1) → ℝ) × (Fin (J + 1) → ℕ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ p, G (p.1, cellVector c p.2.1, cellCount c (samplePrefix n p.2.2)) ∂(latentLaw Q₀ ha P n) =
      ∫⁻ x, ∫⁻ w, ∫⁻ r, G (x, w, r) ∂(multinomialLaw n w)
        ∂(gammaNormalizedLaw fun j => a * Q₀.real (c ⁻¹' {j}) + cellCount c x j)
          ∂(Measure.pi fun _ : Fin n => P) := by
  have hcount : Measurable fun y : ℕ → E => cellCount c (samplePrefix n y) := by
    have h1 : Measurable fun y : ℕ → E => fun i : Fin n => c (samplePrefix n y i) :=
      Measurable.of_eval fun i =>
        hc.comp ((measurable_pi_apply i).comp (measurable_samplePrefix n))
    exact (measurable_of_finite fun z : Fin n → Fin (J + 1) => cellCount id z).comp h1
  have hm : Measurable fun p : (Fin n → E) × ProbabilityMeasure E × (ℕ → E) =>
      G (p.1, cellVector c p.2.1, cellCount c (samplePrefix n p.2.2)) :=
    hG.comp (measurable_fst.prodMk (((measurable_cellVector hc).comp measurable_snd.fst).prodMk
      (hcount.comp measurable_snd.snd)))
  rw [latentLaw, Measure.lintegral_compProd hm]
  refine lintegral_congr fun x => ?_
  have hx : Measurable fun p : ProbabilityMeasure E × (ℕ → E) =>
      G (x, cellVector c p.1, cellCount c (samplePrefix n p.2)) := hm.comp measurable_prodMk_left
  rw [Kernel.lintegral_compProd _ _ _ hx, ← map_cellVector_latent Q₀ ha hc n x]
  have hΨ : Measurable fun w : Fin (J + 1) → ℝ => ∫⁻ r, G (x, w, r) ∂(multinomialLaw n w) := by
    simp only [lintegral_multinomialLaw]
    refine Finset.measurable_fun_sum _ fun z _ => Measurable.mul ?_ ?_
    · exact hG.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    · exact Finset.measurable_fun_prod _ fun i _ =>
        ENNReal.measurable_ofReal.comp (measurable_pi_apply _)
  rw [lintegral_map hΨ (measurable_cellVector hc)]
  refine lintegral_congr fun m => ?_
  rw [← map_cellCount_drawSequence hc m n, lintegral_map (measurable_of_countable _) hcount]
  rfl

end HarmonicRule

end CovarianceLoss.GaussianInterval

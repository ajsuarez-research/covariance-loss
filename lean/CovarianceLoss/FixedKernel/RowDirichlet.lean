import CovarianceLoss.CellStreams.ContinuationSplit
import CovarianceLoss.CellStreams.PredictiveStreams
import CovarianceLoss.FixedKernel.Rows
import CovarianceLoss.GaussianInterval.EmpiricalUrn














namespace CovarianceLoss.FixedKernel

open MeasureTheory ProbabilityTheory
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.Dirichlet
open scoped ENNReal

universe u

section Push

variable {E S : Type*} [MeasurableSpace E] [MeasurableSpace S]

theorem cellVector_pushProbability {J : Type*} [MeasurableSpace J] [MeasurableSingletonClass J]
    {c : S → J} (hc : Measurable c) {ρ : E → S} (hρ : Measurable ρ) (m : ProbabilityMeasure E) :
    cellVector c (pushProbability hρ m) = cellVector (c ∘ ρ) m := by
  funext j
  change ((m : Measure E).map ρ).real (c ⁻¹' {j}) = (m : Measure E).real ((c ∘ ρ) ⁻¹' {j})
  rw [Measure.real, Measure.map_apply hρ (hc (measurableSet_singleton j)), Set.preimage_comp]
  rfl

 
theorem map_pushProbability_stickLaw [StandardBorelSpace S] [Nonempty S] {s : ℝ} (hs : 0 < s)
    (q : Measure E) [IsProbabilityMeasure q] {ρ : E → S} (hρ : Measurable ρ) :
    (stickLaw s hs q).map (pushProbability hρ) = stickLaw s hs (q.map ρ) := by
  refine law_eq_of_partitions fun I c hc => ?_
  have h : cellVector c ∘ pushProbability hρ = cellVector (c ∘ ρ) :=
    funext fun m => cellVector_pushProbability hc hρ m
  rw [Measure.map_map (measurable_cellVector hc) (measurable_pushProbability hρ), h,
    map_cellVector_stickLaw hs q (hc.comp hρ), map_cellVector_stickLaw hs (q.map ρ) hc]
  refine congrArg gammaNormalizedLaw (funext fun j => ?_)
  rw [Measure.real, Measure.real, Measure.map_apply hρ (hc (measurableSet_singleton j)),
    Set.preimage_comp]

theorem measure_eq_of_smul_eq {c : ℝ≥0∞} (h0 : c ≠ 0) (h1 : c ≠ ⊤) {μ ν : Measure E}
    (h : c • μ = c • ν) : μ = ν := by
  have h2 := congrArg (fun ρ : Measure E => c⁻¹ • ρ) h
  simpa only [smul_smul, ENNReal.inv_mul_cancel h0 h1, one_smul] using h2

end Push

section RowMix

variable {E : Type u} [MeasurableSpace E] (K : Kernel E E) [IsMarkovKernel K]

 
noncomputable def rowMix (m : ProbabilityMeasure E) : ProbabilityMeasure E :=
  ⟨K ∘ₘ (m : Measure E), inferInstance⟩

theorem measurable_rowMix : Measurable (rowMix K) :=
  ((Measure.measurable_bind' K.measurable).comp measurable_subtypeVal).subtype_mk



noncomputable def rowStickLaw (s : ℝ) (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q] :
    Measure (ProbabilityMeasure E) := (stickLaw s hs q).map (rowMix K)

instance isProbabilityMeasure_rowStickLaw (s : ℝ) (hs : 0 < s) (q : Measure E)
    [IsProbabilityMeasure q] : IsProbabilityMeasure (rowStickLaw K s hs q) := by
  unfold rowStickLaw
  infer_instance

theorem rowStickLaw_congr {s r : ℝ} {hs : 0 < s} {hr : 0 < r} {q p : Measure E}
    [IsProbabilityMeasure q] [IsProbabilityMeasure p] (h : s = r) (hq : q = p) :
    rowStickLaw K s hs q = rowStickLaw K r hr p := by
  subst h
  subst hq
  rfl

omit [IsMarkovKernel K] in
 
theorem comp_rawStick (ω : ℕ → ℝ × E) :
    K ∘ₘ rawStick ω = Measure.sum fun k => stickWeight ω k • K (ω k).2 := by
  ext s hs
  rw [Measure.bind_apply hs K.aemeasurable, rawStick, lintegral_sum_measure,
    Measure.sum_apply _ hs]
  refine tsum_congr fun k => ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ (K.measurable_coe hs), smul_apply]

omit [IsMarkovKernel K] in
 
theorem ae_rawStick_univ {s : ℝ} (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q] :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => (betaMeasure s 1).prod q),
      rawStick ω Set.univ = 1 := by
  have := isProbabilityMeasureBeta hs (zero_lt_one' ℝ)
  set P := Measure.infinitePi fun _ : ℕ => (betaMeasure s 1).prod q with hP
  have h1 : P.map (fun ω => (ω 0).1) = betaMeasure s 1 := by
    have h2 : P.map (fun ω => ω 0) = (betaMeasure s 1).prod q :=
      Measure.infinitePi_map_eval (fun _ : ℕ => (betaMeasure s 1).prod q) 0
    have h3 := Measure.map_map (μ := P) measurable_fst
      (show Measurable fun ω : ℕ → ℝ × E => ω 0 from measurable_pi_apply 0)
    rw [h2] at h3
    exact h3.symm.trans Measure.fst_prod
  have hw : ∀ᵐ ω ∂P, (ω 0).1 < 1 := by
    refine ae_of_ae_map (p := fun r => r < 1) (measurable_pi_apply 0).fst.aemeasurable ?_
    rw [h1]
    exact (beta_open_interval _ _).mono fun _ hx => hx.2
  exact rawStick_mass_one (iid_shift _) hw




theorem rowStickLaw_eq_series {s : ℝ} (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q] :
    rowStickLaw K s hs q =
        (Measure.infinitePi fun _ : ℕ => (betaMeasure s 1).prod q).map (rowMix K ∘ stick) ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => (betaMeasure s 1).prod q),
        (rowMix K (stick ω) : Measure E) =
          Measure.sum fun k => stickWeight ω k • K (ω k).2 := by
  have := isProbabilityMeasureBeta hs (zero_lt_one' ℝ)
  refine ⟨?_, ?_⟩
  · rw [rowStickLaw, stickLaw, Measure.map_map (measurable_rowMix K) measurable_stick]
  · filter_upwards [ae_rawStick_univ hs q] with ω hω
    rw [← comp_rawStick, ← stick_eq hω]
    rfl

variable [StandardBorelSpace E] [Nonempty E]

 
noncomputable def barycenter (π : ProbabilityMeasure (ProbabilityMeasure E)) :
    ProbabilityMeasure E := ⟨evaluation E ∘ₘ (π : Measure (ProbabilityMeasure E)), inferInstance⟩

omit [StandardBorelSpace E] [Nonempty E] in
theorem measurable_barycenter : Measurable (barycenter (E := E)) :=
  ((Measure.measurable_bind' (evaluation E).measurable).comp measurable_subtypeVal).subtype_mk

omit [StandardBorelSpace E] [Nonempty E] in
theorem rowMix_eq_barycenter (m : ProbabilityMeasure E) :
    rowMix K m = barycenter (pushProbability (measurable_row (K := K)) m) := by
  refine Subtype.ext ?_
  change K ∘ₘ (m : Measure E) = evaluation E ∘ₘ ((m : Measure E).map (row K))
  rw [Measure.bind_map measurable_row.aemeasurable (evaluation E).aemeasurable]
  rfl



theorem rowStickLaw_eq_of_map_row {s : ℝ} (hs : 0 < s) {q p : Measure E} [IsProbabilityMeasure q]
    [IsProbabilityMeasure p] (h : q.map (row K) = p.map (row K)) :
    rowStickLaw K s hs q = rowStickLaw K s hs p := by
  have := probabilityMeasure_standardBorel E
  have hne : Nonempty (ProbabilityMeasure E) := ⟨⟨q, inferInstance⟩⟩
  have key (r : Measure E) [IsProbabilityMeasure r] : rowStickLaw K s hs r =
      (stickLaw s hs (r.map (row K))).map barycenter := by
    rw [← map_pushProbability_stickLaw hs r (measurable_row (K := K)),
      Measure.map_map measurable_barycenter (measurable_pushProbability _), rowStickLaw]
    exact congrArg (fun g => (stickLaw s hs r).map g) (funext (rowMix_eq_barycenter K))
  rw [key q, key p, stickLaw_congr rfl h]

 
noncomputable def rowStickKernel {H : Type*} [MeasurableSpace H] (s : ℝ) (hs : 0 < s)
    (κ : Kernel H E) [IsMarkovKernel κ] : Kernel H (ProbabilityMeasure E) :=
  (stickKernel s hs κ).map (rowMix K)

theorem rowStickKernel_apply {H : Type*} [MeasurableSpace H] {s : ℝ} (hs : 0 < s)
    (κ : Kernel H E) [IsMarkovKernel κ] (h : H) :
    rowStickKernel K s hs κ h = rowStickLaw K s hs (κ h) := by
  rw [rowStickKernel, Kernel.map_apply _ (measurable_rowMix K), stickKernel_apply, rowStickLaw]

instance isMarkovKernel_rowStickKernel {H : Type*} [MeasurableSpace H] (s : ℝ) (hs : 0 < s)
    (κ : Kernel H E) [IsMarkovKernel κ] : IsMarkovKernel (rowStickKernel K s hs κ) :=
  ⟨fun h => by rw [rowStickKernel_apply]; infer_instance⟩

end RowMix

section Conjugacy

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {K : Kernel E E}
  [IsMarkovKernel K] {s : ℝ}

 
noncomputable def atomUpdate (s : ℝ) (q : Measure E) : Kernel E E where
  toFun y := ENNReal.ofReal (s / (s + 1)) • q + ENNReal.ofReal (1 / (s + 1)) • Measure.dirac y
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [add_apply, smul_apply, smul_eq_mul]
    exact measurable_const.add
      (((Measure.measurable_coe hA).comp Measure.measurable_dirac).const_mul _)

omit [StandardBorelSpace E] [Nonempty E] in
theorem atomUpdate_apply (q : Measure E) (y : E) : atomUpdate s q y =
    ENNReal.ofReal (s / (s + 1)) • q + ENNReal.ofReal (1 / (s + 1)) • Measure.dirac y := rfl

omit [StandardBorelSpace E] [Nonempty E] in
theorem smul_atomUpdate (hs : 0 < s) (q : Measure E) (y : E) :
    ENNReal.ofReal (s + 1) • atomUpdate s q y = ENNReal.ofReal s • q + Measure.dirac y := by
  have h : 0 < s + 1 := by positivity
  rw [atomUpdate_apply, smul_add, smul_smul, smul_smul, ← ENNReal.ofReal_mul h.le,
    ← ENNReal.ofReal_mul h.le, mul_div_cancel₀ _ h.ne', mul_div_cancel₀ _ h.ne',
    ENNReal.ofReal_one, one_smul]

omit [StandardBorelSpace E] [Nonempty E] in
theorem isMarkovKernel_atomUpdate (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q] :
    IsMarkovKernel (atomUpdate s q) := by
  refine ⟨fun y => ⟨?_⟩⟩
  have h : 0 < s + 1 := by positivity
  rw [atomUpdate_apply]
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div, div_self h.ne',
    ENNReal.ofReal_one]

omit [StandardBorelSpace E] [Nonempty E] in
theorem map_row_eq_dirac {y : E} (h : ∀ᵐ w ∂K y, K w = K y) :
    (K y).map (row K) = Measure.dirac (row K y) := by
  have h1 : row K =ᵐ[K y] fun _ => row K y := by
    filter_upwards [h] with w hw
    exact Subtype.ext hw
  rw [Measure.map_congr h1, Measure.map_const, measure_univ, one_smul]




theorem lintegral_row_conjugacy (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q]
    (hq : K ∘ₘ q = q) (hK : ∀ x, K ∘ₘ K x = K x) {U : Kernel E E} [IsMarkovKernel U]
    (hU : ∀ y, ENNReal.ofReal (s + 1) • U y = ENNReal.ofReal s • q + K y)
    {f : E → ProbabilityMeasure E → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ m, ∫⁻ y, f y m ∂(m : Measure E) ∂(rowStickLaw K s hs q) =
      ∫⁻ y, ∫⁻ m, f y m ∂(rowStickLaw K (s + 1) (by positivity) (U y)) ∂q := by
  have hs1 : 0 < s + 1 := by positivity
  have := isMarkovKernel_atomUpdate hs q
  have hK1 := measurable_rowMix K
  have hg1 : Measurable fun m : ProbabilityMeasure E => ∫⁻ y, f y m ∂(m : Measure E) :=
    Measurable.lintegral_kernel_prod_right' (κ := evaluation E) (hf.comp measurable_swap)
  have hg2 (m : ProbabilityMeasure E) : Measurable fun y => f y m :=
    hf.comp (measurable_id.prodMk measurable_const)
  have hg3 (y : E) : Measurable fun m => f y m := hf.comp measurable_prodMk_left
  have hf1 : Measurable fun p : (E × ProbabilityMeasure E) × E => f p.2 (rowMix K p.1.2) :=
    hf.comp (measurable_snd.prodMk (hK1.comp measurable_fst.snd))
  have hf2 : Measurable (Function.uncurry fun (z : E) (m : ProbabilityMeasure E) =>
      ∫⁻ y, f y (rowMix K m) ∂(K z)) :=
    Measurable.lintegral_kernel_prod_right' (κ := K.comap Prod.fst measurable_fst) hf1
  have hG : Measurable fun y => ∫⁻ m, f y m ∂(rowStickLaw K (s + 1) hs1 (U y)) := by
    have h1 : Measurable fun y => ∫⁻ m, f y m ∂(rowStickKernel K (s + 1) hs1 U y) :=
      Measurable.lintegral_kernel_prod_right' (κ := rowStickKernel K (s + 1) hs1 U) hf
    simpa only [rowStickKernel_apply] using h1
  have hrow := ae_row_eq hq hK
  have h1 : ∫⁻ m, ∫⁻ y, f y m ∂(m : Measure E) ∂(rowStickLaw K s hs q) =
      ∫⁻ m, ∫⁻ z, ∫⁻ y, f y (rowMix K m) ∂(K z) ∂(m : Measure E) ∂(stickLaw s hs q) := by
    rw [rowStickLaw, lintegral_map hg1 hK1]
    refine lintegral_congr fun m => ?_
    exact Measure.lintegral_bind K.aemeasurable (hg2 _).aemeasurable
  rw [h1, lintegral_conjugacy hs q (U := atomUpdate s q) (smul_atomUpdate hs q) hf2]
  have h2 : ∀ᵐ z ∂q, ∫⁻ m, ∫⁻ y, f y (rowMix K m) ∂(K z)
      ∂(stickLaw (s + 1) hs1 (atomUpdate s q z)) =
        ∫⁻ y, ∫⁻ m, f y m ∂(rowStickLaw K (s + 1) hs1 (U y)) ∂(K z) := by
    filter_upwards [hrow] with z hz
    have h3 : Measurable (Function.uncurry fun (m : ProbabilityMeasure E) (y : E) =>
        f y (rowMix K m)) := hf.comp (measurable_snd.prodMk (hK1.comp measurable_fst))
    rw [lintegral_lintegral_swap h3.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [hz] with y hy
    have h4 : (atomUpdate s q z).map (row K) = (U y).map (row K) := by
      have h5 : (K y).map (row K) = Measure.dirac (row K z) := by
        rw [hy]
        exact map_row_eq_dirac hz
      refine measure_eq_of_smul_eq (ENNReal.ofReal_pos.2 hs1).ne' ENNReal.ofReal_ne_top ?_
      rw [← Measure.map_smul, ← Measure.map_smul, smul_atomUpdate hs, hU,
        Measure.map_add _ _ measurable_row, Measure.map_add _ _ measurable_row, h5,
        Measure.map_dirac' measurable_row]
      all_goals exact measurable_row.aemeasurable
    rw [← rowStickLaw_eq_of_map_row K hs1 h4, rowStickLaw, lintegral_map (hg3 y) hK1]
  rw [lintegral_congr_ae h2, ← Measure.lintegral_bind K.aemeasurable (by
    rw [hq]
    exact hG.aemeasurable), hq]

end Conjugacy

end CovarianceLoss.FixedKernel

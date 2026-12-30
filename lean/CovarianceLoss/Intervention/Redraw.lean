import CovarianceLoss.Intervention.PolicyRule













namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal

universe u

section FixedKernels

variable {E : Type u} [MeasurableSpace E] (Q₀ : Measure E) (a : ℝ)
  (K : ∀ n, Kernel ((Fin n → E) × E) E)



noncomputable def kernelOpinion : ∀ n, Kernel (Fin n → E) E
  | 0 => Kernel.const _ Q₀
  | n + 1 => blend (fun _ => (a + n + 1)⁻¹) measurable_const
      ((kernelOpinion n).comap (fun x => (Fin.init x : Fin n → E)) (Policy.measurable_init n))
      ((K n).comap (fun x => ((Fin.init x : Fin n → E), x (Fin.last n)))
        ((Policy.measurable_init n).prodMk (measurable_pi_apply _)))

theorem kernelOpinion_zero (x : Fin 0 → E) : kernelOpinion Q₀ a K 0 x = Q₀ := by
  rw [kernelOpinion, Kernel.const_apply]

theorem kernelOpinion_succ (n : ℕ) (x : Fin (n + 1) → E) :
    kernelOpinion Q₀ a K (n + 1) x =
      ENNReal.ofReal (1 - (a + n + 1)⁻¹) • kernelOpinion Q₀ a K n (Fin.init x) +
        ENNReal.ofReal (a + n + 1)⁻¹ • K n (Fin.init x, x (Fin.last n)) := by
  rw [kernelOpinion, blend_apply, Kernel.comap_apply, Kernel.comap_apply]

variable {a} [IsProbabilityMeasure Q₀]

theorem isMarkovKernel_kernelOpinion (ha : 0 ≤ a) (hM : ∀ n, IsMarkovKernel (K n)) :
    ∀ n, IsMarkovKernel (kernelOpinion Q₀ a K n)
  | 0 => by
    rw [kernelOpinion]
    infer_instance
  | n + 1 => by
    have := isMarkovKernel_kernelOpinion ha hM n
    have := hM n
    rw [kernelOpinion]
    exact isMarkovKernel_blend _ (fun _ => (Policy.gain_mem ha n).1)
      (fun _ => (Policy.gain_mem ha n).2) _ _

 
noncomputable def kernelRule (ha : 0 ≤ a) (hM : ∀ n, IsMarkovKernel (K n))
    (hK : ∀ n x, (K n).sectR x ∘ₘ kernelOpinion Q₀ a K n x = kernelOpinion Q₀ a K n x) :
    HarmonicRule E a where
  opinion := kernelOpinion Q₀ a K
  smoothing := K
  markov_opinion := isMarkovKernel_kernelOpinion Q₀ K ha hM
  markov_smoothing := hM
  invariant := hK
  update n x y := by
    rw [kernelOpinion, blend_apply, Kernel.comap_apply, Kernel.comap_apply, Fin.init_snoc,
      Fin.snoc_last]

end FixedKernels

section Redraw

variable {E : Type u} [MeasurableSpace E] [MeasurableEq E] (Q₀ : Measure E)

 
theorem measurableSet_observed (n : ℕ) :
    MeasurableSet {z : (Fin n → E) × E | z.2 ∈ Set.range z.1} := by
  have h : {z : (Fin n → E) × E | z.2 ∈ Set.range z.1} = ⋃ i, {z | z.1 i = z.2} := by
    ext z
    simp
  rw [h]
  exact MeasurableSet.iUnion fun i =>
    measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst) measurable_snd

open Classical in


noncomputable def redraw (n : ℕ) : Kernel ((Fin n → E) × E) E :=
  Kernel.piecewise (measurableSet_observed n) (keepNext E n) (Kernel.const _ Q₀)

variable {n : ℕ} {x : Fin n → E} {y : E}

theorem redraw_of_mem (h : y ∈ Set.range x) : redraw Q₀ n (x, y) = Measure.dirac y := by
  classical
  rw [redraw, Kernel.piecewise_apply]
  exact (ite_eq_left (show (x, y) ∈ {z : (Fin n → E) × E | z.2 ∈ Set.range z.1} from h)).trans
    (keepNext_apply n _)

theorem redraw_of_notMem (h : y ∉ Set.range x) : redraw Q₀ n (x, y) = Q₀ := by
  classical
  rw [redraw, Kernel.piecewise_apply]
  exact (ite_eq_right (show (x, y) ∉ {z : (Fin n → E) × E | z.2 ∈ Set.range z.1} from h)).trans
    (Kernel.const_apply _ _)

variable [IsProbabilityMeasure Q₀]

instance (n : ℕ) : IsMarkovKernel (redraw Q₀ n) := by
  classical
  rw [redraw]
  infer_instance

 
theorem redraw_comp [NullSingletonClass Q₀] {q : Measure E} {c : ℝ≥0∞} {w : Fin n → ℝ≥0∞}
    (hq : q = c • Q₀ + ∑ i, w i • Measure.dirac (x i)) : (redraw Q₀ n).sectR x ∘ₘ q = q := by
  ext s hs
  have hm : Measurable fun y => (redraw Q₀ n).sectR x y s := Kernel.measurable_coe _ hs
  have h1 : ∫⁻ y, (redraw Q₀ n).sectR x y s ∂Q₀ = Q₀ s := by
    have h : ∀ᵐ y ∂Q₀, (redraw Q₀ n).sectR x y s = Q₀ s := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((Set.finite_range x).measure_zero Q₀)]
        with y hy
      rw [Kernel.sectR_apply, redraw_of_notMem Q₀ hy]
    rw [lintegral_congr_ae h, lintegral_const, measure_univ, mul_one]
  have h2 (i : Fin n) : ∫⁻ y, (redraw Q₀ n).sectR x y s ∂(w i • Measure.dirac (x i)) =
      (w i • Measure.dirac (x i) : Measure E) s := by
    rw [lintegral_smul_measure, lintegral_dirac' _ hm, Kernel.sectR_apply,
      redraw_of_mem Q₀ ⟨i, rfl⟩, smul_apply]
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), hq, lintegral_add_measure,
    lintegral_smul_measure, h1, lintegral_finsetSum_measure, add_apply, smul_apply,
    sum_apply]
  simp only [h2]

 
noncomputable def redrawStep (u : ℕ → ℝ) (n : ℕ) : Kernel ((Fin n → E) × E) E :=
  blend (fun _ => u n) measurable_const (keepNext E n) (redraw Q₀ n)

omit [IsProbabilityMeasure Q₀] in
theorem redrawStep_apply (u : ℕ → ℝ) (n : ℕ) (x : Fin n → E) (y : E) :
    redrawStep Q₀ u n (x, y) = ENNReal.ofReal (1 - u n) • Measure.dirac y +
      ENNReal.ofReal (u n) • redraw Q₀ n (x, y) := by
  rw [redrawStep, blend_apply, keepNext_apply]

omit [IsProbabilityMeasure Q₀] in
 
theorem exists_redraw_atoms (a : ℝ) (u : ℕ → ℝ) (n : ℕ) (x : Fin n → E) :
    ∃ (c : ℝ≥0∞) (w : Fin n → ℝ≥0∞), kernelOpinion Q₀ a (redrawStep Q₀ u) n x =
      c • Q₀ + ∑ i, w i • Measure.dirac (x i) := by
  induction n with
  | zero => exact ⟨1, fun _ => 0, by rw [kernelOpinion_zero]; simp⟩
  | succ n ih =>
    obtain ⟨c, w, h⟩ := ih (Fin.init x)
    set g := ENNReal.ofReal (1 - (a + n + 1)⁻¹)
    set g' := ENNReal.ofReal (a + n + 1)⁻¹
    by_cases hx : x (Fin.last n) ∈ Set.range (Fin.init x : Fin n → E)
    · refine ⟨g * c, Fin.snoc (fun i => g * w i)
        (g' * ENNReal.ofReal (1 - u n) + g' * ENNReal.ofReal (u n)), ?_⟩
      rw [kernelOpinion_succ, h, redrawStep_apply, redraw_of_mem Q₀ hx, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, smul_add, smul_smul, smul_sum, add_smul,
        Fin.init]
      abel
    · refine ⟨g * c + g' * ENNReal.ofReal (u n), Fin.snoc (fun i => g * w i)
        (g' * ENNReal.ofReal (1 - u n)), ?_⟩
      rw [kernelOpinion_succ, h, redrawStep_apply, redraw_of_notMem Q₀ hx, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, smul_add, smul_smul, smul_sum, add_smul,
        Fin.init]
      abel

variable [NullSingletonClass Q₀] {a : ℝ} (ha : 0 ≤ a) {u : ℕ → ℝ} (h0 : ∀ i, 0 ≤ u i)
  (h1 : ∀ i, u i ≤ 1)

 
noncomputable def redrawRule : HarmonicRule E a :=
  kernelRule Q₀ (redrawStep Q₀ u) ha
    (fun n => isMarkovKernel_blend measurable_const (fun _ => h0 n) (fun _ => h1 n) _ _)
    fun n x => by
      obtain ⟨c, w, h⟩ := exists_redraw_atoms Q₀ a u n x
      refine comp_eq_of_mixture ((redraw Q₀ n).sectR x) (h0 n) (h1 n) (redraw_comp Q₀ h)
        fun y => ?_
      rw [Kernel.sectR_apply, redrawStep_apply, Kernel.sectR_apply]

theorem redrawRule_opinion (n : ℕ) :
    (redrawRule Q₀ ha h0 h1).opinion n = kernelOpinion Q₀ a (redrawStep Q₀ u) n :=
  rfl

 
noncomputable def redrawMixture : Mixture (redrawRule Q₀ ha h0 h1) where
  weight i _ := u i
  kernel := redraw Q₀
  markov_kernel := inferInstance
  measurable_weight _ := measurable_const
  weight_nonneg i _ := h0 i
  weight_le_one i _ := h1 i
  invariant n x := by
    obtain ⟨c, w, h⟩ := exists_redraw_atoms Q₀ a u n x
    exact redraw_comp Q₀ h
  smoothing_eq n x y := redrawStep_apply Q₀ u n x y

 
theorem redrawMixture_used (n : ℕ) (x : Fin n → E) :
    (redrawMixture Q₀ ha h0 h1).used n x = ∑ i ∈ range n, u i := by
  rw [Mixture.used, Finset.sum_range]
  rfl

theorem withinBudget_redraw :
    (redrawMixture Q₀ ha h0 h1).WithinBudget fun n => ∑ i ∈ range n, u i :=
  fun n x => (redrawMixture_used Q₀ ha h0 h1 n x).le



theorem redraw_forecast {n : ℕ} {x : Fin n → E} (hx : Function.Injective x) :
    ENNReal.ofReal (a + n) • (redrawRule Q₀ ha h0 h1).opinion n x =
      ENNReal.ofReal (a + ∑ i ∈ range n, u i) • Q₀ +
        ∑ i : Fin n, ENNReal.ofReal (1 - u i) • Measure.dirac (x i) := by
  induction n with
  | zero => rw [redrawRule_opinion, kernelOpinion_zero]; simp
  | succ n ih =>
    have hinit : Function.Injective (Fin.init x : Fin n → E) :=
      hx.comp (Fin.castSucc_injective n)
    have hlast : x (Fin.last n) ∉ Set.range (Fin.init x : Fin n → E) := by
      rintro ⟨i, hi⟩
      exact (Fin.castSucc_lt_last i).ne (hx hi)
    have hn : 0 < a + n + 1 := by positivity
    have h2 : ENNReal.ofReal (a + (n + 1 : ℕ)) * ENNReal.ofReal (1 - (a + n + 1)⁻¹) =
        ENNReal.ofReal (a + n) := by
      rw [← ENNReal.ofReal_mul (by positivity), Nat.cast_succ, ← add_assoc, mul_sub,
        mul_inv_cancel₀ hn.ne', mul_one, add_sub_cancel_right]
    have h3 : ENNReal.ofReal (a + (n + 1 : ℕ)) * ENNReal.ofReal (a + n + 1)⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), Nat.cast_succ, ← add_assoc,
        mul_inv_cancel₀ hn.ne', ENNReal.ofReal_one]
    have h4 : ENNReal.ofReal (a + ∑ i ∈ range (n + 1), u i) =
        ENNReal.ofReal (a + ∑ i ∈ range n, u i) + ENNReal.ofReal (u n) := by
      rw [sum_range_succ, ← add_assoc,
        ENNReal.ofReal_add (add_nonneg ha (sum_nonneg fun i _ => h0 i)) (h0 n)]
    have h5 := ih hinit
    rw [redrawRule_opinion] at h5 ⊢
    rw [kernelOpinion_succ, smul_add, smul_smul, smul_smul, h2, h3, one_smul, h5,
      redrawStep_apply, redraw_of_notMem Q₀ hlast, Fin.sum_univ_castSucc, h4, add_smul]
    simp only [Fin.init, Fin.val_castSucc, Fin.val_last]
    abel

 
theorem redraw_integral {f : E → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B) {n : ℕ}
    {x : Fin n → E} (hx : Function.Injective x) :
    (a + n) * ∫ y, f y ∂((redrawRule Q₀ ha h0 h1).opinion n x) =
      (a + ∑ i ∈ range n, u i) * ∫ y, f y ∂Q₀ + ∑ i : Fin n, (1 - u i) * f (x i) := by
  have hi (q : Measure E) [IsFiniteMeasure q] : Integrable f q :=
    Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)
  have h2 := congrArg (fun q : Measure E => ∫ y, f y ∂q) (redraw_forecast Q₀ ha h0 h1 hx)
  have hsum : 0 ≤ a + ∑ i ∈ range n, u i := add_nonneg ha (sum_nonneg fun i _ => h0 i)
  have h3 (i : Fin n) : Integrable f (ENNReal.ofReal (1 - u i) • Measure.dirac (x i)) :=
    (hi _).smul_measure ENNReal.ofReal_ne_top
  rw [integral_smul_measure, integral_add_measure ((hi _).smul_measure ENNReal.ofReal_ne_top)
    (integrable_finsetSum_measure.2 fun i _ => h3 i), integral_smul_measure,
    integral_finsetSum_measure fun i _ => h3 i, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal hsum] at h2
  simp only [integral_smul_measure, integral_dirac' _ _ hf.stronglyMeasurable, smul_eq_mul] at h2
  rw [h2]
  congr 1
  exact sum_congr rfl fun i _ => by rw [ENNReal.toReal_ofReal (sub_nonneg.2 (h1 i))]



theorem redraw_centering {f : E → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B) (r : ℝ)
    {n : ℕ} {x : Fin n → E} (hx : Function.Injective x) :
    (a + n) * (∫ y, f y ∂((redrawRule Q₀ ha h0 h1).opinion n x) - empMean f n x) =
      a * (∫ y, f y ∂Q₀ - empMean f n x) + (∫ y, f y ∂Q₀ - r) * ∑ i ∈ range n, u i -
        ∑ i : Fin n, u i * (f (x i) - r) := by
  have h2 : (n : ℝ) * empMean f n x = ∑ i, f (x i) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [empMean, mul_inv_cancel_left₀ (by exact_mod_cast hn.ne')]
  have h3 : ∑ i ∈ range n, u i = ∑ i : Fin n, u i := Finset.sum_range u
  rw [mul_sub, redraw_integral Q₀ ha h0 h1 hf hB hx, add_mul a (n : ℝ), h2, h3]
  simp only [sub_mul, mul_sub, sum_sub_distrib, one_mul, ← sum_mul]
  ring

end Redraw

end CovarianceLoss.Intervention

import CovarianceLoss.Intervention.CountableState










namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

universe u

section Thinning

variable {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]



noncomputable def thin (H : Kernel (X × E) E) [IsSFiniteKernel H] (f : X × E → E → ℝ≥0∞) :
    Kernel (X × E) E :=
  H.withDensity f + (Kernel.deterministic Prod.snd measurable_snd).withDensity
    fun p _ => 1 - ∫⁻ z, f p z ∂(H p)

variable (H : Kernel (X × E) E) [IsSFiniteKernel H] {f : X × E → E → ℝ≥0∞}
  (hf : Measurable (Function.uncurry f))

include hf

theorem thin_apply (p : X × E) : thin H f p =
    (H p).withDensity (f p) + (1 - ∫⁻ z, f p z ∂(H p)) • Measure.dirac p.2 := by
  have h1 : Measurable (Function.uncurry fun (p : X × E) (_ : E) => 1 - ∫⁻ z, f p z ∂(H p)) :=
    (measurable_const.sub hf.lintegral_kernel_prod_right).comp measurable_fst
  rw [thin, add_apply, Kernel.withDensity_apply _ hf, Kernel.withDensity_apply _ h1,
    withDensity_const, Kernel.deterministic_apply]

theorem isMarkovKernel_thin (h : ∀ p, ∫⁻ z, f p z ∂(H p) ≤ 1) : IsMarkovKernel (thin H f) := by
  refine ⟨fun p => ⟨?_⟩⟩
  rw [thin_apply H hf, add_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_apply, measure_univ, smul_eq_mul, mul_one, add_tsub_cancel_of_le (h p)]

end Thinning

section Moves

variable {X E : Type*} [MeasurableSpace X] [MeasurableSpace E] [MeasurableEq E]
  (K : Kernel (X × E) E) [IsMarkovKernel K] {v : X → ℝ≥0∞}

 
noncomputable def moveDensity (v : X → ℝ≥0∞) (p : X × E) : E → ℝ≥0∞ :=
  ({p.2}ᶜ : Set E).indicator fun _ => (v p.1)⁻¹

theorem measurable_moveDensity (hv : Measurable v) :
    Measurable (Function.uncurry (moveDensity (E := E) v)) := by
  have h : MeasurableSet {q : (X × E) × E | q.2 ≠ q.1.2} :=
    (measurableSet_eq_fun measurable_snd (measurable_snd.comp measurable_fst)).compl
  exact ((hv.comp (measurable_fst.comp measurable_fst)).inv).indicator h

omit [IsMarkovKernel K] in
theorem lintegral_moveDensity (v : X → ℝ≥0∞) (p : X × E) :
    ∫⁻ z, moveDensity v p z ∂(K p) = (v p.1)⁻¹ * K p {p.2}ᶜ :=
  lintegral_indicator_const (measurableSet_singleton _).compl _

omit [IsMarkovKernel K] in
theorem lintegral_moveDensity_le (h : ∀ p, K p {p.2}ᶜ ≤ v p.1) (p : X × E) :
    ∫⁻ z, moveDensity v p z ∂(K p) ≤ 1 := by
  rw [lintegral_moveDensity]
  exact (mul_le_mul_of_nonneg_left (h p) zero_le).trans (ENNReal.inv_mul_le_one _)



noncomputable def moves (v : X → ℝ≥0∞) : Kernel (X × E) E :=
  thin K (moveDensity v)

theorem moves_apply (hv : Measurable v) (p : X × E) : moves K v p =
    (v p.1)⁻¹ • (K p).restrict {p.2}ᶜ + (1 - (v p.1)⁻¹ * K p {p.2}ᶜ) • Measure.dirac p.2 := by
  rw [moves, thin_apply K (measurable_moveDensity hv), lintegral_moveDensity, moveDensity,
    withDensity_indicator (measurableSet_singleton _).compl, withDensity_const]

theorem isMarkovKernel_moves (hv : Measurable v) (h : ∀ p, K p {p.2}ᶜ ≤ v p.1) :
    IsMarkovKernel (moves K v) :=
  isMarkovKernel_thin K (measurable_moveDensity hv) (lintegral_moveDensity_le K h)

 
theorem eq_mixture_moves (hv : Measurable v) (h : ∀ p, K p {p.2}ᶜ ≤ v p.1) (h1 : ∀ x, v x ≤ 1)
    (p : X × E) : K p = (1 - v p.1) • Measure.dirac p.2 + v p.1 • moves K v p := by
  have hc := h1 p.1
  have hm := h p
  have hct : v p.1 ≠ ∞ := (hc.trans_lt ENNReal.one_lt_top).ne
  have hcancel {t : ℝ≥0∞} (ht : t ≤ v p.1) : v p.1 * ((v p.1)⁻¹ * t) = t := by
    rcases eq_or_ne (v p.1) 0 with h0 | h0
    · rw [h0, nonpos_iff_eq_zero] at ht
      rw [h0, ht, mul_zero, mul_zero]
    · rw [← mul_assoc, ENNReal.mul_inv_cancel h0 hct, one_mul]
  have hy : MeasurableSet ({p.2} : Set E) := measurableSet_singleton _
  ext s hs
  have h2 : K p (s ∩ {p.2}ᶜ) ≤ v p.1 := (measure_mono Set.inter_subset_right).trans hm
  have h3 : K p s = K p (s ∩ {p.2}ᶜ) + (1 - K p {p.2}ᶜ) * s.indicator 1 p.2 := by
    rw [← measure_inter_add_sdiff s hy.compl, Set.sdiff_compl]
    congr 1
    by_cases hp : p.2 ∈ s
    · rw [Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.2 hp),
        Set.indicator_of_mem hp, Pi.one_apply, mul_one, ← prob_compl_eq_one_sub hy.compl,
        compl_compl]
    · rw [Set.inter_singleton_eq_empty.2 hp, Set.indicator_of_notMem hp, measure_empty, mul_zero]
  rw [moves_apply K hv, h3]
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.restrict_apply hs,
    Measure.dirac_apply' _ hs]
  rw [mul_add, hcancel h2, ← mul_assoc, ENNReal.mul_sub (fun _ _ => hct), mul_one, hcancel hm,
    add_left_comm, ← add_mul, tsub_add_tsub_cancel hc hm]

omit [MeasurableEq E] in


theorem comp_eq_of_eq_mixture {q : Measure E} [IsFiniteMeasure q] {K M : Kernel E E} {c : ℝ≥0∞}
    (hc : c ≤ 1) (hKq : K ∘ₘ q = q)
    (hK : ∀ y, K y = (1 - c) • Measure.dirac y + c • M y)
    (h0 : c = 0 → ∀ y, M y = Measure.dirac y) : M ∘ₘ q = q := by
  have hct : c ≠ ∞ := (hc.trans_lt ENNReal.one_lt_top).ne
  ext s hs
  have h3 : ∫⁻ y, (Measure.dirac y : Measure E) s ∂q = q s := by
    simp only [Measure.dirac_apply' _ hs]
    exact lintegral_indicator_one hs
  rw [Measure.bind_apply hs M.aemeasurable]
  rcases eq_or_ne c 0 with hc0 | hc0
  · simp only [h0 hc0, h3]
  have h4 : Measurable fun y : E => (Measure.dirac y : Measure E) s :=
    (Measure.measurable_coe hs).comp Measure.measurable_dirac
  have h5 : (1 - c) * q s + c * ∫⁻ y, M y s ∂q = (1 - c) * q s + c * q s := by
    rw [← add_mul, tsub_add_cancel_of_le hc, one_mul]
    nth_rw 3 [← hKq]
    rw [Measure.bind_apply hs K.aemeasurable]
    simp only [hK, add_apply, smul_apply, smul_eq_mul]
    rw [lintegral_add_left (h4.const_mul _), lintegral_const_mul _ h4,
      lintegral_const_mul _ (M.measurable_coe hs), h3]
  have h6 : (1 - c) * q s ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top) (measure_ne_top q s)
  exact (ENNReal.mul_right_inj hc0 hct).1 ((ENNReal.add_right_inj h6).1 h5)

end Moves

section Mixtures

variable {E : Type u} [MeasurableSpace E]



noncomputable def Mixture.ofMoves [MeasurableEq E] {a : ℝ} (R : HarmonicRule E a) (w : Weights E)
    (h : ∀ i x y, R.smoothing i (x, y) {y}ᶜ ≤ ENNReal.ofReal (w.toFun i x)) : Mixture R where
  weight := w.toFun
  kernel i := moves (R.smoothing i) fun x => ENNReal.ofReal (w.toFun i x)
  markov_kernel i := isMarkovKernel_moves _ (w.measurable i).ennreal_ofReal fun p => h i p.1 p.2
  measurable_weight := w.measurable
  weight_nonneg := w.nonneg
  weight_le_one := w.le_one
  invariant i x := by
    have h1 (x : Fin i → E) : ENNReal.ofReal (w.toFun i x) ≤ 1 :=
      ENNReal.ofReal_le_one.2 (w.le_one i x)
    refine comp_eq_of_eq_mixture (h1 x) (R.invariant i x) (fun y => ?_) fun h0 y => ?_
    · exact eq_mixture_moves (R.smoothing i) (w.measurable i).ennreal_ofReal (fun p => h i p.1 p.2)
        h1 (x, y)
    · rw [Kernel.sectR_apply, moves_apply _ (w.measurable i).ennreal_ofReal]
      have h2 : R.smoothing i (x, y) {y}ᶜ = 0 := nonpos_iff_eq_zero.1 ((h i x y).trans h0.le)
      simp only [h2, mul_zero, tsub_zero, one_smul]
      rw [Measure.restrict_eq_zero.2 h2, smul_zero, zero_add]
  smoothing_eq i x y := by
    rw [ENNReal.ofReal_sub 1 (w.nonneg i x), ENNReal.ofReal_one]
    exact eq_mixture_moves (R.smoothing i) (w.measurable i).ennreal_ofReal (fun p => h i p.1 p.2)
      (fun x => ENNReal.ofReal_le_one.2 (w.le_one i x)) (x, y)

 
noncomputable def moveInto (K : Kernel E E) (z : E) : ℝ≥0∞ :=
  ∑' y, K y ({z} ∩ {y}ᶜ)

variable [MeasurableSingletonClass E] [Countable E]

omit [MeasurableSingletonClass E] [Countable E] in
 
theorem tsum_le_moveInto_add_one (K : Kernel E E) [IsMarkovKernel K] (z : E) :
    ∑' y, K y {z} ≤ moveInto K z + 1 := by
  have h1 (y : E) : K y {z} ≤ K y ({z} ∩ {y}ᶜ) + ({y} : Set E).indicator 1 z := by
    by_cases hy : z = y
    · rw [Set.indicator_of_mem (by simpa using hy), Pi.one_apply]
      exact prob_le_one.trans le_add_self
    · rw [Set.inter_eq_self_of_subset_left (by simpa using Ne.symm hy)]
      exact le_self_add
  have h2 : ∑' y, ({y} : Set E).indicator (1 : E → ℝ≥0∞) z = 1 := by
    rw [tsum_eq_single z fun y hy => Set.indicator_of_notMem (by simpa using hy.symm) _]
    simp
  refine (tsum_le_tsum h1).trans ?_
  rw [tsum_add, h2, moveInto]



theorem tsum_moves_le {X : Type*} [MeasurableSpace X] (K : Kernel (X × E) E) [IsMarkovKernel K]
    {v : X → ℝ≥0∞} (hv : Measurable v) (hK : ∀ p : X × E, K p {p.2}ᶜ ≤ v p.1) (x : X) (z : E)
    (h : moveInto (K.sectR x) z ≤ v x) : ∑' y, moves K v (x, y) {z} ≤ 2 := by
  have := isMarkovKernel_moves K hv hK
  refine (tsum_le_moveInto_add_one ((moves K v).sectR x) z).trans ?_
  have h1 (y : E) : (moves K v).sectR x y ({z} ∩ {y}ᶜ) =
      (v x)⁻¹ * K.sectR x y ({z} ∩ {y}ᶜ) := by
    have hm : MeasurableSet ({z} ∩ {y}ᶜ : Set E) :=
      (measurableSet_singleton z).inter (measurableSet_singleton y).compl
    rw [Kernel.sectR_apply, moves_apply K hv, add_apply, smul_apply, smul_apply,
      Measure.restrict_apply hm, Measure.dirac_apply' _ hm, Set.indicator_of_notMem (by simp),
      smul_zero, add_zero, smul_eq_mul, Set.inter_assoc, Set.inter_self, Kernel.sectR_apply]
  rw [moveInto, tsum_congr h1, ENNReal.tsum_mul_left, ← one_add_one_eq_two]
  exact add_le_add ((mul_le_mul_of_nonneg_left h zero_le).trans (ENNReal.inv_mul_le_one _)) le_rfl



noncomputable def Mixture.moveOperators {a : ℝ} (R : HarmonicRule E a) (w : Weights E)
    (h : ∀ i x y, R.smoothing i (x, y) {y}ᶜ ≤ ENNReal.ofReal (w.toFun i x))
    (hcol : ∀ i x z, moveInto ((R.smoothing i).sectR x) z ≤ ENNReal.ofReal (w.toFun i x)) :
    (Mixture.ofMoves R w h).BoundedOperators pointFeature √((2 : ℝ≥0) : ℝ) :=
  (Mixture.ofMoves R w h).columnOperators fun i x z =>
    tsum_moves_le (R.smoothing i) (w.measurable i).ennreal_ofReal (fun p => h i p.1 p.2) x z
      (hcol i x z)

end Mixtures

end CovarianceLoss.Intervention

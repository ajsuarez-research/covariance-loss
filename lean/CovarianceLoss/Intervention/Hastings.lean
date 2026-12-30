import CovarianceLoss.Intervention.OffDiagonal












namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

universe u

section Kernel

variable {X : Type*} {E : Type u} [MeasurableSpace X] [MeasurableSpace E]

 
noncomputable def flow (H : Kernel (X × E) E) (Q : Kernel X E) (x : X) (y z : E) : ℝ≥0∞ :=
  Q x {y} * H (x, y) {z}



noncomputable def acceptance (H : Kernel (X × E) E) (Q : Kernel X E) (p : X × E) (z : E) : ℝ≥0∞ :=
  if flow H Q p.1 p.2 z = 0 then 0 else min 1 (flow H Q p.1 z p.2 / flow H Q p.1 p.2 z)

variable (H : Kernel (X × E) E) (Q : Kernel X E)

theorem acceptance_le_one (p : X × E) (z : E) : acceptance H Q p z ≤ 1 := by
  rw [acceptance]
  split_ifs
  · exact zero_le
  · exact min_le_left _ _

theorem flow_mul_acceptance [IsMarkovKernel H] [IsMarkovKernel Q] (x : X) (y z : E) :
    flow H Q x y z * acceptance H Q (x, y) z = min (flow H Q x y z) (flow H Q x z y) := by
  have ht : flow H Q x y z ≠ ∞ := ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  by_cases h : flow H Q x y z = 0
  · rw [h, zero_mul, min_eq_left zero_le]
  · simp only [acceptance, h, ite_false]
    rw [mul_min, mul_one, ENNReal.mul_div_cancel h ht]

variable [MeasurableSingletonClass E] [Countable E]

theorem measurable_acceptance : Measurable (Function.uncurry (acceptance H Q)) := by
  have hflow (y z : E) : Measurable fun x => flow H Q x y z :=
    (Q.measurable_coe (measurableSet_singleton y)).mul
      ((H.measurable_coe (measurableSet_singleton z)).comp measurable_prodMk_right)
  refine measurable_from_prod_countable_left fun z =>
    measurable_from_prod_countable_left fun y => ?_
  exact Measurable.ite (measurableSet_eq_fun (hflow y z) measurable_const) measurable_const
    (measurable_const.min ((hflow z y).div (hflow y z)))

 
noncomputable def hastings [IsMarkovKernel H] : Kernel (X × E) E :=
  thin H (acceptance H Q)

variable [IsMarkovKernel H]

omit [MeasurableSingletonClass E] [Countable E] in
theorem lintegral_acceptance_le (p : X × E) : ∫⁻ z, acceptance H Q p z ∂(H p) ≤ 1 := by
  refine (lintegral_mono fun z => acceptance_le_one H Q p z).trans ?_
  simp

instance : IsMarkovKernel (hastings H Q) :=
  isMarkovKernel_thin H (measurable_acceptance H Q) (lintegral_acceptance_le H Q)

theorem hastings_apply (p : X × E) : hastings H Q p = (H p).withDensity (acceptance H Q p) +
    (1 - ∫⁻ z, acceptance H Q p z ∂(H p)) • Measure.dirac p.2 :=
  thin_apply H (measurable_acceptance H Q) p

 
theorem hastings_singleton (x : X) {y z : E} (hz : z ≠ y) :
    hastings H Q (x, y) {z} = acceptance H Q (x, y) z * H (x, y) {z} := by
  have hm : MeasurableSet ({z} : Set E) := measurableSet_singleton z
  rw [hastings_apply, add_apply, smul_apply, Measure.dirac_apply' _ hm,
    Set.indicator_of_notMem (by simpa using hz.symm), smul_zero, add_zero, withDensity_apply _ hm,
    lintegral_singleton]

 
theorem mul_hastings_singleton [IsMarkovKernel Q] (x : X) {y z : E} (hz : z ≠ y) :
    Q x {y} * hastings H Q (x, y) {z} = min (flow H Q x y z) (flow H Q x z y) := by
  rw [hastings_singleton H Q x hz, ← flow_mul_acceptance, flow]
  ring

 
theorem comp_hastings [IsMarkovKernel Q] (x : X) : (hastings H Q).sectR x ∘ₘ Q x = Q x := by
  refine Measure.ext_of_singleton fun z => ?_
  have hz : MeasurableSet ({z} : Set E) := measurableSet_singleton z
  have h1 (y : E) : (hastings H Q).sectR x y {z} * Q x {y} =
      Q x {z} * (acceptance H Q (x, z) y * H (x, z) {y}) +
        (1 - ∫⁻ w, acceptance H Q (x, z) w ∂(H (x, z))) * ({z} : Set E).indicator 1 y *
          Q x {z} := by
    rw [Kernel.sectR_apply, hastings_apply, add_apply, smul_apply, withDensity_apply _ hz,
      lintegral_singleton, Measure.dirac_apply' _ hz, smul_eq_mul, add_mul]
    congr 1
    · have h2 : flow H Q x y z * acceptance H Q (x, y) z =
          flow H Q x z y * acceptance H Q (x, z) y := by
        rw [flow_mul_acceptance, flow_mul_acceptance, min_comm]
      rw [flow, flow] at h2
      calc acceptance H Q (x, y) z * H (x, y) {z} * Q x {y}
          = Q x {y} * H (x, y) {z} * acceptance H Q (x, y) z := by ring
        _ = Q x {z} * H (x, z) {y} * acceptance H Q (x, z) y := h2
        _ = _ := by ring
    · by_cases hy : y = z
      · rw [hy]
      · simp [hy]
  rw [Measure.bind_apply hz (Kernel.aemeasurable _), lintegral_countable']
  simp only [h1]
  have h3 : ∑' y, (1 - ∫⁻ w, acceptance H Q (x, z) w ∂(H (x, z))) *
      ({z} : Set E).indicator 1 y * Q x {z} =
        (1 - ∫⁻ w, acceptance H Q (x, z) w ∂(H (x, z))) * Q x {z} := by
    rw [tsum_eq_single z fun y hy => by rw [Set.indicator_of_notMem (by simpa using hy)]; simp]
    simp
  rw [tsum_add, ENNReal.tsum_mul_left, ← lintegral_countable', h3, mul_comm (Q x {z}), ← add_mul,
    add_tsub_cancel_of_le (lintegral_acceptance_le H Q (x, z)), one_mul]

 
theorem hastings_compl_le (x : X) (y : E) {s : Set E} (hs : y ∉ s) :
    hastings H Q (x, y) s ≤ H (x, y) s := by
  have hm : MeasurableSet s := s.to_countable.measurableSet
  rw [hastings_apply, add_apply, smul_apply, Measure.dirac_apply' _ hm,
    Set.indicator_of_notMem hs, smul_zero, add_zero, withDensity_apply _ hm]
  refine (lintegral_mono fun z => acceptance_le_one H Q (x, y) z).trans ?_
  simp

variable {H}



theorem hastings_of_symm (hsymm : ∀ x y z, H (x, y) {z} = H (x, z) {y}) {x : X} {y z : E}
    (hz : z ≠ y) (hy : Q x {y} ≠ 0) :
    hastings H Q (x, y) {z} = H (x, y) {z} * min 1 (Q x {z} / Q x {y}) := by
  rw [hastings_singleton H Q x hz, mul_comm]
  by_cases h : H (x, y) {z} = 0
  · rw [h, zero_mul, zero_mul]
  · have h1 : flow H Q x y z ≠ 0 := mul_ne_zero hy h
    simp only [acceptance, h1, ite_false]
    rw [flow, flow, hsymm x z y, ENNReal.mul_div_mul_right _ _ h (measure_ne_top _ _)]

 
theorem hastings_of_eq_zero {x : X} {y : E} (hy : Q x {y} = 0) :
    hastings H Q (x, y) = Measure.dirac y := by
  have h (z : E) : acceptance H Q (x, y) z = 0 := by
    simp [acceptance, flow, hy]
  rw [hastings_apply]
  simp only [h, lintegral_zero, tsub_zero, one_smul]
  rw [show acceptance H Q (x, y) = 0 from funext h, withDensity_zero, zero_add]



theorem moveInto_hastings_le (hsymm : ∀ x y z, H (x, y) {z} = H (x, z) {y}) (x : X) (z : E) :
    moveInto ((hastings H Q).sectR x) z ≤ H (x, z) {z}ᶜ := by
  have h1 : H (x, z) {z}ᶜ = ∑' y, ({z}ᶜ : Set E).indicator 1 y * H (x, z) {y} := by
    rw [← lintegral_countable', lintegral_indicator_one (measurableSet_singleton z).compl]
  rw [moveInto, h1]
  refine tsum_le_tsum fun y => ?_
  rw [Kernel.sectR_apply]
  by_cases hy : y = z
  · simp [hy]
  · rw [Set.indicator_of_mem (by simpa using hy), Pi.one_apply, one_mul, ← hsymm,
      Set.inter_eq_self_of_subset_left (by simpa using hy)]
    exact hastings_compl_le H Q x y (by simpa using hy)

omit H Q in
 
theorem ext_of_singleton_ne {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (y : E) (h : ∀ z, z ≠ y → μ {z} = ν {z}) : μ = ν := by
  have hy : MeasurableSet ({y} : Set E) := measurableSet_singleton y
  have h1 : μ {y}ᶜ = ν {y}ᶜ := by
    rw [← lintegral_indicator_one hy.compl, ← lintegral_indicator_one hy.compl,
      lintegral_countable', lintegral_countable']
    refine tsum_congr fun z => ?_
    by_cases hz : z = y
    · simp [hz]
    · rw [h z hz]
  refine Measure.ext_of_singleton fun z => ?_
  by_cases hz : z = y
  · rw [hz, ← compl_compl ({y} : Set E), prob_compl_eq_one_sub hy.compl,
      prob_compl_eq_one_sub hy.compl, h1]
  · exact h z hz

theorem moves_singleton (K : Kernel (X × E) E) [IsMarkovKernel K] {v : X → ℝ≥0∞}
    (hv : Measurable v) (x : X) {y z : E} (hz : z ≠ y) :
    moves K v (x, y) {z} = (v x)⁻¹ * K (x, y) {z} := by
  have hm : MeasurableSet ({z} : Set E) := measurableSet_singleton z
  rw [moves_apply K hv, add_apply, smul_apply, smul_apply, Measure.restrict_apply hm,
    Measure.dirac_apply' _ hm, Set.indicator_of_notMem (by simpa using hz.symm), smul_zero,
    add_zero, smul_eq_mul, Set.inter_eq_self_of_subset_left (by simpa using hz.symm)]

variable (H)




theorem moves_hastings {v : X → ℝ≥0∞} (hv : Measurable v) (h1 : ∀ x, v x ≤ 1)
    (h : ∀ p : X × E, H p {p.2}ᶜ ≤ v p.1) [IsMarkovKernel (moves H v)] :
    moves (hastings H Q) v = hastings (moves H v) Q := by
  have h2 (p : X × E) : hastings H Q p {p.2}ᶜ ≤ v p.1 :=
    (hastings_compl_le H Q p.1 p.2 (by simp)).trans (h p)
  have : IsMarkovKernel (moves (hastings H Q) v) := isMarkovKernel_moves _ hv h2
  ext p : 1
  obtain ⟨x, y⟩ := p
  refine ext_of_singleton_ne y fun z hz => ?_
  rw [moves_singleton _ hv x hz, hastings_singleton H Q x hz, hastings_singleton _ Q x hz,
    moves_singleton H hv x hz]
  rcases eq_or_ne (v x) 0 with h0 | h0
  · have h3 : H (x, y) {z} = 0 :=
      nonpos_iff_eq_zero.1 ((measure_mono (by simpa using hz.symm)).trans ((h (x, y)).trans h0.le))
    simp [h3]
  · have hvt : (v x)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 h0
    have hv0 : (v x)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 ((h1 x).trans_lt ENNReal.one_lt_top).ne
    have h3 {y z : E} (hz : z ≠ y) : flow (moves H v) Q x y z = (v x)⁻¹ * flow H Q x y z := by
      rw [flow, flow, moves_singleton H hv x hz]
      ring
    have h4 : acceptance (moves H v) Q (x, y) z = acceptance H Q (x, y) z := by
      simp only [acceptance, h3 hz, h3 hz.symm, mul_eq_zero, hv0, false_or]
      rw [ENNReal.mul_div_mul_left _ _ hv0 hvt]
    rw [h4]
    ring

omit Q in
 
theorem moves_symm {v : X → ℝ≥0∞} (hv : Measurable v)
    (hsymm : ∀ x y z, H (x, y) {z} = H (x, z) {y}) (x : X) (y z : E) :
    moves H v (x, y) {z} = moves H v (x, z) {y} := by
  by_cases hz : z = y
  · rw [hz]
  · rw [moves_singleton H hv x hz, moves_singleton H hv x (Ne.symm hz), hsymm]

end Kernel

section Rules

variable {E : Type u} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]
  (H : ∀ n, Kernel ((Fin n → E) × E) E) [∀ n, IsMarkovKernel (H n)]



noncomputable def Policy.hastings : Policy E where
  kernel n Q := Intervention.hastings (H n) Q
  markov _ _ _ := inferInstance
  invariant n Q _ x := comp_hastings (H n) Q x

 
noncomputable def proposalWeights : Weights E where
  toFun n x := (⨆ y, H n (x, y) {y}ᶜ).toReal
  measurable n := (Measurable.iSup fun y => ((H n).measurable_coe
    (measurableSet_singleton y).compl).comp measurable_prodMk_right).ennreal_toReal
  nonneg _ _ := ENNReal.toReal_nonneg
  le_one n x := ENNReal.toReal_le_of_le_ofReal zero_le_one (by
    rw [ENNReal.ofReal_one]
    exact iSup_le fun _ => prob_le_one)

theorem ofReal_proposalWeights (n : ℕ) (x : Fin n → E) :
    ENNReal.ofReal ((proposalWeights H).toFun n x) = ⨆ y, H n (x, y) {y}ᶜ :=
  ENNReal.ofReal_toReal ((iSup_le fun _ => prob_le_one).trans_lt ENNReal.one_lt_top).ne

theorem le_proposalWeights (n : ℕ) (x : Fin n → E) (y : E) :
    H n (x, y) {y}ᶜ ≤ ENNReal.ofReal ((proposalWeights H).toFun n x) := by
  rw [ofReal_proposalWeights]
  exact le_iSup (fun y => H n (x, y) {y}ᶜ) y

variable (Q₀ : Measure E) [IsProbabilityMeasure Q₀] {a : ℝ} (ha : 0 ≤ a)



noncomputable def hastingsMixture : Mixture ((Policy.hastings H).rule Q₀ ha) :=
  Mixture.ofMoves _ (proposalWeights H) fun i x y =>
    (hastings_compl_le (H i) _ x y (by simp)).trans (le_proposalWeights H i x y)

theorem used_hastingsMixture (n : ℕ) (x : Fin n → E) :
    (hastingsMixture H Q₀ ha).used n x = (proposalWeights H).used n x :=
  rfl



theorem hastingsMixture_kernel (n : ℕ) :
    have := isMarkovKernel_moves (H n) ((proposalWeights H).measurable n).ennreal_ofReal
      fun p => le_proposalWeights H n p.1 p.2
    (hastingsMixture H Q₀ ha).kernel n =
      Intervention.hastings (moves (H n) fun x => ENNReal.ofReal ((proposalWeights H).toFun n x))
        (((Policy.hastings H).rule Q₀ ha).opinion n) := by
  have := isMarkovKernel_moves (H n) ((proposalWeights H).measurable n).ennreal_ofReal
    fun p => le_proposalWeights H n p.1 p.2
  exact moves_hastings (H n) _ ((proposalWeights H).measurable n).ennreal_ofReal
    (fun x => ENNReal.ofReal_le_one.2 ((proposalWeights H).le_one n x))
    fun p => le_proposalWeights H n p.1 p.2



noncomputable def hastingsOperators
    (hsymm : ∀ n x y z, H n (x, y) {z} = H n (x, z) {y}) :
    (hastingsMixture H Q₀ ha).BoundedOperators pointFeature √((2 : ℝ≥0) : ℝ) :=
  Mixture.moveOperators _ _ _ fun i x z =>
    (moveInto_hastings_le _ (hsymm i) x z).trans (le_proposalWeights H i x z)

 
theorem tsum_hastings_le {X : Type*} [MeasurableSpace X] {H : Kernel (X × E) E} [IsMarkovKernel H]
    (Q : Kernel X E) (hsymm : ∀ x y z, H (x, y) {z} = H (x, z) {y}) (x : X) (z : E) :
    ∑' y, hastings H Q (x, y) {z} ≤ 2 := by
  refine (tsum_le_moveInto_add_one ((hastings H Q).sectR x) z).trans ?_
  rw [← one_add_one_eq_two]
  exact add_le_add ((moveInto_hastings_le Q hsymm x z).trans prob_le_one) le_rfl





noncomputable def mixedHastingsOperators (w : Weights E)
    (hsymm : ∀ n x y z, H n (x, y) {z} = H n (x, z) {y}) :
    (Policy.mixture w (Policy.hastings H) Q₀ ha).BoundedOperators pointFeature
      √((2 : ℝ≥0) : ℝ) :=
  (Policy.mixture w (Policy.hastings H) Q₀ ha).columnOperators fun i x z =>
    tsum_hastings_le _ (hsymm i) x z

end Rules

end CovarianceLoss.Intervention

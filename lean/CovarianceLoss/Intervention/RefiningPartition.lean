import CovarianceLoss.GaussianInterval.CellKernel
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Kernel.Invariance



















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

universe u

section CellKernel

variable {E : Type u} [MeasurableSpace E] {J : Type*} [Countable J] [MeasurableSpace J]
  [MeasurableSingletonClass J] {Q₀ : Measure E} {c : E → J}

 
structure ChargesCells (Q₀ : Measure E) (c : E → J) : Prop where
  measurable : Measurable c
  ne_zero : ∀ y, Q₀ (c ⁻¹' {c y}) ≠ 0

 
noncomputable def cellKernel (Q₀ : Measure E) {c : E → J} (hc : ChargesCells Q₀ c) :
    Kernel E E :=
  (Kernel.ofFunOfCountable fun j => Q₀[|c ⁻¹' {j}]).comap c hc.measurable

theorem cellKernel_apply (hc : ChargesCells Q₀ c) (y : E) :
    cellKernel Q₀ hc y = Q₀[|c ⁻¹' {c y}] :=
  rfl

omit [Countable J] in
theorem ChargesCells.measurableSet_cell (hc : ChargesCells Q₀ c) (j : J) :
    MeasurableSet (c ⁻¹' {j}) :=
  hc.measurable (measurableSet_singleton j)

 
theorem ae_cellKernel (hc : ChargesCells Q₀ c) (y : E) :
    ∀ᵐ z ∂(cellKernel Q₀ hc y), c z = c y := by
  rw [cellKernel_apply]
  exact ae_cond_mem (hc.measurableSet_cell (c y))

 
theorem setLIntegral_comp_cell (hc : Measurable c) (F : J → ℝ≥0∞) (s : Set E) :
    ∫⁻ y in s, F (c y) ∂Q₀ = ∑' j, F j * Q₀.restrict s (c ⁻¹' {j}) := by
  rw [← lintegral_map (measurable_of_countable F) hc, lintegral_countable']
  exact tsum_congr fun j => by rw [Measure.map_apply hc (measurableSet_singleton j)]



theorem isReversible_cellKernel (hc : ChargesCells Q₀ c) {g : E → ℝ≥0∞} (hg : Measurable g)
    (hgc : ∀ y z, c y = c z → g y = g z) :
    (cellKernel Q₀ hc).IsReversible (Q₀.withDensity g) := by
  have hG (y : E) : g y = Function.extend c g 0 (c y) :=
    (Function.FactorsThrough.extend_apply (fun y z h => hgc y z h) 0 y).symm
  have key {s t : Set E} (hs : MeasurableSet s) (ht : MeasurableSet t) :
      ∫⁻ y in s, cellKernel Q₀ hc y t ∂(Q₀.withDensity g) =
        ∑' j, Function.extend c g 0 j * (Q₀ (c ⁻¹' {j}))⁻¹ *
          (Q₀ (c ⁻¹' {j} ∩ t) * Q₀ (c ⁻¹' {j} ∩ s)) := by
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hg (Kernel.measurable_coe _ ht) hs]
    have h1 (y : E) : (g * fun y => cellKernel Q₀ hc y t) y =
        (fun j => Function.extend c g 0 j * ((Q₀ (c ⁻¹' {j}))⁻¹ * Q₀ (c ⁻¹' {j} ∩ t))) (c y) := by
      rw [Pi.mul_apply, cellKernel_apply, cond_apply (hc.measurableSet_cell _), hG y]
    rw [lintegral_congr h1, setLIntegral_comp_cell hc.measurable
      fun j => Function.extend c g 0 j * ((Q₀ (c ⁻¹' {j}))⁻¹ * Q₀ (c ⁻¹' {j} ∩ t))]
    refine tsum_congr fun j => ?_
    rw [Measure.restrict_apply (hc.measurableSet_cell j)]
    ring
  intro s t hs ht
  rw [key hs ht, key ht hs]
  exact tsum_congr fun j => by rw [mul_comm (Q₀ (c ⁻¹' {j} ∩ t))]

variable [IsProbabilityMeasure Q₀]

instance (hc : ChargesCells Q₀ c) : IsMarkovKernel (cellKernel Q₀ hc) :=
  ⟨fun y => cond_isProbabilityMeasure (hc.ne_zero y)⟩

 
noncomputable def cellDensity (Q₀ : Measure E) (c : E → J) (x y : E) : ℝ :=
  (c ⁻¹' {c x}).indicator (fun _ => (Q₀.real (c ⁻¹' {c x}))⁻¹) y

omit [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J] [IsProbabilityMeasure Q₀] in
theorem cellDensity_nonneg (x y : E) : 0 ≤ cellDensity Q₀ c x y :=
  Set.indicator_nonneg (fun _ _ => inv_nonneg.2 measureReal_nonneg) y

omit [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J] [IsProbabilityMeasure Q₀] in
theorem cellDensity_of_eq {x y : E} (h : c y = c x) :
    cellDensity Q₀ c x y = (Q₀.real (c ⁻¹' {c x}))⁻¹ :=
  Set.indicator_of_mem (show y ∈ c ⁻¹' {c x} from h) _

omit [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J] [IsProbabilityMeasure Q₀] in
theorem cellDensity_of_ne {x y : E} (h : c y ≠ c x) : cellDensity Q₀ c x y = 0 :=
  Set.indicator_of_notMem (show y ∉ c ⁻¹' {c x} from h) _

omit [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J] [IsProbabilityMeasure Q₀] in
 
theorem cellDensity_comm (x y : E) : cellDensity Q₀ c x y = cellDensity Q₀ c y x := by
  by_cases h : c y = c x
  · rw [cellDensity_of_eq h, cellDensity_of_eq h.symm, h]
  · rw [cellDensity_of_ne h, cellDensity_of_ne (Ne.symm h)]

omit [IsProbabilityMeasure Q₀] in
theorem measurable_cellDensity (hc : Measurable c) :
    Measurable fun p : E × E => cellDensity Q₀ c p.1 p.2 := by
  classical
  let G : J × J → ℝ := fun q => if q.2 = q.1 then (Q₀.real (c ⁻¹' {q.1}))⁻¹ else 0
  have h : (fun p : E × E => cellDensity Q₀ c p.1 p.2) = G ∘ fun p => (c p.1, c p.2) := by
    funext p
    change _ = if c p.2 = c p.1 then _ else _
    split_ifs with h
    · exact cellDensity_of_eq h
    · exact cellDensity_of_ne h
  rw [h]
  exact (measurable_of_countable G).comp
    ((hc.comp measurable_fst).prodMk (hc.comp measurable_snd))

theorem cellKernel_eq_withDensity (hc : ChargesCells Q₀ c) (x : E) :
    cellKernel Q₀ hc x = Q₀.withDensity fun y => ENNReal.ofReal (cellDensity Q₀ c x y) := by
  have hm := hc.measurableSet_cell (c x)
  have h1 : (fun y => ENNReal.ofReal (cellDensity Q₀ c x y)) =
      (Q₀ (c ⁻¹' {c x}))⁻¹ • (c ⁻¹' {c x}).indicator 1 := by
    funext y
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases h : c y = c x
    · have hy : y ∈ c ⁻¹' {c x} := h
      rw [cellDensity_of_eq h, Set.indicator_of_mem hy, Pi.one_apply, mul_one, Measure.real,
        ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos (hc.ne_zero x) (measure_ne_top _ _)),
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · have hy : y ∉ c ⁻¹' {c x} := h
      rw [cellDensity_of_ne h, Set.indicator_of_notMem hy, mul_zero, ENNReal.ofReal_zero]
  rw [h1, withDensity_smul _ (measurable_one.indicator hm), withDensity_indicator_one hm]
  rfl

end CellKernel

section Nested

variable {E : Type u} [MeasurableSpace E] {Q₀ : Measure E} {K : ℕ → Kernel E E} {a : ℝ}

 
structure NestedKernels (Q₀ : Measure E) (K : ℕ → Kernel E E) : Prop where
  invariant : ∀ m, K m ∘ₘ Q₀ = Q₀
  absorbs : ∀ i m, i < m → ∀ y, K m ∘ₘ K i y = K i y

 
noncomputable def nestedOpinion (Q₀ : Measure E) (K : ℕ → Kernel E E) (a : ℝ) (n : ℕ) :
    Kernel (Fin n → E) E where
  toFun x := ENNReal.ofReal (a / (a + n)) • Q₀ +
    ∑ i : Fin n, ENNReal.ofReal (a + n)⁻¹ • K i (x i)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [add_apply, smul_apply, sum_apply, smul_eq_mul]
    exact measurable_const.add (Finset.measurable_sum _ fun i _ =>
      (((K i).measurable_coe hs).comp (measurable_pi_apply i)).const_mul _)

theorem nestedOpinion_apply (n : ℕ) (x : Fin n → E) : nestedOpinion Q₀ K a n x =
    ENNReal.ofReal (a / (a + n)) • Q₀ + ∑ i : Fin n, ENNReal.ofReal (a + n)⁻¹ • K i (x i) :=
  rfl

variable [IsProbabilityMeasure Q₀] [∀ i, IsMarkovKernel (K i)]

theorem isMarkovKernel_nestedOpinion (ha : 0 < a) (n : ℕ) :
    IsMarkovKernel (nestedOpinion Q₀ K a n) := by
  refine ⟨fun x => ⟨?_⟩⟩
  have hn : (0 : ℝ) < a + n := by positivity
  rw [nestedOpinion_apply]
  simp only [add_apply, smul_apply, sum_apply, smul_eq_mul,
    measure_univ, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one]
  congr 1
  field_simp

omit [IsProbabilityMeasure Q₀] [∀ i, IsMarkovKernel (K i)] in
 
theorem NestedKernels.comp_nestedOpinion (hK : NestedKernels Q₀ K) {n m : ℕ} (hnm : n ≤ m)
    (x : Fin n → E) : K m ∘ₘ nestedOpinion Q₀ K a n x = nestedOpinion Q₀ K a n x := by
  ext s hs
  have h0 : ∫⁻ y, K m y s ∂Q₀ = Q₀ s := by
    rw [← Measure.bind_apply hs (K m).aemeasurable, hK.invariant]
  have h1 (i : Fin n) : ∫⁻ y, K m y s ∂(K i (x i)) = K i (x i) s := by
    rw [← Measure.bind_apply hs (K m).aemeasurable, hK.absorbs i m (i.2.trans_le hnm)]
  rw [Measure.bind_apply hs (K m).aemeasurable, nestedOpinion_apply, lintegral_add_measure,
    lintegral_smul_measure, lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, h0, h1, add_apply, smul_apply, sum_apply, smul_eq_mul]



noncomputable def nestedRule (ha : 0 < a) (hK : NestedKernels Q₀ K) : HarmonicRule E a where
  opinion := nestedOpinion Q₀ K a
  smoothing n := (K n).comap Prod.snd measurable_snd
  markov_opinion := isMarkovKernel_nestedOpinion ha
  markov_smoothing _ := inferInstance
  invariant n x := by
    have h : ((K n).comap Prod.snd measurable_snd : Kernel ((Fin n → E) × E) E).sectR x = K n := by
      ext y : 1
      rw [Kernel.sectR_apply, Kernel.comap_apply]
    rw [h]
    exact hK.comp_nestedOpinion le_rfl x
  update n x y := by
    have hn : (0 : ℝ) < a + n := by positivity
    have h1 : (0 : ℝ) < a + n + 1 := by positivity
    have h2 : 0 ≤ 1 - (a + n + 1)⁻¹ := by
      rw [sub_nonneg]
      exact inv_le_one_of_one_le₀ (by linarith)
    have h3 : a / (a + (n + 1 : ℕ)) = (1 - (a + n + 1)⁻¹) * (a / (a + n)) := by
      push_cast
      field_simp
      ring
    have h4 : (a + (n + 1 : ℕ))⁻¹ = (1 - (a + n + 1)⁻¹) * (a + n)⁻¹ := by
      push_cast
      field_simp
      ring
    have h5 : (a + (n + 1 : ℕ))⁻¹ = (a + n + 1)⁻¹ := by
      push_cast
      ring
    rw [nestedOpinion_apply, nestedOpinion_apply, Kernel.comap_apply, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    rw [h3, ← add_assoc, smul_add, smul_smul, Finset.smul_sum, ← ENNReal.ofReal_mul h2]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, ← ENNReal.ofReal_mul h2, h4]
    · rw [h5]

variable (ha : 0 < a) (hK : NestedKernels Q₀ K)

theorem nestedRule_opinion (n : ℕ) (x : Fin n → E) :
    (nestedRule ha hK).opinion n x = nestedOpinion Q₀ K a n x :=
  rfl

theorem nestedRule_smoothing (n : ℕ) (x : Fin n → E) (y : E) :
    (nestedRule ha hK).smoothing n (x, y) = K n y :=
  rfl

theorem nestedRule_smoothing_sectR (n : ℕ) (x : Fin n → E) :
    ((nestedRule ha hK).smoothing n).sectR x = K n := by
  ext y : 1
  rw [Kernel.sectR_apply]
  rfl

omit [IsProbabilityMeasure Q₀] [∀ i, IsMarkovKernel (K i)] in
 
theorem nestedKernels_const {κ : Kernel E E} [IsMarkovKernel κ] (hκ : IsCellKernel Q₀ κ) :
    NestedKernels Q₀ fun _ => κ :=
  ⟨fun _ => hκ.invariant, fun _ _ _ => hκ.comp_apply_self⟩

end Nested

section Partition

variable {E : Type u} [MeasurableSpace E] {J : Type*} [Countable J] [MeasurableSpace J]
  [MeasurableSingletonClass J]




structure RefiningPartition (Q₀ : Measure E) (J : Type*) [Countable J] [MeasurableSpace J]
    [MeasurableSingletonClass J] where
   
  index : ℕ → E → J
  charges : ∀ i, ChargesCells Q₀ (index i)
  refines : ∀ ⦃i m : ℕ⦄, i ≤ m → ∀ ⦃y z : E⦄, index m y = index m z → index i y = index i z

namespace RefiningPartition

variable {Q₀ : Measure E} [IsProbabilityMeasure Q₀] (𝒜 : RefiningPartition Q₀ J) {a : ℝ}

 
def cell (i : ℕ) (x : E) : Set E :=
  𝒜.index i ⁻¹' {𝒜.index i x}

 
noncomputable def kernel (i : ℕ) : Kernel E E :=
  cellKernel Q₀ (𝒜.charges i)

instance (i : ℕ) : IsMarkovKernel (𝒜.kernel i) :=
  inferInstanceAs (IsMarkovKernel (cellKernel Q₀ (𝒜.charges i)))

omit [IsProbabilityMeasure Q₀] in
theorem kernel_apply (i : ℕ) (x : E) : 𝒜.kernel i x = Q₀[|𝒜.cell i x] :=
  rfl

omit [IsProbabilityMeasure Q₀] in
theorem ae_kernel (i : ℕ) (x : E) : ∀ᵐ z ∂(𝒜.kernel i x), 𝒜.index i z = 𝒜.index i x :=
  ae_cellKernel (𝒜.charges i) x

omit [IsProbabilityMeasure Q₀] in


theorem isReversible_kernel (i : ℕ) {g : E → ℝ≥0∞} (hg : Measurable g)
    (hgc : ∀ y z, 𝒜.index i y = 𝒜.index i z → g y = g z) :
    (𝒜.kernel i).IsReversible (Q₀.withDensity g) :=
  isReversible_cellKernel (𝒜.charges i) hg hgc

omit [IsProbabilityMeasure Q₀] in
theorem isReversible_kernel_base (i : ℕ) : (𝒜.kernel i).IsReversible Q₀ := by
  have h := 𝒜.isReversible_kernel i measurable_one fun _ _ _ => rfl
  rwa [withDensity_one] at h

 
theorem nestedKernels : NestedKernels Q₀ 𝒜.kernel where
  invariant m := (𝒜.isReversible_kernel_base m).invariant
  absorbs i m him x := by
    have h1 : 𝒜.kernel i x = Q₀.withDensity fun y =>
        ENNReal.ofReal (cellDensity Q₀ (𝒜.index i) x y) :=
      cellKernel_eq_withDensity (𝒜.charges i) x
    rw [h1]
    refine (𝒜.isReversible_kernel m (((measurable_cellDensity (𝒜.charges i).measurable).comp
      measurable_prodMk_left).ennreal_ofReal) fun y z hyz => ?_).invariant
    have h2 : 𝒜.index i y = 𝒜.index i z := 𝒜.refines him.le hyz
    change ENNReal.ofReal (cellDensity Q₀ (𝒜.index i) x y) =
      ENNReal.ofReal (cellDensity Q₀ (𝒜.index i) x z)
    rw [cellDensity_comm, cellDensity_comm x z]
    by_cases h : 𝒜.index i x = 𝒜.index i y
    · rw [cellDensity_of_eq h, cellDensity_of_eq (h.trans h2), h2]
    · rw [cellDensity_of_ne h, cellDensity_of_ne (h2 ▸ h)]



noncomputable def rule (ha : 0 < a) : HarmonicRule E a :=
  nestedRule ha 𝒜.nestedKernels

theorem rule_smoothing (ha : 0 < a) (n : ℕ) (x : Fin n → E) (y : E) :
    (𝒜.rule ha).smoothing n (x, y) = 𝒜.kernel n y :=
  rfl

 
noncomputable def density (a : ℝ) (n : ℕ) (x : Fin n → E) (y : E) : ℝ :=
  (a + ∑ i : Fin n, cellDensity Q₀ (𝒜.index i) (x i) y) / (a + n)

omit [IsProbabilityMeasure Q₀] in
theorem density_pos (ha : 0 < a) (n : ℕ) (x : Fin n → E) (y : E) : 0 < 𝒜.density a n x y :=
  div_pos (add_pos_of_pos_of_nonneg ha (sum_nonneg fun _ _ => cellDensity_nonneg _ _))
    (by positivity)

omit [IsProbabilityMeasure Q₀] in
theorem measurable_density (n : ℕ) :
    Measurable fun p : (Fin n → E) × E => 𝒜.density a n p.1 p.2 := by
  have h (i : Fin n) : Measurable fun p : (Fin n → E) × E =>
      cellDensity Q₀ (𝒜.index i) (p.1 i) p.2 :=
    (measurable_cellDensity (Q₀ := Q₀) (𝒜.charges i).measurable).comp
      (g := fun q : E × E => cellDensity Q₀ (𝒜.index i) q.1 q.2)
      (f := fun p : (Fin n → E) × E => (p.1 i, p.2))
      (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)
  exact (measurable_const.add (Finset.measurable_fun_sum _ fun i _ => h i)).div_const _

omit [IsProbabilityMeasure Q₀] in
 
theorem density_congr {n m : ℕ} (hnm : n ≤ m) (x : Fin n → E) {y z : E}
    (h : 𝒜.index m y = 𝒜.index m z) : 𝒜.density a n x y = 𝒜.density a n x z := by
  have h1 (i : Fin n) :
      cellDensity Q₀ (𝒜.index i) (x i) y = cellDensity Q₀ (𝒜.index i) (x i) z := by
    have h2 : 𝒜.index i y = 𝒜.index i z := 𝒜.refines (i.2.le.trans hnm) h
    by_cases h3 : 𝒜.index i y = 𝒜.index i (x i)
    · rw [cellDensity_of_eq h3, cellDensity_of_eq (h2.symm.trans h3)]
    · rw [cellDensity_of_ne h3, cellDensity_of_ne (h2 ▸ h3)]
  simp only [density, h1]



theorem opinion_eq_withDensity (ha : 0 < a) (n : ℕ) (x : Fin n → E) :
    (𝒜.rule ha).opinion n x = Q₀.withDensity fun y => ENNReal.ofReal (𝒜.density a n x y) := by
  have hn : (0 : ℝ) < a + n := by positivity
  have hm (i : Fin n) : Measurable fun y => ENNReal.ofReal (cellDensity Q₀ (𝒜.index i) (x i) y) :=
    ((measurable_cellDensity (𝒜.charges i).measurable).comp measurable_prodMk_left).ennreal_ofReal
  have h1 (y : E) : ENNReal.ofReal (𝒜.density a n x y) = ENNReal.ofReal (a / (a + n)) +
      ∑ i : Fin n, ENNReal.ofReal (a + n)⁻¹ *
        ENNReal.ofReal (cellDensity Q₀ (𝒜.index i) (x i) y) := by
    have h2 : 𝒜.density a n x y = a / (a + n) +
        ∑ i : Fin n, (a + n)⁻¹ * cellDensity Q₀ (𝒜.index i) (x i) y := by
      rw [density, add_div, ← mul_sum, div_eq_inv_mul (∑ i, _)]
    have h3 (i : Fin n) : 0 ≤ (a + n)⁻¹ * cellDensity Q₀ (𝒜.index i) (x i) y :=
      mul_nonneg (by positivity) (cellDensity_nonneg _ _)
    rw [h2, ENNReal.ofReal_add (by positivity) (sum_nonneg fun i _ => h3 i),
      ENNReal.ofReal_sum_of_nonneg fun i _ => h3 i]
    exact congrArg _ (sum_congr rfl fun i _ => ENNReal.ofReal_mul (by positivity))
  ext s hs
  change nestedOpinion Q₀ 𝒜.kernel a n x s = _
  rw [nestedOpinion_apply, withDensity_apply _ hs, lintegral_congr h1,
    lintegral_add_left measurable_const, setLIntegral_const,
    lintegral_finsetSum _ fun i _ => (hm i).const_mul _]
  simp only [add_apply, smul_apply, sum_apply, smul_eq_mul]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  rw [lintegral_const_mul _ (hm i), ← withDensity_apply _ hs]
  exact congrArg _ (congrArg (fun q : Measure E => q s)
    (cellKernel_eq_withDensity (𝒜.charges i) (x i)))

 
theorem restrict_opinion_cell (ha : 0 < a) {n m : ℕ} (hnm : n ≤ m) (x : Fin n → E) (y : E) :
    ((𝒜.rule ha).opinion n x).restrict (𝒜.cell m y) =
      ENNReal.ofReal (𝒜.density a n x y) • Q₀.restrict (𝒜.cell m y) := by
  have hm : MeasurableSet (𝒜.cell m y) := (𝒜.charges m).measurableSet_cell _
  rw [𝒜.opinion_eq_withDensity ha, restrict_withDensity hm, ← withDensity_const]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem hm] with z hz
  rw [𝒜.density_congr hnm x (show 𝒜.index m z = 𝒜.index m y from hz)]

 
theorem opinion_cell (ha : 0 < a) {n m : ℕ} (hnm : n ≤ m) (x : Fin n → E) (y : E) :
    (𝒜.rule ha).opinion n x (𝒜.cell m y) =
      ENNReal.ofReal (𝒜.density a n x y) * Q₀ (𝒜.cell m y) := by
  have h := congrArg (fun q : Measure E => q (𝒜.cell m y)) (𝒜.restrict_opinion_cell ha hnm x y)
  simpa only [Measure.restrict_apply_self, smul_apply, smul_eq_mul] using h

theorem opinion_real_cell (ha : 0 < a) {n m : ℕ} (hnm : n ≤ m) (x : Fin n → E) (y : E) :
    ((𝒜.rule ha).opinion n x).real (𝒜.cell m y) =
      𝒜.density a n x y * Q₀.real (𝒜.cell m y) := by
  rw [Measure.real, 𝒜.opinion_cell ha hnm, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (𝒜.density_pos ha n x y).le, Measure.real]

 
theorem cond_opinion_cell (ha : 0 < a) {n m : ℕ} (hnm : n ≤ m) (x : Fin n → E) (y : E) :
    ((𝒜.rule ha).opinion n x)[|𝒜.cell m y] = Q₀[|𝒜.cell m y] := by
  have h : ENNReal.ofReal (𝒜.density a n x y) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (𝒜.density_pos ha n x y)).ne'
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, 𝒜.restrict_opinion_cell ha hnm,
    𝒜.opinion_cell ha hnm, smul_smul, ENNReal.mul_inv (Or.inl h) (Or.inl ENNReal.ofReal_ne_top),
    mul_right_comm, ENNReal.inv_mul_cancel h ENNReal.ofReal_ne_top, one_mul]

theorem cell_real_pos (i : ℕ) (y : E) : 0 < Q₀.real (𝒜.cell i y) :=
  ENNReal.toReal_pos ((𝒜.charges i).ne_zero y) (measure_ne_top _ _)

theorem density_eq_div (ha : 0 < a) (n : ℕ) (x : Fin n → E) (y : E) :
    𝒜.density a n x y = ((𝒜.rule ha).opinion n x).real (𝒜.cell n y) / Q₀.real (𝒜.cell n y) := by
  rw [𝒜.opinion_real_cell ha le_rfl, mul_div_cancel_right₀ _ (𝒜.cell_real_pos n y).ne']

 
theorem density_le (ha : 0 < a) {n m : ℕ} (hnm : n ≤ m) (x : Fin n → E) (y : E) :
    𝒜.density a n x y ≤ (Q₀.real (𝒜.cell m y))⁻¹ := by
  rw [← one_div, le_div_iff₀ (𝒜.cell_real_pos m y), ← 𝒜.opinion_real_cell ha hnm]
  exact measureReal_le_one

omit [IsProbabilityMeasure Q₀] in


theorem density_snoc (ha : 0 < a) (n : ℕ) (x : Fin n → E) (e y : E) :
    𝒜.density a (n + 1) (Fin.snoc (α := fun _ => E) x e) y - 𝒜.density a n x y =
      (a + n + 1)⁻¹ * (cellDensity Q₀ (𝒜.index n) e y - 𝒜.density a n x y) := by
  have h1 : (0 : ℝ) < a + n := by positivity
  have h2 : (0 : ℝ) < a + n + 1 := by positivity
  rw [density, density, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
  push_cast
  field_simp
  ring

omit [IsProbabilityMeasure Q₀] in
 
theorem integral_cellDensity (q : Measure E) (i : ℕ) (y : E) :
    ∫ e, cellDensity Q₀ (𝒜.index i) e y ∂q = q.real (𝒜.cell i y) / Q₀.real (𝒜.cell i y) := by
  have hm : MeasurableSet (𝒜.cell i y) := (𝒜.charges i).measurableSet_cell _
  have h := integral_indicator_const (μ := q) (Q₀.real (𝒜.cell i y))⁻¹ hm
  rw [smul_eq_mul, ← div_eq_mul_inv] at h
  rw [← h]
  exact integral_congr_ae (ae_of_all _ fun e => cellDensity_comm e y)

omit [IsProbabilityMeasure Q₀] in
theorem cellDensity_le (i : ℕ) (e y : E) :
    cellDensity Q₀ (𝒜.index i) e y ≤ (Q₀.real (𝒜.cell i y))⁻¹ := by
  rw [cellDensity_comm]
  exact Set.indicator_le_self' (fun _ _ => inv_nonneg.2 measureReal_nonneg) e

omit [IsProbabilityMeasure Q₀] in


theorem integral_sq_cellDensity_sub_le (q : Measure E) [IsProbabilityMeasure q] (i : ℕ) (y : E) :
    ∫ e, (cellDensity Q₀ (𝒜.index i) e y - q.real (𝒜.cell i y) / Q₀.real (𝒜.cell i y)) ^ 2 ∂q ≤
      q.real (𝒜.cell i y) / Q₀.real (𝒜.cell i y) * (Q₀.real (𝒜.cell i y))⁻¹ := by
  have hm : Measurable fun e => cellDensity Q₀ (𝒜.index i) e y :=
    (measurable_cellDensity (𝒜.charges i).measurable).comp (measurable_id.prodMk measurable_const)
  have hb (e : E) : ‖cellDensity Q₀ (𝒜.index i) e y‖ ≤ (Q₀.real (𝒜.cell i y))⁻¹ := by
    rw [Real.norm_of_nonneg (cellDensity_nonneg _ _)]
    exact 𝒜.cellDensity_le i e y
  have hL : MemLp (fun e => cellDensity Q₀ (𝒜.index i) e y) 2 q :=
    MemLp.of_bound hm.aestronglyMeasurable _ (ae_of_all _ hb)
  have h1 := variance_eq_integral hm.aemeasurable (μ := q)
  rw [𝒜.integral_cellDensity q i y] at h1
  rw [← h1]
  refine (variance_le_expectation_sq hm.aestronglyMeasurable).trans ?_
  rw [← 𝒜.integral_cellDensity q i y, ← integral_mul_const]
  refine integral_mono hL.integrable_sq ((hL.integrable (by norm_num)).mul_const _) fun e => ?_
  beta_reduce
  rw [Pi.pow_apply, sq]
  exact mul_le_mul_of_nonneg_left (𝒜.cellDensity_le i e y) (cellDensity_nonneg _ _)

end RefiningPartition

end Partition

end CovarianceLoss.Intervention

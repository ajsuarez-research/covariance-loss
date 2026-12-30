import CovarianceLoss.StickKernel
import CovarianceLoss.GaussianInterval.StickPartition











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set
open CovarianceLoss.Dirichlet
open scoped ENNReal

variable {E : Type*} [MeasurableSpace E]

 
theorem scaled_real_add {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) {q p v : Measure E}
    [IsProbabilityMeasure q] [IsProbabilityMeasure p] [IsProbabilityMeasure v]
    (hv : ENNReal.ofReal (s + r) • v = ENNReal.ofReal s • q + ENNReal.ofReal r • p) (A : Set E) :
    (s + r) * v.real A = s * q.real A + r * p.real A := by
  have h := congrArg (fun μ : Measure E => (μ A).toReal) hv
  simp only [add_apply, smul_apply, smul_eq_mul] at h
  rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top q A))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top p A)), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hs, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (add_nonneg hs hr)] at h

section Cells

variable {J : Type*} {c : E → J}

theorem cellVector_combine (w : ℝ) (hw : 0 < w ∧ w < 1) (m r : ProbabilityMeasure E) :
    cellVector c (combine w m r) = w • cellVector c m + (1 - w) • cellVector c r :=
  funext fun j => cell_combine (c ⁻¹' {j}) w hw m r

variable [MeasurableSpace J] [MeasurableSingletonClass J]

theorem apply_preimage_eq_sum (hc : Measurable c) (S : Finset J) (p : ProbabilityMeasure E) :
    (p : Measure E) (c ⁻¹' S) = ∑ j ∈ S, ENNReal.ofReal (cellVector c p j) := by
  rw [← sum_measure_preimage_singleton S fun j _ => hc (measurableSet_singleton j)]
  exact Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

 
theorem cellVector_comp {K : Type*} [DecidableEq K] [Fintype J] (hc : Measurable c) (f : J → K)
    (p : ProbabilityMeasure E) (k : K) :
    cellVector (f ∘ c) p k = ∑ j ∈ Finset.univ.filter (fun j => f j = k), cellVector c p j := by
  have h : (f ∘ c) ⁻¹' {k} = c ⁻¹' ((Finset.univ.filter fun j => f j = k : Finset J) : Set J) := by
    ext x
    simp
  rw [cellVector, cell, h, Measure.real, apply_preimage_eq_sum hc,
    ENNReal.toReal_sum fun j _ => ENNReal.ofReal_ne_top]
  exact Finset.sum_congr rfl fun j _ => ENNReal.toReal_ofReal measureReal_nonneg

 
theorem dirac_real_cell [DecidableEq J] (hc : Measurable c) (y : E) (j : J) :
    (Measure.dirac y).real (c ⁻¹' {j}) = (Pi.single (c y) 1 : J → ℝ) j := by
  rw [Measure.real, Measure.dirac_apply' _ (hc (measurableSet_singleton j))]
  by_cases h : j = c y
  · subst h
    rw [Pi.single_eq_same, indicator_of_mem (show y ∈ c ⁻¹' {c y} from rfl), Pi.one_apply,
      ENNReal.toReal_one]
  · rw [Pi.single_eq_of_ne h, indicator_of_notMem
      (show y ∉ c ⁻¹' {j} from fun hy => h (mem_singleton_iff.1 hy).symm), ENNReal.toReal_zero]

end Cells



theorem gammaNormalizedLaw_merge {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] {α : I → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hs : 0 < ∑ i, α i) (f : I → J) :
    (gammaNormalizedLaw α).map
        (fun w j => ∑ i ∈ Finset.univ.filter (fun i => f i = j), w i) =
      gammaNormalizedLaw fun j => ∑ i ∈ Finset.univ.filter (fun i => f i = j), α i := by
  classical
  let mI : MeasurableSpace I := ⊤
  let mJ : MeasurableSpace J := ⊤
  have : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  have : MeasurableSingletonClass J := ⟨fun _ => trivial⟩
  set s := ∑ i, α i with hsdef
  let q : Measure I := ∑ i, ENNReal.ofReal (α i / s) • Measure.dirac i
  have h0 (i : I) : 0 ≤ α i / s := div_nonneg (hα i) hs.le
  have hq (S : Set I) : q S = ∑ i, ENNReal.ofReal (α i / s) * S.indicator 1 i := by
    simp only [q, sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply]
  have : IsProbabilityMeasure q := ⟨by
    rw [hq]
    simp only [indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => h0 i, ← Finset.sum_div, div_self hs.ne',
      ENNReal.ofReal_one]⟩
  have hf : Measurable f := fun _ _ => trivial
  have h1 (i : I) : s * q.real (id ⁻¹' {i}) = α i := by
    rw [Measure.real, hq, Finset.sum_eq_single i, preimage_id, indicator_of_mem (mem_singleton i),
      Pi.one_apply, mul_one, ENNReal.toReal_ofReal (h0 i), mul_div_cancel₀ _ hs.ne']
    · intro k _ hk
      rw [preimage_id, indicator_of_notMem (show k ∉ ({i} : Set I) from hk), mul_zero]
    · exact fun h => absurd (Finset.mem_univ i) h
  have h2 (j : J) : s * q.real (f ⁻¹' {j}) = ∑ i ∈ Finset.univ.filter (fun i => f i = j), α i := by
    have h3 := cellVector_comp (c := id) measurable_id f ⟨q, inferInstance⟩ j
    change q.real (f ⁻¹' {j}) = ∑ i ∈ _, q.real (id ⁻¹' {i}) at h3
    rw [h3, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => h1 i
  have h4 := map_cellVector_stickLaw hs q (measurable_id (α := I))
  have h5 := map_cellVector_stickLaw hs q hf
  simp only [h1] at h4
  simp only [h2] at h5
  have hm : Measurable fun (w : I → ℝ) (j : J) =>
      ∑ i ∈ Finset.univ.filter (fun i => f i = j), w i := by fun_prop
  rw [← h4, ← h5, Measure.map_map hm (measurable_cellVector measurable_id)]
  exact congrArg (fun g => (stickLaw s hs q).map g)
    (funext fun p => funext fun j => (cellVector_comp measurable_id f p j).symm)

variable [StandardBorelSpace E] [Nonempty E]



theorem stickLaw_add {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (q p v : Measure E)
    [IsProbabilityMeasure q] [IsProbabilityMeasure p] [IsProbabilityMeasure v]
    (hv : ENNReal.ofReal (s + r) • v = ENNReal.ofReal s • q + ENNReal.ofReal r • p) :
    ((betaMeasure s r).prod ((stickLaw s hs q).prod (stickLaw r hr p))).map
      (fun t => combine t.1 t.2.1 t.2.2) = stickLaw (s + r) (add_pos hs hr) v := by
  have := isProbabilityMeasureBeta hs hr
  have hm : Measurable fun t : ℝ × ProbabilityMeasure E × ProbabilityMeasure E =>
      combine t.1 t.2.1 t.2.2 :=
    measurable_combine measurable_fst measurable_snd.fst measurable_snd.snd
  refine law_eq_of_partitions fun I c hc => ?_
  classical
  have hcm := measurable_cellVector hc
  set α : (I → Bool) → ℝ := fun j => s * q.real (c ⁻¹' {j}) with hα
  set β : (I → Bool) → ℝ := fun j => r * p.real (c ⁻¹' {j}) with hβ
  have hα0 (j : I → Bool) : 0 ≤ α j := mul_nonneg hs.le measureReal_nonneg
  have hβ0 (j : I → Bool) : 0 ≤ β j := mul_nonneg hr.le measureReal_nonneg
  have hαs : ∑ j, α j = s := sum_scaled_weight hc q s
  have hβs : ∑ j, β j = r := sum_scaled_weight hc p r
  have h1 : (fun j => (s + r) * v.real (c ⁻¹' {j})) = α + β :=
    funext fun j => scaled_real_add hs.le hr.le hv _
  have h2 : (cellVector c ∘ fun t : ℝ × ProbabilityMeasure E × ProbabilityMeasure E =>
      combine t.1 t.2.1 t.2.2) =ᵐ[(betaMeasure s r).prod ((stickLaw s hs q).prod
        (stickLaw r hr p))] (fun t : ℝ × ((I → Bool) → ℝ) × ((I → Bool) → ℝ) =>
          t.1 • t.2.1 + (1 - t.1) • t.2.2) ∘
            Prod.map id (Prod.map (cellVector c) (cellVector c)) := by
    have h3 : ∀ᵐ t ∂((betaMeasure s r).prod ((stickLaw s hs q).prod (stickLaw r hr p))),
        0 < t.1 ∧ t.1 < 1 := Measure.quasiMeasurePreserving_fst.ae (beta_open_interval s r)
    filter_upwards [h3] with t ht
    exact cellVector_combine t.1 ht t.2.1 t.2.2
  have h4 : Measurable fun t : ℝ × ((I → Bool) → ℝ) × ((I → Bool) → ℝ) =>
      t.1 • t.2.1 + (1 - t.1) • t.2.2 := by fun_prop
  have h5 := Measure.map_prod_map (betaMeasure s r) ((stickLaw s hs q).prod (stickLaw r hr p))
    measurable_id (hcm.prodMap hcm)
  rw [Measure.map_id, ← Measure.map_prod_map _ _ hcm hcm, map_cellVector_stickLaw hs q hc,
    map_cellVector_stickLaw hr p hc] at h5
  have h6 := gammaNormalizedLaw_add hα0 hβ0 (hαs.symm ▸ hs) (hβs.symm ▸ hr)
  rw [hαs, hβs] at h6
  rw [Measure.map_map hcm hm, Measure.map_congr h2, ← Measure.map_map h4
    (measurable_id.prodMap (hcm.prodMap hcm)), ← h5, h6, map_cellVector_stickLaw _ v hc, h1]

section Conjugacy

variable {s : ℝ} (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q] {U : Kernel E E}
  [IsMarkovKernel U]
  (hU : ∀ y, ENNReal.ofReal (s + 1) • U y = ENNReal.ofReal s • q + Measure.dirac y)
include hU

 
theorem compProd_evaluation_cells {J : Type*} [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {c : E → J} (hc : Measurable c) (S : Finset J)
    {A : Set (J → ℝ)} (hA : MeasurableSet A) :
    (stickLaw s hs q ⊗ₘ evaluation E) ((cellVector c ⁻¹' A) ×ˢ (c ⁻¹' S)) =
      (q ⊗ₘ stickKernel (s + 1) (by positivity) U) ((c ⁻¹' S) ×ˢ (cellVector c ⁻¹' A)) := by
  classical
  have hcm := measurable_cellVector hc
  have hS : MeasurableSet (c ⁻¹' (S : Set J)) := hc S.measurableSet
  set α : J → ℝ := fun j => s * q.real (c ⁻¹' {j}) with hα
  have hα0 (j : J) : 0 ≤ α j := mul_nonneg hs.le measureReal_nonneg
  have hαs : ∑ j, α j = s := sum_scaled_weight hc q s
  have h1 (j : J) : ENNReal.ofReal (α j / ∑ i, α i) = q (c ⁻¹' {j}) := by
    rw [hαs, hα, mul_div_cancel_left₀ _ hs.ne']
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  have h2 (y : E) : (stickLaw (s + 1) (by positivity) (U y)).map (cellVector c) =
      gammaNormalizedLaw (α + Pi.single (c y) 1) := by
    rw [map_cellVector_stickLaw _ _ hc]
    refine congrArg gammaNormalizedLaw (funext fun j => ?_)
    have h3 := scaled_real_add (p := Measure.dirac y) hs.le zero_le_one
      (by rw [hU y, ENNReal.ofReal_one, one_smul]) (c ⁻¹' {j})
    rw [h3, one_mul, Pi.add_apply, dirac_real_cell hc]
  have h4 : ∫⁻ m in cellVector c ⁻¹' A, (m : Measure E) (c ⁻¹' S) ∂(stickLaw s hs q) =
      ∑ j ∈ S, q (c ⁻¹' {j}) * gammaNormalizedLaw (α + Pi.single j 1) A := by
    simp only [apply_preimage_eq_sum hc]
    have h3 (j : J) : Measurable fun m => ENNReal.ofReal (cellVector c m j) :=
      ENNReal.measurable_ofReal.comp ((measurable_pi_apply j).comp hcm)
    rw [lintegral_finsetSum _ fun j _ => h3 j]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h5 : Measurable fun w : J → ℝ => ENNReal.ofReal (w j) := by fun_prop
    rw [← setLIntegral_map hA h5 hcm, map_cellVector_stickLaw hs q hc, ← withDensity_apply _ hA,
      gammaNormalizedLaw_withDensity hα0 (hαs.symm ▸ hs), h1, smul_apply, smul_eq_mul]
  have h6 : ∫⁻ y in c ⁻¹' S, stickLaw (s + 1) (by positivity) (U y) (cellVector c ⁻¹' A) ∂q =
      ∑ j ∈ S, q (c ⁻¹' {j}) * gammaNormalizedLaw (α + Pi.single j 1) A := by
    have h7 (y : E) : stickLaw (s + 1) (by positivity) (U y) (cellVector c ⁻¹' A) =
        gammaNormalizedLaw (α + Pi.single (c y) 1) A := by
      rw [← h2 y, Measure.map_apply hcm hA]
    have h8 := setLIntegral_map (μ := q) S.measurableSet (measurable_of_countable
      fun j => gammaNormalizedLaw (α + Pi.single j 1) A) hc
    simp only [h7]
    rw [← h8, lintegral_finset]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Measure.map_apply hc (measurableSet_singleton j), mul_comm]
  rw [Measure.compProd_apply_prod (hcm hA) hS, Measure.compProd_apply_prod hS (hcm hA)]
  exact h4.trans h6.symm



theorem stickLaw_conjugacy : (stickLaw s hs q ⊗ₘ evaluation E).map Prod.swap =
    q ⊗ₘ stickKernel (s + 1) (by positivity) U := by
  set ρ := stickLaw s hs q ⊗ₘ evaluation E with hρ
  set τ := q ⊗ₘ stickKernel (s + 1) (by positivity) U with hτ
  refine Measure.ext_prod fun {B A} hB hA => ?_
  rw [Measure.map_apply measurable_swap (hB.prod hA), preimage_swap_prod]
  have h1 : (ρ.restrict (Prod.snd ⁻¹' B)).map Prod.fst =
      (τ.restrict (Prod.fst ⁻¹' B)).map Prod.snd := by
    refine law_eq_of_partitions fun I c hc => ?_
    classical
    let d : E → (I → Bool) × Bool := fun x => (c x, decide (x ∈ B))
    have hd : Measurable d := by
      refine hc.prodMk (measurable_to_bool ?_)
      have h2 : (fun x => decide (x ∈ B)) ⁻¹' {true} = B := by
        ext x
        exact decide_eq_true_iff
      rw [h2]
      exact hB
    have h3 : B = d ⁻¹' ((Finset.univ.filter fun j => j.2 = true :
        Finset ((I → Bool) × Bool)) : Set ((I → Bool) × Bool)) := by
      ext x
      simp [d]
    let T : ((I → Bool) × Bool → ℝ) → (I → Bool) → ℝ := fun w k =>
      ∑ j ∈ Finset.univ.filter (fun j : (I → Bool) × Bool => j.1 = k), w j
    have hT : Measurable T := by fun_prop
    have h4 : cellVector c = T ∘ cellVector d :=
      funext fun p => funext fun k => cellVector_comp hd Prod.fst p k
    have hcm := measurable_cellVector hc
    ext A hA
    rw [Measure.map_apply hcm hA, Measure.map_apply hcm hA,
      Measure.map_apply measurable_fst (hcm hA), Measure.map_apply measurable_snd (hcm hA),
      Measure.restrict_apply (measurable_fst (hcm hA)),
      Measure.restrict_apply (measurable_snd (hcm hA)), inter_comm (Prod.snd ⁻¹' _), ← prod_eq,
      ← prod_eq, h4, preimage_comp]
    conv_lhs => rw [h3]
    conv_rhs => rw [h3]
    exact compProd_evaluation_cells hs q hU hd _ (hT hA)
  have h2 : (ρ.restrict (Prod.snd ⁻¹' B)).map Prod.fst A =
      (τ.restrict (Prod.fst ⁻¹' B)).map Prod.snd A := by rw [h1]
  rwa [Measure.map_apply measurable_fst hA, Measure.map_apply measurable_snd hA,
    Measure.restrict_apply (measurable_fst hA), Measure.restrict_apply (measurable_snd hA),
    inter_comm (Prod.snd ⁻¹' _), ← prod_eq, ← prod_eq] at h2

 
theorem lintegral_conjugacy {f : E → ProbabilityMeasure E → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) :
    ∫⁻ m, ∫⁻ y, f y m ∂(m : Measure E) ∂(stickLaw s hs q) =
      ∫⁻ y, ∫⁻ m, f y m ∂(stickLaw (s + 1) (by positivity) (U y)) ∂q := by
  have h1 : ∫⁻ p, Function.uncurry f p.swap ∂(stickLaw s hs q ⊗ₘ evaluation E) =
      ∫⁻ m, ∫⁻ y, f y m ∂(evaluation E m) ∂(stickLaw s hs q) :=
    Measure.lintegral_compProd (f := fun p => Function.uncurry f p.swap) (hf.comp measurable_swap)
  have h2 : ∫⁻ p, Function.uncurry f p ∂(q ⊗ₘ stickKernel (s + 1) (by positivity) U) =
      ∫⁻ y, ∫⁻ m, f y m ∂(stickKernel (s + 1) (by positivity) U y) ∂q :=
    Measure.lintegral_compProd hf
  have h3 := congrArg (fun μ => ∫⁻ p, Function.uncurry f p ∂μ) (stickLaw_conjugacy hs q hU)
  rw [lintegral_map hf measurable_swap, h1, h2] at h3
  exact h3

end Conjugacy

end CovarianceLoss.GaussianInterval

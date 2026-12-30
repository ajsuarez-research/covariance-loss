import CovarianceLoss.SeriesAtoms.LevyCriterion
import Mathlib.Probability.CDF















namespace CovarianceLoss.SeriesAtoms

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {H : Type*}

 
def atoms (μ : Measure Ω) (X : Ω → H) : Set H := {x | μ {ω | X ω = x} ≠ 0}



noncomputable def atomicMass (μ : Measure Ω) (X : Ω → H) : ℝ≥0∞ := μ {ω | X ω ∈ atoms μ X}

theorem atomicMass_le_one [IsProbabilityMeasure μ] (X : Ω → H) : atomicMass μ X ≤ 1 := prob_le_one

theorem atoms_congr {X Y : Ω → H} (h : X =ᵐ[μ] Y) : atoms μ X = atoms μ Y := by
  ext x
  have h1 : μ {ω | X ω = x} = μ {ω | Y ω = x} := by
    refine measure_congr ?_
    filter_upwards [h] with ω hω
    rw [hω]
  change μ {ω | X ω = x} ≠ 0 ↔ μ {ω | Y ω = x} ≠ 0
  rw [h1]

theorem atomicMass_congr {X Y : Ω → H} (h : X =ᵐ[μ] Y) : atomicMass μ X = atomicMass μ Y := by
  rw [atomicMass, atomicMass, atoms_congr h]
  refine measure_congr ?_
  filter_upwards [h] with ω hω
  rw [hω]

 
theorem measure_le_atomicMass (X : Ω → H) (x : H) : μ {ω | X ω = x} ≤ atomicMass μ X := by
  by_cases h : μ {ω | X ω = x} = 0
  · exact h.le.trans zero_le
  · exact measure_mono fun ω (hω : X ω = x) => show X ω ∈ atoms μ X from hω ▸ h

theorem atomicMass_const [IsProbabilityMeasure μ] (x : H) : atomicMass μ (fun _ => x) = 1 := by
  refine le_antisymm prob_le_one ?_
  refine le_trans (le_of_eq ?_) (measure_le_atomicMass (fun _ => x) x)
  simp

 
theorem atomicMass_eq_zero_iff {X : Ω → H} : atomicMass μ X = 0 ↔ ∀ x, μ {ω | X ω = x} = 0 := by
  refine ⟨fun h x => nonpos_iff_eq_zero.1 ((measure_le_atomicMass X x).trans h.le), fun h => ?_⟩
  have h1 : atoms μ X = ∅ := Set.eq_empty_of_forall_notMem fun x hx => hx (h x)
  rw [atomicMass, h1]
  simp

variable [MeasurableSpace H]

theorem countable_atoms [MeasurableSingletonClass H] [IsFiniteMeasure μ] {X : Ω → H}
    (hX : Measurable X) : (atoms μ X).Countable := by
  have h := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) (As := fun x => {ω | X ω = x})
    (fun x => hX (measurableSet_singleton x))
    (fun x y hxy => Set.disjoint_left.2 fun ω h1 h2 => hxy (h1.symm.trans h2))
  exact h.mono fun x hx => pos_iff_ne_zero.2 hx

variable [NormedAddCommGroup H] [BorelSpace H] [SecondCountableTopology H]

 
theorem measure_notMem_atoms_add_eq [IsFiniteMeasure μ] {U V : Ω → H} (hUV : IndepFun U V μ)
    (hU : Measurable U) (hV : Measurable V) (s : H) :
    μ {ω | U ω ∉ atoms μ U ∧ U ω + V ω = s} = 0 := by
  have hA : MeasurableSet (atoms μ U)ᶜ := (countable_atoms hU).measurableSet.compl
  have hD : MeasurableSet {z : H × H | z.2 ∉ atoms μ U ∧ z.2 + z.1 = s} :=
    (measurable_snd hA).inter (measurableSet_eq_fun (measurable_snd.add measurable_fst)
      measurable_const)
  have h1 : μ {ω | U ω ∉ atoms μ U ∧ U ω + V ω = s} =
      ((μ.map V).prod (μ.map U)) {z : H × H | z.2 ∉ atoms μ U ∧ z.2 + z.1 = s} := by
    rw [← (indepFun_iff_map_prod_eq_prod_map_map hV.aemeasurable hU.aemeasurable).1 hUV.symm,
      Measure.map_apply (hV.prodMk hU) hD]
    rfl
  rw [h1, Measure.measure_prod_null hD]
  refine ae_of_all _ fun y => ?_
  change (μ.map U) (Prod.mk y ⁻¹' {z : H × H | z.2 ∉ atoms μ U ∧ z.2 + z.1 = s}) = 0
  rw [Measure.map_apply hU (measurable_prodMk_left hD)]
  by_cases hy : s - y ∈ atoms μ U
  · refine measure_mono_null (fun ω hω => ?_) measure_empty
    have h2 : U ω = s - y := eq_sub_of_add_eq hω.2
    exact hω.1 (h2 ▸ hy)
  · refine measure_mono_null (fun ω hω => ?_) (not_ne_iff.1 hy)
    exact eq_sub_of_add_eq hω.2



theorem atomicMass_add [IsFiniteMeasure μ] {U V : Ω → H} (hUV : IndepFun U V μ)
    (hU : Measurable U) (hV : Measurable V) :
    atomicMass μ (fun ω => U ω + V ω) = atomicMass μ U * atomicMass μ V := by
  have h1 {x y : H} (hx : x ∈ atoms μ U) (hy : y ∈ atoms μ V) :
      x + y ∈ atoms μ (fun ω => U ω + V ω) := by
    have h2 := hUV.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton x)
      (measurableSet_singleton y)
    have h3 : μ (U ⁻¹' {x} ∩ V ⁻¹' {y}) ≠ 0 := by
      rw [h2]
      exact mul_ne_zero hx hy
    refine fun h4 => h3 (measure_mono_null (fun ω hω => ?_) h4)
    have h5 : U ω = x := hω.1
    have h6 : V ω = y := hω.2
    change U ω + V ω = x + y
    rw [h5, h6]
  have h2 : {ω | U ω + V ω ∈ atoms μ (fun ω => U ω + V ω)} =ᵐ[μ]
      (U ⁻¹' atoms μ U ∩ V ⁻¹' atoms μ V : Set Ω) := by
    have hc := countable_atoms (μ := μ) (hU.add hV)
    have h3 : ∀ᵐ ω ∂μ, ∀ s ∈ atoms μ (fun ω => U ω + V ω),
        ¬(U ω ∉ atoms μ U ∧ U ω + V ω = s) := (ae_ball_iff hc).2 fun s _ =>
      measure_eq_zero_iff_ae_notMem.1 (measure_notMem_atoms_add_eq hUV hU hV s)
    have h4 : ∀ᵐ ω ∂μ, ∀ s ∈ atoms μ (fun ω => U ω + V ω),
        ¬(V ω ∉ atoms μ V ∧ V ω + U ω = s) := (ae_ball_iff hc).2 fun s _ =>
      measure_eq_zero_iff_ae_notMem.1 (measure_notMem_atoms_add_eq hUV.symm hV hU s)
    filter_upwards [h3, h4] with ω h5 h6
    refine ⟨fun h7 => ⟨?_, ?_⟩, fun h7 => h1 h7.1 h7.2⟩
    · exact not_not.1 fun h8 => h5 _ h7 ⟨h8, rfl⟩
    · exact not_not.1 fun h8 => h6 _ h7 ⟨h8, add_comm _ _⟩
  rw [atomicMass, measure_congr h2, hUV.measure_inter_preimage_eq_mul _ _
    (countable_atoms hU).measurableSet (countable_atoms hV).measurableSet]
  rfl

section Series

variable {X : ℕ → Ω → H} {S : Ω → H}

theorem atomicMass_sum (hm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ) (n : ℕ) :
    atomicMass μ (fun ω => ∑ i ∈ range n, X i ω) = ∏ i ∈ range n, atomicMass μ (X i) := by
  have hP : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  induction n with
  | zero => simpa using atomicMass_const (μ := μ) (0 : H)
  | succ n ih =>
    rw [prod_range_succ, ← ih]
    simp only [sum_range_succ]
    refine atomicMass_add (indepFun_of_eventsOf hm hX (I := Set.Iio n) (J := {n}) ?_
      (measurable_partialSum X n) (measurable_eventsOf rfl))
      ((measurable_partialSum X n).mono (eventsOf_le hm _) le_rfl) (hm n)
    exact Set.disjoint_singleton_right.2 (lt_irrefl n)

variable [CompleteSpace H]



theorem atomicMass_eq_prod_mul (hm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hS : ∀ᵐ ω ∂μ, Tendsto (fun m => ∑ i ∈ range m, X i ω) atTop (𝓝 (S ω))) (n : ℕ) :
    atomicMass μ S = (∏ i ∈ range n, atomicMass μ (X i)) * atomicMass μ (tailSum X n) := by
  have hP : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have h1 : S =ᵐ[μ] fun ω => ∑ i ∈ range n, X i ω + tailSum X n ω := by
    filter_upwards [hS] with ω h
    exact (sum_add_tailSum h n).symm
  rw [atomicMass_congr h1, ← atomicMass_sum hm hX]
  refine atomicMass_add (indepFun_of_eventsOf hm hX (I := Set.Iio n) (J := Set.Ici n) ?_
    (measurable_partialSum X n) (measurable_tailSum X n))
    ((measurable_partialSum X n).mono (eventsOf_le hm _) le_rfl)
    ((measurable_tailSum X n).mono (eventsOf_le hm _) le_rfl)
  exact Set.disjoint_left.2 fun i hi hi' => absurd (Set.mem_Iio.1 hi) (not_lt.2 hi')

 
theorem atomicMass_le_atomicMass (hm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hS : ∀ᵐ ω ∂μ, Tendsto (fun m => ∑ i ∈ range m, X i ω) atTop (𝓝 (S ω))) (i : ℕ) :
    atomicMass μ S ≤ atomicMass μ (X i) := by
  have hP : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  rw [atomicMass_eq_prod_mul hm hX hS (i + 1), prod_range_succ]
  calc (∏ j ∈ range i, atomicMass μ (X j)) * atomicMass μ (X i) * atomicMass μ (tailSum X (i + 1))
      ≤ 1 * atomicMass μ (X i) * 1 := by
        gcongr
        · exact prod_le_one fun j _ => atomicMass_le_one _
        · exact atomicMass_le_one _
    _ = atomicMass μ (X i) := by rw [one_mul, mul_one]

 
theorem one_sub_le_atomicMass_tailSum [IsProbabilityMeasure μ] (hm : ∀ i, Measurable (X i))
    (b : ℕ → H) (n : ℕ) :
    1 - ∑' k, μ {ω | X (k + n) ω ≠ b (k + n)} ≤ atomicMass μ (tailSum X n) := by
  have hT : Measurable (tailSum X n) := (measurable_tailSum X n).mono (eventsOf_le hm _) le_rfl
  set x : H := limUnder atTop fun m => ∑ i ∈ Ico n m, b i with hx
  refine le_trans ?_ (measure_le_atomicMass (tailSum X n) x)
  have h1 : {ω | tailSum X n ω = x}ᶜ ⊆ ⋃ k, {ω | X (k + n) ω ≠ b (k + n)} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hcon
    refine hω ?_
    have h2 : (fun m => ∑ i ∈ Ico n m, X i ω) = fun m => ∑ i ∈ Ico n m, b i := by
      funext m
      refine sum_congr rfl fun i hi => ?_
      have h3 := hcon (i - n)
      rwa [Nat.sub_add_cancel (mem_Ico.1 hi).1] at h3
    change limUnder atTop (fun m => ∑ i ∈ Ico n m, X i ω) = x
    rw [h2]
  have h2 : μ {ω | tailSum X n ω = x}ᶜ = 1 - μ {ω | tailSum X n ω = x} :=
    prob_compl_eq_one_sub (hT (measurableSet_singleton x))
  have h3 := (measure_mono h1).trans (measure_iUnion_le (μ := μ) _)
  rw [h2] at h3
  exact tsub_le_iff_tsub_le.1 h3



theorem tendsto_prod_atomicMass (hm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hS : ∀ᵐ ω ∂μ, Tendsto (fun m => ∑ i ∈ range m, X i ω) atTop (𝓝 (S ω))) {b : ℕ → H}
    (hb : ∑' i, μ {ω | X i ω ≠ b i} ≠ ∞) :
    Tendsto (fun n => ∏ i ∈ range n, atomicMass μ (X i)) atTop (𝓝 (atomicMass μ S)) := by
  have hP : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have h1 : Tendsto (fun n => atomicMass μ (tailSum X n)) atTop (𝓝 1) := by
    set q : ℕ → ℝ≥0∞ := fun n => ∑' k, μ {ω | X (k + n) ω ≠ b (k + n)} with hq
    have h2 : Tendsto q atTop (𝓝 0) :=
      ENNReal.tendsto_sum_nat_add (fun i => μ {ω | X i ω ≠ b i}) hb
    have h3 : Tendsto (fun n => 1 - q n) atTop (𝓝 (1 - 0)) :=
      ENNReal.Tendsto.sub tendsto_const_nhds h2 (Or.inl ENNReal.one_ne_top)
    rw [tsub_zero] at h3
    have h4 (n : ℕ) : 1 - q n ≤ atomicMass μ (tailSum X n) :=
      one_sub_le_atomicMass_tailSum hm b n
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h3 tendsto_const_nhds h4
      fun n => atomicMass_le_one _
  have h2 : Tendsto (fun n => atomicMass μ S * (atomicMass μ (tailSum X n))⁻¹) atTop
      (𝓝 (atomicMass μ S * 1⁻¹)) :=
    ENNReal.Tendsto.const_mul h1.inv (Or.inr (measure_ne_top _ _))
  rw [inv_one, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [h1.eventually_ne one_ne_zero] with n hn
  rw [atomicMass_eq_prod_mul hm hX hS n, mul_assoc, ENNReal.mul_inv_cancel hn (measure_ne_top _ _),
    mul_one]

 
theorem atomicMass_eq_one_iff (hm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hS : ∀ᵐ ω ∂μ, Tendsto (fun m => ∑ i ∈ range m, X i ω) atTop (𝓝 (S ω))) {b : ℕ → H}
    (hb : ∑' i, μ {ω | X i ω ≠ b i} ≠ ∞) :
    atomicMass μ S = 1 ↔ ∀ i, atomicMass μ (X i) = 1 := by
  have hP : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  refine ⟨fun h i => le_antisymm (atomicMass_le_one _)
    (h.symm.le.trans (atomicMass_le_atomicMass hm hX hS i)), fun h => ?_⟩
  refine tendsto_nhds_unique (tendsto_prod_atomicMass hm hX hS hb) ?_
  simp only [h, prod_const_one]
  exact tendsto_const_nhds

 
theorem forall_measure_eq_zero_iff (hm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hS : ∀ᵐ ω ∂μ, Tendsto (fun m => ∑ i ∈ range m, X i ω) atTop (𝓝 (S ω))) {b : ℕ → H}
    (hb : ∑' i, μ {ω | X i ω ≠ b i} ≠ ∞) :
    (∀ s, μ {ω | S ω = s} = 0) ↔ ∃ i, ∀ x, μ {ω | X i ω = x} = 0 := by
  constructor
  · intro h
    by_contra! hcon
    choose x hx using hcon
    obtain ⟨s, hs⟩ := exists_atom_of_forall_exists hm hX hS hx hb
    exact hs (h s)
  · rintro ⟨i, hi⟩ s
    by_contra hs
    obtain ⟨x, hx⟩ := exists_summand_atom hm hX hS hs i
    exact hx (hi x)

 
theorem measure_eq_zero_of_iInf_atomicMass (hm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hS : ∀ᵐ ω ∂μ, Tendsto (fun m => ∑ i ∈ range m, X i ω) atTop (𝓝 (S ω)))
    (h : ⨅ i, atomicMass μ (X i) = 0) (s : H) : μ {ω | S ω = s} = 0 :=
  nonpos_iff_eq_zero.1 ((measure_le_atomicMass S s).trans
    ((le_iInf fun i => atomicMass_le_atomicMass hm hX hS i).trans h.le))

end Series

section Real

 
theorem continuous_cdf {ν : Measure ℝ} [IsProbabilityMeasure ν] (h : ∀ x, ν {x} = 0) :
    Continuous (cdf ν) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rw [(cdf ν).mono.continuousAt_iff_leftLim_eq_rightLim, (cdf ν).rightLim_eq]
  refine le_antisymm ((cdf ν).mono.leftLim_le le_rfl) ?_
  have h1 := (cdf ν).measure_singleton x
  rw [measure_cdf, h x] at h1
  exact sub_nonpos.1 (ENNReal.ofReal_eq_zero.1 h1.symm)




theorem continuous_cdf_of_tsum_eq_top [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {S : Ω → ℝ}
    (hm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ) (hSm : Measurable S)
    (hS : ∀ᵐ ω ∂μ, Tendsto (fun m => ∑ i ∈ range m, X i ω) atTop (𝓝 (S ω)))
    (h : ∀ b : ℕ → ℝ, ∑' i, μ {ω | X i ω ≠ b i} = ∞) : Continuous (cdf (μ.map S)) := by
  refine continuous_cdf fun x => ?_
  rw [Measure.map_apply hSm (measurableSet_singleton x)]
  exact measure_eq_zero_of_tsum_eq_top hm hX hS h x

end Real

end CovarianceLoss.SeriesAtoms

import CovarianceLoss.GaussianInterval.BaselineBootstrap
import CovarianceLoss.GaussianInterval.DistinctDraws
import CovarianceLoss.GaussianInterval.EventRefresh
import CovarianceLoss.GaussianInterval.TriggerContiguity













namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling CovarianceLoss.Interior
open scoped ENNReal Topology RealInnerProductSpace

universe u

section Repeats

variable {E : Type u}

 
def repeated (n : ℕ) : Set (Fin n → E) := {x | ¬ Function.Injective x}



noncomputable def repeatTime (ω : ℕ → E) : ℕ∞ :=
  ⨅ m : ℕ, ⨅ _ : ∃ i < m, ω i = ω m, ((m + 1 : ℕ) : ℕ∞)



theorem repeatTime_le_iff (ω : ℕ → E) (n : ℕ) :
    repeatTime ω ≤ n ↔ samplePrefix n ω ∈ repeated n := by
  constructor
  · intro h hinj
    refine (ENat.add_one_le_iff (ENat.natCast_ne_top n)).1 ?_ |>.not_ge h
    refine le_iInf₂ fun m ⟨i, hi, him⟩ => ?_
    by_contra hcon
    have hm : m < n := by
      have h1 : ((m + 1 : ℕ) : ℕ∞) < ((n + 1 : ℕ) : ℕ∞) := not_le.1 hcon
      exact Nat.succ_lt_succ_iff.1 (Nat.cast_lt.1 h1)
    have h1 : (⟨i, hi.trans hm⟩ : Fin n) = ⟨m, hm⟩ := hinj him
    exact hi.ne (congrArg Fin.val h1)
  · intro h
    have h1 : ¬ Function.Injective (samplePrefix n ω) := h
    rw [Function.Injective] at h1
    push Not at h1
    obtain ⟨i, j, hij, hne⟩ := h1
    have key (i j : Fin n) (hlt : i < j) (hij : samplePrefix n ω i = samplePrefix n ω j) :
        repeatTime ω ≤ n :=
      (iInf₂_le (j : ℕ) ⟨i, hlt, hij⟩).trans (by exact_mod_cast j.2)
    rcases lt_or_gt_of_ne hne with h2 | h2
    · exact key i j h2 hij
    · exact key j i h2 hij.symm

theorem repeated_of_restrict {m n : ℕ} (h : m ≤ n) {x : Fin n → E}
    (hx : restrictHistory h x ∈ repeated m) : x ∈ repeated n := fun hinj =>
  hx (injective_restrictHistory h hinj)

 
theorem joinedHistory_mem_repeated {n : ℕ} {x : Fin n → E} {y : ℕ → E} (hy : y 0 ∈ range x) {k : ℕ}
    (hk : 1 ≤ k) : HarmonicRule.joinedHistory x k y ∈ repeated (n + k) := by
  obtain ⟨i, hi⟩ := hy
  intro hinj
  have h1 : HarmonicRule.joinedHistory x k y (Fin.castAdd k i) =
      HarmonicRule.joinedHistory x k y (Fin.natAdd n ⟨0, hk⟩) := by
    rw [HarmonicRule.joinedHistory, Fin.append_left, Fin.append_right]
    exact hi
  have h2 := congrArg Fin.val (hinj h1)
  rw [Fin.val_castAdd, Fin.val_natAdd] at h2
  have := i.2
  omega

theorem measurableSet_repeated [MeasurableSpace E] [MeasurableEq E] (n : ℕ) :
    MeasurableSet (repeated (E := E) n) := by
  have h : repeated (E := E) n = ⋃ i : Fin n, ⋃ j : Fin n, ⋃ _ : i ≠ j, {x | x i = x j} := by
    ext x
    simp only [repeated, Function.Injective, mem_ofPred_eq, mem_iUnion, not_forall, exists_prop]
    exact ⟨fun ⟨i, j, h1, h2⟩ => ⟨i, j, h2, h1⟩, fun ⟨i, j, h1, h2⟩ => ⟨i, j, h2, h1⟩⟩
  rw [h]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)

 
def newRepeat (n : ℕ) : Set (ℕ → E) := {ω | ω n ∈ range (samplePrefix n ω)}

theorem measurableSet_newRepeat [MeasurableSpace E] [MeasurableEq E] (n : ℕ) :
    MeasurableSet[prefixFiltration E (n + 1)] (newRepeat (E := E) n) := by
  have h1 : newRepeat (E := E) n = samplePrefix (n + 1) ⁻¹'
      ⋃ i : Fin n, {x : Fin (n + 1) → E | x i.castSucc = x (Fin.last n)} := by
    ext ω
    simp only [newRepeat, mem_ofPred_eq, mem_range, mem_preimage, mem_iUnion]
    rfl
  rw [h1]
  exact comap_measurable (samplePrefix (n + 1)) (MeasurableSet.iUnion fun i =>
    measurableSet_eq_fun (measurable_pi_apply i.castSucc) (measurable_pi_apply (Fin.last n)))

 
theorem measure_newRepeat [MeasurableSpace E] [MeasurableEq E] (P : Measure E)
    [IsProbabilityMeasure P] [NullSingletonClass P] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => P) (newRepeat n) = 0 := by
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [ae_injective_samplePrefix P] with ω hω
  rintro ⟨i, hi⟩
  have h1 : (i.castSucc : Fin (n + 1)) = Fin.last n := hω (n + 1) hi
  exact (Fin.castSucc_lt_last i).ne h1

 
theorem ae_repeatTime_eq_top [MeasurableSpace E] [MeasurableEq E] (P : Measure E)
    [IsProbabilityMeasure P] [NullSingletonClass P] :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), repeatTime ω = ⊤ := by
  filter_upwards [ae_injective_samplePrefix P] with ω hω
  refine ENat.eq_top_iff_forall_gt.2 fun n => not_le.1 fun h => ?_
  exact (repeatTime_le_iff ω n).1 h (hω n)

end Repeats

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] [MeasurableEq E] {a : ℝ} (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀] (ha : 0 < a)

 
noncomputable def repeatRule : HarmonicRule E a :=
  refreshOn Q₀ ha.le (S := repeated) measurableSet_repeated

variable {n : ℕ} {x : Fin n → E}

theorem repeatRule_smoothing_of_injective (hx : Function.Injective x) (y : E) :
    (repeatRule Q₀ ha).smoothing n (x, y) = Measure.dirac y :=
  refreshOn_smoothing_of_notMem Q₀ ha.le measurableSet_repeated (fun h => h hx) y

theorem repeatRule_smoothing_of_repeated (hx : x ∈ repeated n) (y : E) :
    (repeatRule Q₀ ha).smoothing n (x, y) = (repeatRule Q₀ ha).opinion n x :=
  refreshOn_smoothing_of_mem Q₀ ha.le measurableSet_repeated hx y

variable [MeasurableSingletonClass E]

 
theorem repeatRule_opinion_of_injective (hx : Function.Injective x) :
    (repeatRule Q₀ ha).opinion n x = (polyaRule Q₀ ha).opinion n x :=
  refreshOn_opinion_of_never Q₀ ha measurableSet_repeated fun _ hm h =>
    h (injective_restrictHistory hm.le hx)

 
theorem repeatRule_real_range [NullSingletonClass Q₀] (hx : Function.Injective x) :
    ((repeatRule Q₀ ha).opinion n x).real (range x) = n / (a + n) := by
  have h1 : MeasurableSet (range x) := (finite_range x).measurableSet
  have h2 (i : Fin n) : Measure.dirac (x i) (range x) = 1 := by
    rw [Measure.dirac_apply' _ h1, indicator_of_mem (mem_range_self i), Pi.one_apply]
  rw [repeatRule_opinion_of_injective Q₀ ha hx, polyaRule_opinion, measureReal_def, add_apply,
    smul_apply, sum_apply]
  simp only [smul_apply, h2, (finite_range x).measure_zero Q₀, smul_eq_mul, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_zero, zero_add, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity), div_eq_mul_inv]

 
theorem real_continuation_repeatRule [NullSingletonClass Q₀] (hx : Function.Injective x) :
    (continuation ((repeatRule Q₀ ha).future n) x).real {y | y 0 ∈ range x} = n / (a + n) := by
  rw [real_continuation_zero _ n x (finite_range x).measurableSet, repeatRule_real_range Q₀ ha hx]

section Terminal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ : E → H} {B : ℝ}

omit [MeasurableSingletonClass E] in
 
theorem terminalFeature_repeatRule (Φ : E → H) {y : ℕ → E} (hy : y 0 ∈ range x) :
    (repeatRule Q₀ ha).terminalFeature Φ n x y =
      ∫ z, Φ z ∂(repeatRule Q₀ ha).opinion (n + 1) (joinedHistory x 1 y) :=
  terminalFeature_eq_of_constant Φ fun _ hk =>
    refreshOn_opinion_block Q₀ ha.le measurableSet_repeated y hk fun _ hj _ =>
      joinedHistory_mem_repeated hy hj

variable [CompleteSpace H] (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)

include hΦ hB

omit [MeasurableSingletonClass E] in
 
theorem norm_terminalFeature_sub_repeatRule (hx : Function.Injective x) {y : ℕ → E}
    (hy : y 0 ∈ range x) :
    ‖(repeatRule Q₀ ha).terminalFeature Φ n x y - ∫ z, Φ z ∂(repeatRule Q₀ ha).opinion n x‖ =
      ‖Φ (y 0) - ∫ z, Φ z ∂(repeatRule Q₀ ha).opinion n x‖ / (a + n + 1) := by
  have hi (q : Measure E) [IsProbabilityMeasure q] : Integrable Φ q :=
    Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  have h1 : (1 : ℝ) ≤ a + n + 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h2 : joinedHistory x 1 y = Fin.snoc (α := fun _ => E) x (y 0) := by
    rw [joinedHistory_succ, joinedHistory_zero]
  have h3 := harmonic_feature_step (Φ := Φ) (by positivity) (inv_le_one_of_one_le₀ h1)
    ((repeatRule Q₀ ha).update n x (y 0)) (hi _) (hi _)
  rw [repeatRule_smoothing_of_injective Q₀ ha hx, integral_dirac' _ _ hΦ] at h3
  rw [terminalFeature_repeatRule Q₀ ha Φ hy, h2, h3, norm_smul,
    Real.norm_of_nonneg (by positivity), inv_mul_eq_div]

omit [MeasurableSingletonClass E] in
 
theorem norm_terminalFeature_sub_repeatRule_le (hx : Function.Injective x) {y : ℕ → E}
    (hy : y 0 ∈ range x) :
    ‖(repeatRule Q₀ ha).terminalFeature Φ n x y - ∫ z, Φ z ∂(repeatRule Q₀ ha).opinion n x‖ ≤
      2 * B / (a + n + 1) := by
  have h1 : ‖∫ z, Φ z ∂(repeatRule Q₀ ha).opinion n x‖ ≤ B := by
    have h := norm_integral_le_of_norm_le_const (μ := (repeatRule Q₀ ha).opinion n x)
      (ae_of_all _ hB)
    rwa [probReal_univ, mul_one] at h
  rw [norm_terminalFeature_sub_repeatRule Q₀ ha hΦ hB hx hy]
  refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) (by positivity)
  linarith [hB (y 0)]

variable [NullSingletonClass Q₀]

 
theorem real_terminal_error_repeatRule_le (hx : Function.Injective x) :
    (continuation ((repeatRule Q₀ ha).future n) x).real {y | 2 * B / (a + n + 1) <
      ‖(repeatRule Q₀ ha).terminalFeature Φ n x y - ∫ z, Φ z ∂(repeatRule Q₀ ha).opinion n x‖} ≤
        a / (a + n) := by
  have h1 : MeasurableSet {y : ℕ → E | y 0 ∈ range x} :=
    measurable_pi_apply 0 (finite_range x).measurableSet
  have h2 : 1 - (n : ℝ) / (a + n) = a / (a + n) := by
    have : a + n ≠ 0 := by positivity
    field_simp
    ring
  rw [← h2, ← real_continuation_repeatRule Q₀ ha hx, ← probReal_compl_eq_one_sub h1]
  exact measureReal_mono fun y hy hy0 =>
    (norm_terminalFeature_sub_repeatRule_le Q₀ ha hΦ hB hx hy0).not_gt hy

 
theorem credibleRadius_repeatRule_le (hx : Function.Injective x) {α : ℝ} (hα : a / (a + n) ≤ α) :
    (repeatRule Q₀ ha).credibleRadius Φ α n x ≤ 2 * B / (a + n + 1) := by
  have hB0 : 0 ≤ B := by
    obtain ⟨z⟩ := nonempty_of_isProbabilityMeasure Q₀
    exact (norm_nonneg _).trans (hB z)
  exact credibleRadius_le hΦ (by positivity)
    ((real_terminal_error_repeatRule_le Q₀ ha hΦ hB hx).trans hα)



theorem equalTailed_repeatRule_subset [StandardBorelSpace E] [Nonempty E] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H] (hx : Function.Injective x) (ℓ : H) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (h : a / (a + n) < α / 2) :
    equalTailed ((repeatRule Q₀ ha).terminalLaw (fun y => ⟪ℓ, Φ y⟫) n x) α ⊆
      Icc (⟪ℓ, ∫ z, Φ z ∂(repeatRule Q₀ ha).opinion n x⟫ - 2 * ‖ℓ‖ * B / (a + n + 1))
        (⟪ℓ, ∫ z, Φ z ∂(repeatRule Q₀ ha).opinion n x⟫ + 2 * ‖ℓ‖ * B / (a + n + 1)) := by
  have hmk := (repeatRule Q₀ ha).isMarkovKernel_terminalLaw (f := fun y => ⟪ℓ, Φ y⟫)
    (stronglyMeasurable_inner_left hΦ ℓ).measurable
  have h1 := equalTailed_subset_Icc ((repeatRule Q₀ ha).terminalLaw (fun y => ⟪ℓ, Φ y⟫) n x) hα
    ((real_terminalLaw_inner_le (R := repeatRule Q₀ ha) ha hΦ hB ℓ n x).trans_lt
      ((real_terminal_error_repeatRule_le Q₀ ha hΦ hB hx).trans_lt h))
  have h2 : ‖ℓ‖ * (2 * B / (a + n + 1)) = 2 * ‖ℓ‖ * B / (a + n + 1) := by ring
  rwa [h2] at h1

variable {P : Measure E} [IsProbabilityMeasure P] [NullSingletonClass P]

 
theorem terminalConcentrates_repeatRule : (repeatRule Q₀ ha).TerminalConcentrates P Φ := by
  intro ε hε δ hδ
  have hB0 : 0 ≤ B := by
    obtain ⟨z⟩ := nonempty_of_isProbabilityMeasure Q₀
    exact (norm_nonneg _).trans (hB z)
  have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (a / (a + n))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_const_mul_sqrt_div ha (2 * B)).eventually_le_const hε,
    h1.eventually_lt_const hδ] with n h2 h3
  refine (measure_eq_zero_iff_ae_notMem.2 ?_).symm
  filter_upwards [ae_injective_samplePrefix P] with ω hω
  rw [not_le, sub_zero, abs_of_nonneg measureReal_nonneg]
  refine (ENNReal.ofReal_le_ofReal ?_).trans_lt h3
  refine (measureReal_mono fun y hy => ?_).trans
    (real_terminal_error_repeatRule_le Q₀ ha hΦ hB (hω n))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [mem_ofPred_eq, Nat.cast_zero, Real.sqrt_zero, zero_mul] at hy
    exact absurd hy hε.not_gt
  · have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have h4 : √n * (2 * B / (a + n + 1)) ≤ ε := by
      refine le_trans ?_ h2
      rw [mul_div_assoc', mul_comm (√(n : ℝ)) (2 * B), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hsn.le (by positivity) (by linarith)) (by positivity)
    exact lt_of_mul_lt_mul_left (h4.trans_lt hy) hsn.le

omit [NullSingletonClass Q₀] in
 
theorem ae_tendsto_centering_repeatRule :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n : ℕ =>
      √n • (∫ y, Φ y ∂((repeatRule Q₀ ha).opinion n (samplePrefix n ω)) -
        empiricalMean Φ n (samplePrefix n ω))) atTop (𝓝 0) := by
  filter_upwards [ae_injective_samplePrefix P] with ω hω
  refine (tendsto_smul_integral_sub_empiricalMean Q₀ ha hΦ hB ω).congr fun n => ?_
  rw [repeatRule_opinion_of_injective Q₀ ha (hω n)]

end Terminal

section Contiguity

variable [NullSingletonClass Q₀] {P : Measure E} [IsProbabilityMeasure P] [NullSingletonClass P]
  [StandardBorelSpace E] [Nonempty E]

 
theorem hybridLaw_newRepeat (n : ℕ) :
    hybridLaw (repeatRule Q₀ ha) P n (newRepeat n) = ENNReal.ofReal (n / (a + n)) := by
  have hS : MeasurableSet (newRepeat (E := E) n) :=
    (prefixFiltration E).le (n + 1) _ (measurableSet_newRepeat n)
  rw [hybridLaw_apply _ P n hS]
  have h1 : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => P),
      continuation ((repeatRule Q₀ ha).future n) x {y | joinedPath x y ∈ newRepeat n} =
        ENNReal.ofReal (n / (a + n)) := by
    filter_upwards [ae_injective_pi P n] with x hx
    have h2 : {y | joinedPath x y ∈ newRepeat n} = {y : ℕ → E | y 0 ∈ range x} := by
      ext y
      have h3 := joinedPath_tail x y 0
      rw [add_zero] at h3
      change joinedPath x y n ∈ range (samplePrefix n (joinedPath x y)) ↔ y 0 ∈ range x
      rw [samplePrefix_joinedPath_self, h3]
    rw [h2, ← ofReal_measureReal, real_continuation_repeatRule Q₀ ha hx]
  rw [lintegral_congr_ae h1, lintegral_const, measure_univ, mul_one]

 
theorem not_windowContiguity_repeatRule {κ : ℝ} (hκ : 1 < κ) :
    ¬ WindowContiguity (repeatRule Q₀ ha) P κ := by
  classical
  intro h
  have hlarge : ∀ᶠ n : ℕ in atTop, n + 1 ≤ ⌊κ * n⌋₊ := by
    have h1 : Tendsto (fun n : ℕ => (κ - 1) * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.2 hκ)
    filter_upwards [h1.eventually_ge_atTop 1] with n hn
    refine Nat.le_floor ?_
    push_cast
    linarith
  have h1 := h (fun n => if n + 1 ≤ ⌊κ * n⌋₊ then newRepeat n else ∅) (fun n => by
      split_ifs with hn
      · exact (prefixFiltration E).mono hn _ (measurableSet_newRepeat n)
      · exact @MeasurableSet.empty _ (prefixFiltration E _)) (by
      refine tendsto_const_nhds.congr fun n => ?_
      split_ifs
      · exact (measure_newRepeat P n).symm
      · exact measure_empty.symm)
  have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal (n / (a + n))) atTop (𝓝 (ENNReal.ofReal 1)) := by
    refine ENNReal.tendsto_ofReal ?_
    have h3 : Tendsto (fun n : ℕ => 1 - a / (a + n)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop))
    rw [sub_zero] at h3
    refine h3.congr fun n => ?_
    have : a + n ≠ 0 := by positivity
    field_simp
    ring
  have h4 := tendsto_nhds_unique (h1.congr' ?_) h2
  · rw [ENNReal.ofReal_one] at h4
    exact zero_ne_one h4
  · filter_upwards [hlarge] with n hn
    rw [ite_eq_left hn, hybridLaw_newRepeat Q₀ ha n]

end Contiguity

section Coverage

variable [NullSingletonClass Q₀] {P : Measure E} [IsProbabilityMeasure P] [NullSingletonClass P]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}
  (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)

include hΦ hB

omit [NullSingletonClass Q₀] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem tendstoInMeasure_centering_repeatRule :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P) (fun (n : ℕ) ω =>
      √n • (∫ y, Φ y ∂((repeatRule Q₀ ha).opinion n (samplePrefix n ω)) -
        empiricalMean Φ n (samplePrefix n ω))) atTop 0 := by
  refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) (ae_tendsto_centering_repeatRule Q₀ ha hΦ hB)
  exact (((hΦ.integral_kernel (κ := (repeatRule Q₀ ha).opinion n)).comp_measurable
    (measurable_samplePrefix n)).sub ((Intervention.stronglyMeasurable_empiricalMean hΦ
      n).comp_measurable (measurable_samplePrefix n))).const_smul _ |>.aestronglyMeasurable

 
theorem tendsto_credibleBall_repeatRule (hC : featureCovariance P Φ ≠ 0) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P) {ω | ∫ y, Φ y ∂P ∈
      (repeatRule Q₀ ha).credibleBall Φ α n (samplePrefix n ω)}) atTop (𝓝 0) :=
  tendsto_measure_credibleBall_zero hΦ hB (tendstoInMeasure_centering_repeatRule Q₀ ha hΦ hB)
    (terminalConcentrates_repeatRule Q₀ ha hΦ hB) hC hα

 
theorem tendsto_equalTailed_repeatRule [StandardBorelSpace E] [Nonempty E] {ℓ : H}
    (hℓ : 0 < ⟪ℓ, featureCovariance P Φ ℓ⟫) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P) {ω | ⟪ℓ, ∫ y, Φ y ∂P⟫ ∈ equalTailed
      ((repeatRule Q₀ ha).terminalLaw (fun y => ⟪ℓ, Φ y⟫) n (samplePrefix n ω)) α}) atTop (𝓝 0) :=
  tendsto_measure_equalTailed_zero hΦ hB (tendstoInMeasure_centering_repeatRule Q₀ ha hΦ hB)
    (terminalConcentrates_repeatRule Q₀ ha hΦ hB) ha hℓ hα

end Coverage

end HarmonicRule







theorem diffuse_repeat_trigger {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (P : Measure E) [IsProbabilityMeasure P] [NullSingletonClass P] {a : ℝ} (ha : 0 < a) :
    (∀ n x, ((HarmonicRule.repeatRule P ha).smoothing n).sectR x ∘ₘ
        (HarmonicRule.repeatRule P ha).opinion n x = (HarmonicRule.repeatRule P ha).opinion n x) ∧
      (∀ κ : ℝ, 1 < κ → ¬ WindowContiguity (HarmonicRule.repeatRule P ha) P κ) ∧
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ},
        StronglyMeasurable Φ → (∀ y, ‖Φ y‖ ≤ B) →
          (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n : ℕ =>
            √n * ‖∫ y, Φ y ∂((HarmonicRule.repeatRule P ha).opinion n (samplePrefix n ω)) -
              empiricalMean Φ n (samplePrefix n ω)‖) atTop (𝓝 0)) ∧
          ∀ α ∈ Ioo (0 : ℝ) 1,
            (featureCovariance P Φ ≠ 0 → Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
              {ω | ∫ y, Φ y ∂P ∈ (HarmonicRule.repeatRule P ha).credibleBall Φ α n
                (samplePrefix n ω)}) atTop (𝓝 0)) ∧
            ∀ ℓ : H, 0 < ⟪ℓ, featureCovariance P Φ ℓ⟫ → Tendsto (fun n =>
              (Measure.infinitePi fun _ : ℕ => P) {ω | ⟪ℓ, ∫ y, Φ y ∂P⟫ ∈ equalTailed
                ((HarmonicRule.repeatRule P ha).terminalLaw (fun y => ⟪ℓ, Φ y⟫) n
                  (samplePrefix n ω)) α}) atTop (𝓝 0) := by
  refine ⟨fun n x => (HarmonicRule.repeatRule P ha).invariant n x,
    fun κ hκ => HarmonicRule.not_windowContiguity_repeatRule P ha hκ, ?_⟩
  intro H _ _ _ _ _ _ Φ B hΦ hB
  refine ⟨?_, fun α hα => ⟨fun hC =>
    HarmonicRule.tendsto_credibleBall_repeatRule P ha hΦ hB hC hα.1, fun ℓ hℓ =>
    HarmonicRule.tendsto_equalTailed_repeatRule P ha hΦ hB hℓ hα⟩⟩
  filter_upwards [HarmonicRule.ae_tendsto_centering_repeatRule (P := P) P ha hΦ hB] with ω hω
  have h1 := hω.norm
  simp only [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_zero] at h1
  exact h1

end CovarianceLoss.GaussianInterval

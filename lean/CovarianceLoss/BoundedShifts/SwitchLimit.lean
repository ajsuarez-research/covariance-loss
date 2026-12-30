import CovarianceLoss.BoundedShifts.SwitchRule
import CovarianceLoss.ClippedFourth
import CovarianceLoss.ClippedAverage
import CovarianceLoss.GaussianInterval.ExitFunctional
import CovarianceLoss.GaussianInterval.HarmonicConverse
import CovarianceLoss.TransportWeak










namespace CovarianceLoss.BoundedShifts

open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath
open CovarianceLoss.GaussianInterval.HarmonicRule (polyaRule abs_le_one_of_sq_eq_one)
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

universe u

section Histories

variable {E : Type u}

 
theorem distinctHistories_le {m m' : ∀ n, (Fin n → E) → ℝ}
    (h : ∀ n (x : Fin n → E), Function.Injective x → m n x = m' n x) :
    distinctHistories m ≤ distinctHistories m' := by
  refine le_inf (le_inf (tendsto_iff_comap.1 (tendsto_length m)) (tendsto_iff_comap.1 ?_))
    inf_le_right
  exact (tendsto_statistic m).congr' ((eventually_injective m).mono fun p hp => h p.1 p.2 hp)

end Histories

section Agreement

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ} {g : E → ℝ}
  {R R' : HarmonicRule E a}



theorem terminalLaw_congr (hg : Measurable g) {m : ℕ} {w : Fin m → E}
    (h : ∀ k (z : Fin k → E),
      R.opinion (m + k) (Fin.append w z) = R'.opinion (m + k) (Fin.append w z)) :
    R.terminalLaw g m w = R'.terminalLaw g m w := by
  have h1 : continuation (R.future m) w = continuation (R'.future m) w :=
    continuation_congr fun k z => h k z
  have h2 : pathTerminal (R.future m) g w = pathTerminal (R'.future m) g w := by
    funext p
    have h3 (k : ℕ) : R.future m k (withStart w k p) = R'.future m k (withStart w k p) := h k _
    simp only [pathTerminal, pathMean, h3]
  rw [R.terminalLaw_apply hg, R'.terminalLaw_apply hg, h1, h2]




theorem abs_integral_centredErrorLaw_sub_le (ha : 0 < a) (hg : Measurable g)
    (hg1 : ∀ z, g z ^ 2 = 1) {n : ℕ} {x : Fin n → E} (h0 : R.opinion n x = R'.opinion n x)
    (h1 : ∀ y ∈ range x, R.terminalLaw g (n + 1) (Fin.snoc (α := fun _ => E) x y) =
      R'.terminalLaw g (n + 1) (Fin.snoc (α := fun _ => E) x y)) (f : ℝ →ᵇ ℝ) :
    |(∫ z, f z ∂centredErrorLaw (R.terminalLaw g) n x) -
      ∫ z, f z ∂centredErrorLaw (R'.terminalLaw g) n x| ≤
        2 * ‖f‖ * (R.opinion n x).real (range x)ᶜ := by
  have := R.markov_opinion n
  obtain ⟨hm, he⟩ := Clipped.branch_integral R ha hg hg1 n x f
  obtain ⟨hm', he'⟩ := Clipped.branch_integral R' ha hg hg1 n x f
  rw [he, he', ← h0]
  set F := fun y => ∫ z, f z ∂(Clipped.branchLaw R hg n x y : Measure ℝ) with hF
  set F' := fun y => ∫ z, f z ∂(Clipped.branchLaw R' hg n x y : Measure ℝ) with hF'
  have hb (y : E) : ‖F y‖ ≤ ‖f‖ := f.norm_integral_le_norm _
  have hb' (y : E) : ‖F' y‖ ≤ ‖f‖ := f.norm_integral_le_norm _
  have hi : Integrable F (R.opinion n x) :=
    Integrable.of_bound hm.aestronglyMeasurable _ (ae_of_all _ hb)
  have hi' : Integrable F' (R.opinion n x) :=
    Integrable.of_bound hm'.aestronglyMeasurable _ (ae_of_all _ hb')
  have hzero (y : E) (hy : y ∈ range x) : F y = F' y := by
    simp only [hF, hF', Clipped.branchLaw, h1 y hy, HarmonicRule.predictiveMean, h0]
  have hr : MeasurableSet (range x)ᶜ := (HarmonicRule.measurableSet_range_history x).compl
  have hbound (y : E) : ‖F y - F' y‖ ≤ (range x)ᶜ.indicator (fun _ => 2 * ‖f‖) y := by
    by_cases hy : y ∈ range x
    · rw [hzero y hy, sub_self, norm_zero, indicator_of_notMem (not_not.2 hy)]
    · rw [indicator_of_mem (show y ∈ (range x)ᶜ from hy), two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hb y) (hb' y))
  change |(∫ y, F y ∂R.opinion n x) - ∫ y, F' y ∂R.opinion n x| ≤ _
  rw [← integral_sub hi hi', ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_const _).indicator hr)
    (ae_of_all _ hbound)).trans_eq ?_
  rw [integral_indicator_const _ hr, smul_eq_mul, mul_comm]

end Agreement

section Limits

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ} {g : E → ℝ}
  (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a) (hg : Measurable g)
  (hg1 : ∀ z, g z ^ 2 = 1) {R R' : HarmonicRule E a}

include hg hg1




theorem tendsto_wassersteinTwo_of_agree {H : Set (Σ n, Fin n → E)} {m : ∀ n, (Fin n → E) → ℝ}
    (hR' : ∀ n (x : Fin n → E), Function.Injective x →
      R'.opinion n x = (polyaRule Q₀ ha).opinion n x)
    (h0 : ∀ p ∈ H, Function.Injective p.2 → R.opinion p.1 p.2 = R'.opinion p.1 p.2)
    (h1 : ∀ p ∈ H, Function.Injective p.2 → ∀ y ∈ range p.2,
      R.terminalLaw g (p.1 + 1) (Fin.snoc (α := fun _ => E) p.2 y) =
        R'.terminalLaw g (p.1 + 1) (Fin.snoc (α := fun _ => E) p.2 y))
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hW : Tendsto (fun p : Σ n, Fin n → E =>
      wassersteinTwo (centredErrorLaw (R'.terminalLaw g) p.1 p.2) ν) (distinctHistories m) (𝓝 0)) :
    Tendsto (fun p : Σ n, Fin n → E =>
      wassersteinTwo (centredErrorLaw (R.terminalLaw g) p.1 p.2) ν) (distinctHistories m ⊓ 𝓟 H)
        (𝓝 0) := by
  have := R.isMarkovKernel_terminalLaw hg
  have := R'.isMarkovKernel_terminalLaw hg
  refine tendsto_of_seq_tendsto fun s hs => ?_
  have hs1 : Tendsto s atTop (distinctHistories m) := hs.mono_right inf_le_left
  have hn := (tendsto_length m).comp hs1
  have hinj := hs1.eventually (eventually_injective m)
  have hmem : ∀ᶠ i in atTop, s i ∈ H := hs.eventually (mem_inf_of_right (mem_principal_self _))
  let μ := fun i => (centredErrorLaw (R.terminalLaw g) (s i).1 (s i).2).toProbabilityMeasure
  let μ' := fun i => (centredErrorLaw (R'.terminalLaw g) (s i).1 (s i).2).toProbabilityMeasure
  have hw' : Tendsto μ' atTop (𝓝 ν.toProbabilityMeasure) :=
    tendsto_weak_of_wassersteinTwo (hW.comp hs1)
  have hw : Tendsto μ atTop (𝓝 ν.toProbabilityMeasure) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
    have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hw' f
    have h4 : Tendsto (fun i => 2 * ‖f‖ * (a / (a + ((s i).1 : ℝ)))) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        ((tendsto_const_nhds (x := a)).div_atTop (tendsto_atTop_add_const_left atTop a
          (tendsto_natCast_atTop_atTop.comp hn))).const_mul (2 * ‖f‖)
    have h3 : Tendsto (fun i => (∫ z, f z ∂(μ i : Measure ℝ)) - ∫ z, f z ∂(μ' i : Measure ℝ)) atTop
        (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h4
      filter_upwards [hinj, hmem] with i hi hi'
      refine (abs_integral_centredErrorLaw_sub_le ha hg hg1 (h0 _ hi' hi) (h1 _ hi' hi) f).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [h0 _ hi' hi, hR' _ _ hi]
      exact HarmonicRule.real_compl_range_polyaRule_le Q₀ ha _
    simpa only [sub_add_cancel, zero_add] using h3.add h2
  have hμ (i : ℕ) : μ i ∈ fourthMomentBall 3 :=
    (Clipped.centred_fourth R ha hg hg1 (s i).1 (s i).2).trans (by norm_num)
  have hν := (isClosed_fourthMomentBall 3).mem_of_tendsto hw (Eventually.of_forall hμ)
  exact tendsto_wassersteinTwo (νs := fun i => ⟨_, hμ i⟩) (ν := ⟨_, hν⟩)
    (tendsto_subtype_rng.2 hw)



theorem tendsto_wassersteinTwo_polyaRule :
    Tendsto (fun p : Σ n, Fin n → E => wassersteinTwo
      (centredErrorLaw ((polyaRule Q₀ ha).terminalLaw g) p.1 p.2) (gaussianReal 0 1))
        (distinctHistories ((polyaRule Q₀ ha).predictiveMean g)) (𝓝 0) := by
  have := (polyaRule Q₀ ha).isMarkovKernel_terminalLaw hg
  have hT := (polyaRule Q₀ ha).terminalBounds ha hg (abs_le_one_of_sq_eq_one hg1)
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨δ, hδ, N, hN⟩ := exists_wassersteinTwo_lt ha.le hT (v := 1) (by norm_num) hε
  have h1 : Tendsto (fun p : Σ n, Fin n → E => (polyaRule Q₀ ha).predictiveMean g p.1 p.2 ^ 2)
      (distinctHistories ((polyaRule Q₀ ha).predictiveMean g)) (𝓝 0) := by
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
      (tendsto_statistic ((polyaRule Q₀ ha).predictiveMean g)).pow 2
  filter_upwards [(tendsto_length _).eventually_ge_atTop N, h1.eventually_le_const hδ]
    with p hp hp'
  refine (hN p.1 hp p.2 ?_ ?_).le
  · rw [HarmonicRule.variance_opinion_of_sq_eq_one _ hg hg1, NNReal.coe_one, sub_sub_cancel_left,
      abs_neg, abs_of_nonneg (sq_nonneg _)]
    exact hp'
  · rw [HarmonicRule.futureLoss_polyaRule]
    exact hδ.le

end Limits

section Switch

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] [MeasurableEq E]
  {a : ℝ} {g : E → ℝ} (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a) {A : HarmonicRule E a}
  (hA : ∀ n (x : Fin n → E), Function.Injective x →
    A.opinion n x = (polyaRule Q₀ ha).opinion n x)
  {G : ∀ n, Set (Fin n → E)} (hG : ∀ n, MeasurableSet (G n)) (hg : Measurable g)
  (hg1 : ∀ z, g z ^ 2 = 1)

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem switchRule_opinion_eq_polyaRule (n : ℕ) (x : Fin n → E) (hx : Function.Injective x) :
    (switchRule A (polyaRule Q₀ ha) hA hG).opinion n x = (polyaRule Q₀ ha).opinion n x :=
  (switchRule_opinion_of_injective A _ hA hG hx).2

include hg hg1

 
theorem tendsto_wassersteinTwo_switch_active {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hW : Tendsto (fun p : Σ n, Fin n → E =>
      wassersteinTwo (centredErrorLaw (A.terminalLaw g) p.1 p.2) ν)
        (distinctHistories (A.predictiveMean g)) (𝓝 0)) :
    Tendsto (fun p : Σ n, Fin n → E => wassersteinTwo (centredErrorLaw
      ((switchRule A (polyaRule Q₀ ha) hA hG).terminalLaw g) p.1 p.2) ν)
        (distinctHistories ((switchRule A (polyaRule Q₀ ha) hA hG).predictiveMean g) ⊓
          𝓟 {p | p.2 ∈ G p.1}) (𝓝 0) := by
  refine tendsto_wassersteinTwo_of_agree Q₀ ha hg hg1 (R' := A) hA
    (fun p _ hx => (switchRule_opinion_of_injective A _ hA hG hx).1)
    (fun p hp hx y hy => terminalLaw_congr hg fun k z =>
      switchRule_opinion_append_of_mem A _ hA hG hx hp hy z)
    (hW.mono_left (distinctHistories_le fun n x hx => ?_))
  rw [HarmonicRule.predictiveMean, HarmonicRule.predictiveMean,
    (switchRule_opinion_of_injective A _ hA hG hx).1]

 
theorem tendsto_wassersteinTwo_switch_inactive :
    Tendsto (fun p : Σ n, Fin n → E => wassersteinTwo (centredErrorLaw
      ((switchRule A (polyaRule Q₀ ha) hA hG).terminalLaw g) p.1 p.2) (gaussianReal 0 1))
        (distinctHistories ((switchRule A (polyaRule Q₀ ha) hA hG).predictiveMean g) ⊓
          𝓟 {p | p.2 ∉ G p.1}) (𝓝 0) := by
  refine tendsto_wassersteinTwo_of_agree Q₀ ha hg hg1 (R' := polyaRule Q₀ ha)
    (fun _ _ _ => rfl) (fun p _ hx => switchRule_opinion_eq_polyaRule Q₀ ha hA hG _ _ hx)
    (fun p hp hx y hy => terminalLaw_congr hg fun k z =>
      switchRule_opinion_append_of_notMem A _ hA hG hx hp hy z)
    ((tendsto_wassersteinTwo_polyaRule Q₀ ha hg hg1).mono_left
      (distinctHistories_le fun n x hx => ?_))
  rw [HarmonicRule.predictiveMean, HarmonicRule.predictiveMean,
    switchRule_opinion_eq_polyaRule Q₀ ha hA hG _ _ hx]

end Switch

end CovarianceLoss.BoundedShifts

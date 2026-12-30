import Mathlib.Dynamics.HittingTime
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.CharFun










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

section Path

 
noncomputable def stopTime (z : ℝ) (b : ℝ≥0 → ℝ) : ℝ≥0 :=
  Function.hittingBtwn b {x | |x| = z} 0 1

 
noncomputable def stopValue (z : ℝ) (b : ℝ≥0 → ℝ) : ℝ :=
  b (stopTime z b)

variable {z : ℝ} {b : ℝ≥0 → ℝ}

theorem stopTime_le_one (z : ℝ) (b : ℝ≥0 → ℝ) : stopTime z b ≤ 1 :=
  Function.hittingBtwn_le b _ 0 1

theorem exists_abs_eq (hz : 0 < z) (hb : Continuous b) (h0 : b 0 = 0) {u : ℝ≥0} (hu : z ≤ |b u|) :
    ∃ v ≤ u, |b v| = z := by
  obtain ⟨v, hv, h⟩ := intermediate_value_Icc (zero_le (a := u)) hb.abs.continuousOn
    (show z ∈ Icc |b 0| |b u| from ⟨by rw [h0, abs_zero]; exact hz.le, hu⟩)
  exact ⟨v, hv.2, h⟩

theorem stopTime_le_of_le_abs (hz : 0 < z) (hb : Continuous b) (h0 : b 0 = 0) {u : ℝ≥0}
    (hu1 : u ≤ 1) (hu : z ≤ |b u|) : stopTime z b ≤ u := by
  obtain ⟨v, hv, h⟩ := exists_abs_eq hz hb h0 hu
  exact (Function.hittingBtwn_le_of_mem' zero_le (hv.trans hu1) h).trans hv

theorem abs_stopValue_eq (hz : 0 < z) (hb : Continuous b) (h0 : b 0 = 0)
    (h : ∃ u ≤ 1, z ≤ |b u|) : |stopValue z b| = z := by
  obtain ⟨u, hu1, hu⟩ := h
  obtain ⟨v, hv, hvz⟩ := exists_abs_eq hz hb h0 hu
  have h1 : ∃ t ∈ Icc (0 : ℝ≥0) 1, b t ∈ {x | |x| = z} := ⟨v, ⟨zero_le, hv.trans hu1⟩, hvz⟩
  have h2 : IsClosed (Icc (0 : ℝ≥0) 1 ∩ b ⁻¹' {x | |x| = z}) :=
    isClosed_Icc.inter ((isClosed_eq continuous_abs continuous_const).preimage hb)
  have h3 := h2.csInf_mem ⟨v, ⟨zero_le, hv.trans hu1⟩, hvz⟩ (OrderBot.bddBelow _)
  rw [← Function.hittingBtwn_eq_sInf_of_exists h1] at h3
  exact h3.2

theorem stopTime_eq_one (h : ∀ u ≤ 1, |b u| < z) : stopTime z b = 1 := by
  refine Function.hittingBtwn_eq_end_iff.2 fun h1 => ?_
  obtain ⟨t, ht, h2⟩ := h1
  exact absurd h2 (h t ht.2).ne

theorem abs_stopValue_le (hz : 0 < z) (hb : Continuous b) (h0 : b 0 = 0) :
    |stopValue z b| ≤ z := by
  by_cases h : ∃ u ≤ 1, z ≤ |b u|
  · exact (abs_stopValue_eq hz hb h0 h).le
  · push Not at h
    rw [stopValue, stopTime_eq_one h]
    exact (h 1 le_rfl).le



theorem abs_stopValue_lt_iff (hz : 0 < z) (hb : Continuous b) (h0 : b 0 = 0) :
    |stopValue z b| < z ↔ ∀ u ≤ 1, |b u| < z := by
  constructor
  · intro h u hu
    by_contra h1
    exact absurd (abs_stopValue_eq hz hb h0 ⟨u, hu, not_lt.1 h1⟩) h.ne
  · intro h
    rw [stopValue, stopTime_eq_one h]
    exact h 1 le_rfl

theorem stopTime_le_iff (hz : 0 < z) (hb : Continuous b) (h0 : b 0 = 0) {s : ℝ≥0} (hs : s < 1) :
    stopTime z b ≤ s ↔ ∃ u ≤ s, z ≤ |b u| := by
  constructor
  · intro h
    refine ⟨stopTime z b, h, ?_⟩
    by_cases h1 : ∃ u ≤ 1, z ≤ |b u|
    · exact (abs_stopValue_eq hz hb h0 h1).ge
    · push Not at h1
      rw [stopTime_eq_one h1] at h
      exact absurd h (not_le.2 hs)
  · rintro ⟨u, hu, h1⟩
    exact (stopTime_le_of_le_abs hz hb h0 (hu.trans hs.le) h1).trans hu

 
def reached (z : ℝ) (s : ℝ≥0) : Set (Iic s → ℝ) :=
  {f | ∀ n : ℕ, ∃ k : ℕ, z - 1 / (n + 1) < |f (TopologicalSpace.denseSeq (Iic s) k)|}

theorem measurableSet_reached (z : ℝ) (s : ℝ≥0) : MeasurableSet (reached z s) := by
  have h : reached z s = ⋂ n : ℕ, ⋃ k : ℕ,
      {f : Iic s → ℝ | z - 1 / (n + 1) < |f (TopologicalSpace.denseSeq (Iic s) k)|} := by
    ext f
    simp only [reached, mem_ofPred_eq, mem_iInter, mem_iUnion]
  rw [h]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k =>
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply _))

theorem mem_reached_iff (hb : Continuous b) {s : ℝ≥0} :
    (fun u : Iic s => b u) ∈ reached z s ↔ ∃ u ≤ s, z ≤ |b u| := by
  constructor
  · intro h
    obtain ⟨u, hu, hmax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := s)).exists_isMaxOn
      ⟨0, le_rfl, zero_le⟩ hb.abs.continuousOn
    refine ⟨u, hu.2, le_of_forall_pos_lt_add fun ε hε => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨k, hk⟩ := h n
    have h1 := hmax ⟨zero_le, (TopologicalSpace.denseSeq (Iic s) k).2⟩
    simp only [mem_ofPred_eq] at h1
    linarith
  · rintro ⟨u, hu, h⟩ n
    have h1 : IsOpen {v : Iic s | z - 1 / ((n : ℝ) + 1) < |b v|} :=
      isOpen_lt continuous_const (hb.abs.comp continuous_subtypeVal)
    have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq (Iic s)).exists_mem_open h1
      ⟨⟨u, hu⟩, by simp only [mem_ofPred_eq]; linarith⟩
    exact ⟨k, hk⟩

end Path



structure IsNormalizedBrownian {Ω : Type*} [MeasurableSpace Ω] (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    Prop where
  isPreBrownian : IsPreBrownianReal B P
  measurable : ∀ t, Measurable (B t)
  continuous : ∀ ω, Continuous fun t => B t ω
  zero : ∀ ω, B 0 ω = 0

section ExponentialMartingale

 
noncomputable def expMart (θ : ℝ) (t : ℝ≥0) (x : ℝ) : ℂ :=
  Complex.exp (((θ ^ 2 * t / 2 : ℝ) : ℂ) + ((θ * x : ℝ) : ℂ) * Complex.I)

theorem norm_expMart (θ : ℝ) (t : ℝ≥0) (x : ℝ) : ‖expMart θ t x‖ = Real.exp (θ ^ 2 * t / 2) := by
  rw [expMart, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem continuous_expMart (θ : ℝ) : Continuous fun p : ℝ≥0 × ℝ => expMart θ p.1 p.2 := by
  unfold expMart
  fun_prop

theorem measurable_expMart_apply (θ : ℝ) (t : ℝ≥0) : Measurable (expMart θ t) :=
  ((continuous_expMart θ).comp (Continuous.prodMk_right t)).measurable

theorem tendsto_expMart (θ : ℝ) {ι : Type*} {l : Filter ι} {t : ι → ℝ≥0} {x : ι → ℝ} {t₀ : ℝ≥0}
    {x₀ : ℝ} (ht : Tendsto t l (𝓝 t₀)) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun i => expMart θ (t i) (x i)) l (𝓝 (expMart θ t₀ x₀)) := by
  have h := ((continuous_expMart θ).tendsto (t₀, x₀)).comp (ht.prodMk_nhds hx)
  exact h

theorem expMart_add (θ : ℝ) {s t : ℝ≥0} (hst : s ≤ t) (x y : ℝ) :
    expMart θ t y = expMart θ s x * expMart θ (t - s) (y - x) := by
  rw [expMart, expMart, expMart, ← Complex.exp_add, NNReal.coe_sub hst]
  congr 1
  push_cast
  ring

theorem integral_expMart_gaussianReal (θ : ℝ) (t : ℝ≥0) :
    ∫ x, expMart θ t x ∂(gaussianReal 0 t) = 1 := by
  have h1 := charFun_gaussianReal (μ := 0) (v := t) θ
  rw [charFun_apply_real] at h1
  have h2 (x : ℝ) : expMart θ t x =
      Complex.exp ((θ ^ 2 * t / 2 : ℝ) : ℂ) * Complex.exp (θ * x * Complex.I) := by
    rw [expMart, Complex.exp_add]
    push_cast
    rfl
  simp only [h2]
  rw [integral_const_mul, h1, ← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  push_cast
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

theorem IsNormalizedBrownian.isProbabilityMeasure (hB : IsNormalizedBrownian B P) :
    IsProbabilityMeasure P :=
  hB.isPreBrownian.isGaussianProcess.isProbabilityMeasure

theorem IsNormalizedBrownian.measurable_expMart (hB : IsNormalizedBrownian B P) (θ : ℝ) (t : ℝ≥0) :
    Measurable fun ω => expMart θ t (B t ω) :=
  (measurable_expMart_apply θ t).comp (hB.measurable t)

theorem IsNormalizedBrownian.integrable_expMart (hB : IsNormalizedBrownian B P) (θ : ℝ)
    (t : ℝ≥0) : Integrable (fun ω => expMart θ t (B t ω)) P := by
  have := hB.isProbabilityMeasure
  exact Integrable.of_bound (hB.measurable_expMart θ t).aestronglyMeasurable
    (Real.exp (θ ^ 2 * t / 2)) (ae_of_all _ fun ω => (norm_expMart θ t _).le)

theorem IsNormalizedBrownian.integral_expMart_increment (hB : IsNormalizedBrownian B P) (θ : ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) : ∫ ω, expMart θ (t - s) (B t ω - B s ω) ∂P = 1 := by
  have h3 := hB.isPreBrownian.hasLaw_sub t s
  have h4 : nnDist t.val s.val = t - s := by
    have h5 : (s : ℝ) ≤ t := by exact_mod_cast hst
    apply NNReal.eq
    rw [coe_nnDist, Real.dist_eq, NNReal.coe_sub hst]
    exact abs_of_nonneg (sub_nonneg.2 h5)
  rw [h4] at h3
  exact (h3.integral_comp (measurable_expMart_apply θ (t - s)).aestronglyMeasurable).trans
    (integral_expMart_gaussianReal θ (t - s))

 
theorem IsNormalizedBrownian.setIntegral_expMart (hB : IsNormalizedBrownian B P) (θ : ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) {S : Set (Iic s → ℝ)} (hS : MeasurableSet S) :
    ∫ ω in {ω | (fun u : Iic s => B u ω) ∈ S}, expMart θ t (B t ω) ∂P =
      ∫ ω in {ω | (fun u : Iic s => B u ω) ∈ S}, expMart θ s (B s ω) ∂P := by
  have := hB.isProbabilityMeasure
  have hpast : Measurable fun ω => fun u : Iic s => B u ω :=
    Measurable.of_eval fun u => hB.measurable u
  have hfut : Measurable fun ω => fun u : ℝ≥0 => B (s + u) ω - B s ω :=
    Measurable.of_eval fun u => (hB.measurable _).sub (hB.measurable _)
  have hA : MeasurableSet {ω | (fun u : Iic s => B u ω) ∈ S} := hpast hS
  have hind := (hB.isPreBrownian.indepFun_shift s).symm
  have hm₁ : Measurable (S.indicator fun f : Iic s → ℝ => expMart θ s (f ⟨s, mem_Iic.2 le_rfl⟩)) :=
    ((measurable_expMart_apply θ s).comp (measurable_pi_apply _)).indicator hS
  have hm₂ : Measurable fun f : ℝ≥0 → ℝ => expMart θ (t - s) (f (t - s)) :=
    (measurable_expMart_apply θ (t - s)).comp (measurable_pi_apply _)
  have h1 := (hind.comp hm₁ hm₂).integral_fun_mul_eq_mul_integral
    (hm₁.comp hpast).aestronglyMeasurable (hm₂.comp hfut).aestronglyMeasurable
  have h2 : ∫ ω, ((fun f : ℝ≥0 → ℝ => expMart θ (t - s) (f (t - s))) ∘
      fun ω => fun u : ℝ≥0 => B (s + u) ω - B s ω) ω ∂P = 1 := by
    rw [← hB.integral_expMart_increment θ hst]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    change expMart θ (t - s) (B (s + (t - s)) ω - B s ω) = _
    rw [add_tsub_cancel_of_le hst]
  rw [h2, mul_one] at h1
  rw [← integral_indicator hA, ← integral_indicator hA]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_)) (h1.trans
    (integral_congr_ae (ae_of_all _ fun ω => ?_)))
  · change _ = S.indicator _ (fun u : Iic s => B u ω) *
      expMart θ (t - s) (B (s + (t - s)) ω - B s ω)
    rw [add_tsub_cancel_of_le hst]
    by_cases hω : (fun u : Iic s => B u ω) ∈ S
    · rw [indicator_of_mem hω]
      refine (indicator_of_mem (s := {ω | (fun u : Iic s => B u ω) ∈ S}) hω _).trans ?_
      exact expMart_add θ hst _ _
    · rw [indicator_of_notMem hω, zero_mul]
      exact indicator_of_notMem (s := {ω | (fun u : Iic s => B u ω) ∈ S}) hω _
  · rfl

variable {z : ℝ}

theorem IsNormalizedBrownian.stopTime_le_iff_mem (hB : IsNormalizedBrownian B P) (hz : 0 < z)
    {s : ℝ≥0} (hs : s < 1) (ω : Ω) :
    stopTime z (fun t => B t ω) ≤ s ↔ (fun u : Iic s => B u ω) ∈ reached z s :=
  (stopTime_le_iff hz (hB.continuous ω) (hB.zero ω) hs).trans
    (mem_reached_iff (hB.continuous ω)).symm

theorem IsNormalizedBrownian.measurable_stopTime (hB : IsNormalizedBrownian B P) (hz : 0 < z) :
    Measurable fun ω => stopTime z fun t => B t ω := by
  refine measurable_of_Iic fun s => ?_
  by_cases hs : s < 1
  · have h1 : (fun ω => stopTime z fun t => B t ω) ⁻¹' Iic s =
        {ω | (fun u : Iic s => B u ω) ∈ reached z s} := by
      ext ω
      exact hB.stopTime_le_iff_mem hz hs ω
    rw [h1]
    exact (Measurable.of_eval fun u : Iic s => hB.measurable u) (measurableSet_reached z s)
  · have h1 : (fun ω => stopTime z fun t => B t ω) ⁻¹' Iic s = univ :=
      eq_univ_of_forall fun ω => (stopTime_le_one z _).trans (not_lt.1 hs)
    rw [h1]
    exact MeasurableSet.univ

theorem IsNormalizedBrownian.measurable_stopValue (hB : IsNormalizedBrownian B P) (hz : 0 < z) :
    Measurable fun ω => stopValue z fun t => B t ω :=
  (measurable_uncurry_of_continuous_of_measurable hB.continuous hB.measurable).comp
    ((hB.measurable_stopTime hz).prodMk measurable_id)

end ExponentialMartingale

end CovarianceLoss.GaussianInterval

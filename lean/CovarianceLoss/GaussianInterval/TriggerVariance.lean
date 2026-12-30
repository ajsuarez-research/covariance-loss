import CovarianceLoss.GaussianInterval.BaselineBootstrap
import CovarianceLoss.GaussianInterval.LocalExpansion
import CovarianceLoss.GaussianInterval.PastOccupation
import CovarianceLoss.GaussianInterval.TriggerCoverage
import CovarianceLoss.GaussianInterval.TriggerLoss










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath HarmonicRule
open scoped ENNReal NNReal Topology

universe u

section Sampling

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {f : E → ℝ}

theorem variance_empMean_samplePrefix (hf : Measurable f) (hf2 : MemLp f 2 P) (n : ℕ) :
    Var[fun ω => empMean f n (samplePrefix n ω); Measure.infinitePi fun _ : ℕ => P] =
      Var[f; P] / n := by
  rw [← variance_empMean hf2 n, ← map_samplePrefix P n,
    variance_map (measurable_empMean hf n).aemeasurable (measurable_samplePrefix n).aemeasurable]
  rfl

end Sampling

section Distribution

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Ω : ι → Type*}
  [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {X Y : ∀ i, Ω i → ℝ} {Ω' : Type*} {m' : MeasurableSpace Ω'} {ν : Measure Ω'}
  [IsProbabilityMeasure ν] {V : Ω' → ℝ}



theorem tendstoInDistribution_of_abs_sub_le (h : TendstoInDistribution X l V μ ν)
    (hY : ∀ i, AEMeasurable (Y i) (μ i)) {ε : ι → ℝ} (hε : Tendsto ε l (𝓝 0))
    (hXY : ∀ᶠ i in l, ∀ᵐ ω ∂(μ i), |Y i ω - X i ω| ≤ ε i) : TendstoInDistribution Y l V μ ν := by
  have hX := h.forall_aemeasurable
  refine ⟨hY, h.aemeasurable_limit, ?_⟩
  have h0 := h.tendsto
  rw [tendsto_iff_forall_lipschitz_integral_tendsto] at h0 ⊢
  rintro F ⟨M, hM⟩ ⟨L, hL⟩
  have h1 := h0 F ⟨M, hM⟩ ⟨L, hL⟩
  have hFb (x : ℝ) : ‖F x‖ ≤ ‖F 0‖ + M := by
    have h2 := hM x 0
    rw [dist_eq_norm] at h2
    linarith [norm_sub_norm_le (F x) (F 0)]
  have hFi {i : ι} {W : Ω i → ℝ} (hW : AEMeasurable W (μ i)) :
      Integrable (fun ω => F (W ω)) (μ i) :=
    Integrable.of_bound (hL.continuous.comp_aestronglyMeasurable hW.aestronglyMeasurable) _
      (ae_of_all _ fun ω => hFb _)
  have hmap {i : ι} {W : Ω i → ℝ} (hW : AEMeasurable W (μ i)) :
      ∫ x, F x ∂((μ i).map W) = ∫ ω, F (W ω) ∂(μ i) :=
    integral_map hW hL.continuous.aestronglyMeasurable
  have h3 : Tendsto (fun i => ∫ ω, F (Y i ω) ∂(μ i) - ∫ ω, F (X i ω) ∂(μ i)) l (𝓝 0) := by
    have h4 : Tendsto (fun i => (L : ℝ) * ε i) l (𝓝 0) := by simpa using hε.const_mul (L : ℝ)
    refine squeeze_zero_norm' ?_ h4
    filter_upwards [hXY] with i hi
    rw [← integral_sub (hFi (hY i)) (hFi (hX i))]
    refine (norm_integral_le_of_norm_le_const (C := (L : ℝ) * ε i) ?_).trans ?_
    · filter_upwards [hi] with ω hω
      have h5 := hL.dist_le_mul (Y i ω) (X i ω)
      rw [dist_eq_norm, Real.dist_eq] at h5
      exact h5.trans (mul_le_mul_of_nonneg_left hω L.coe_nonneg)
    · rw [probReal_univ, mul_one]
  have h6 := h3.add h1
  rw [zero_add] at h6
  refine h6.congr fun i => ?_
  change ∫ ω, F (Y i ω) ∂(μ i) - ∫ ω, F (X i ω) ∂(μ i) + ∫ x, F x ∂((μ i).map (X i)) =
    ∫ x, F x ∂((μ i).map (Y i))
  rw [hmap (hX i), hmap (hY i), sub_add_cancel]

end Distribution

section Waiting

variable {E : Type u} {A : Set E} [DecidablePred (· ∈ A)] {k n : ℕ} {x : Fin n → E} {p : ℕ → E}

 
theorem liveLength_of_waitingTime_le (hx : hitCount A x + 1 = k) (hp : ∃ i, p i ∈ A) {K : ℕ}
    (hK : waitingTime A p ≤ K) :
    liveLength A k (n + K) (joinedHistory x K p) = n + waitingTime A p := by
  induction K, hK using Nat.le_induction with
  | base =>
    have h1 : joinedHistory x (sInf {i | p i ∈ A}) p ∉ stoppedBy (visited A k) (n + _) :=
      notMem_stoppedBy_visited.2 (hitCount_lt_of_lt_waitingTime hx (Nat.lt_succ_self _))
    exact stopAt_joinedHistory_succ_of_notMem (Ψ := fun m _ => m) h1
  | succ K hK ih =>
    rw [← ih]
    refine stopAt_joinedHistory_succ_of_mem (Ψ := fun m _ => m) ?_
    rw [stoppedBy_visited]
    exact le_hitCount_of_waitingTime_le hx hp hK

 
theorem terminalClock_eq {a : ℝ} (ha : 0 < a) (hx : hitCount A x + 1 = k) (hp : ∃ i, p i ∈ A) :
    terminalClock A k a x p = (a + n) / (a + (n + waitingTime A p : ℕ)) := by
  refine tendsto_nhds_unique (tendsto_clockRatio (A := A) (k := k) (x := x) ha p) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (waitingTime A p)] with K hK
  rw [clockRatio, liveLength_of_waitingTime_le hx hp hK]

omit [DecidablePred (· ∈ A)] in
theorem measurable_waitingTime [MeasurableSpace E] (hA : MeasurableSet A) :
    Measurable (waitingTime A : (ℕ → E) → ℕ) := by
  have h (i : ℕ) : MeasurableSet {p : ℕ → E | p i ∈ A} := measurable_pi_apply i hA
  refine Measurable.add_const (measurable_of_Ioi fun j => ?_) 1
  have h1 : (fun p : ℕ → E => sInf {i | p i ∈ A}) ⁻¹' Ioi j =
      (⋃ i, {p | p i ∈ A}) ∩ ⋂ i ∈ Finset.range (j + 1), {p : ℕ → E | p i ∈ A}ᶜ := by
    ext p
    simp only [mem_preimage, mem_Ioi, mem_inter_iff, mem_iUnion, mem_ofPred_eq, mem_iInter,
      Finset.mem_range, mem_compl_iff]
    constructor
    · intro hj
      refine ⟨?_, fun i hi hp => ?_⟩
      · by_contra hne
        push Not at hne
        have h2 : {i | p i ∈ A} = ∅ := eq_empty_of_forall_notMem hne
        rw [h2, Nat.sInf_empty] at hj
        exact absurd hj (Nat.not_lt_zero _)
      · have h3 : sInf {i | p i ∈ A} ≤ i := Nat.sInf_le hp
        omega
    · rintro ⟨hne, hall⟩
      have h4 : p (sInf {i | p i ∈ A}) ∈ A := Nat.sInf_mem (s := {i | p i ∈ A}) hne
      by_contra hle
      exact hall _ (by omega) h4
  rw [h1]
  exact (MeasurableSet.iUnion h).inter (Finset.measurableSet_biInter _ fun i _ => (h i).compl)

end Waiting

namespace HarmonicRule

section Identity

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ} {f : E → ℝ}
  {B : ℝ} (R : HarmonicRule E a) (ha : 0 < a) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)

include ha hf hB



theorem mul_variance_terminalLaw (n : ℕ) (x : Fin n → E) :
    n * Var[id; R.terminalLaw f n x] =
      n / (a + n + 1) * Var[f; R.opinion n x] - R.futureLoss f n x := by
  rw [← (R.terminalBounds ha hf hB n x).variance_identity, variance_eq_integral aemeasurable_id]
  simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), integral_const_mul, id]

theorem tendsto_mul_variance_terminalLaw {l : Filter (Σ n, Fin n → E)}
    (hN : Tendsto (fun p : Σ n, Fin n → E => p.1) l atTop) {v L : ℝ}
    (hV : Tendsto (fun p : Σ n, Fin n → E => Var[f; R.opinion p.1 p.2]) l (𝓝 v))
    (hL : Tendsto (fun p : Σ n, Fin n → E => R.futureLoss f p.1 p.2) l (𝓝 L)) :
    Tendsto (fun p : Σ n, Fin n → E => p.1 * Var[id; R.terminalLaw f p.1 p.2]) l
      (𝓝 (v - L)) := by
  have h := (((tendsto_nat_div_add ha).comp hN).mul hV).sub hL
  rw [one_mul] at h
  exact h.congr fun p => (R.mul_variance_terminalLaw ha hf hB p.1 p.2).symm

end Identity

section Sampling

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] {a : ℝ} {f : E → ℝ}
  {B : ℝ} (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a) {P : Measure E}
  [IsProbabilityMeasure P] {A : Set E} [DecidablePred (· ∈ A)] (hA : MeasurableSet A) {k : ℕ}
  (hk : 0 < k) (hPA : P A = 0) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)

include hk hPA hf hB

 
theorem ae_integral_opinion_triggerRule :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ n : ℕ,
      ∫ y, f y ∂((triggerRule Q₀ ha hA k).opinion n (samplePrefix n ω)) =
        a / (a + n) * ∫ y, f y ∂Q₀ + n / (a + n) * empMean f n (samplePrefix n ω) := by
  filter_upwards [ae_hitCount_samplePrefix (P := P) hPA] with ω hω n
  rw [triggerRule_opinion_of_lt Q₀ ha hA ((hω n).trans_lt hk),
    integral_polyaRule_opinion Q₀ ha hf.stronglyMeasurable (integrable_of_abs_le hf hB) n,
    smul_eq_mul, smul_eq_mul, empMean]
  congr 1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have h1 : a + n ≠ 0 := by positivity
    field_simp

 
theorem variance_opinion_triggerRule (n : ℕ) :
    Var[fun ω => ∫ y, f y ∂((triggerRule Q₀ ha hA k).opinion n (samplePrefix n ω));
      Measure.infinitePi fun _ : ℕ => P] = (n / (a + n)) ^ 2 * (Var[f; P] / n) := by
  have h1 : (fun ω : ℕ → E =>
      ∫ y, f y ∂((triggerRule Q₀ ha hA k).opinion n (samplePrefix n ω))) =ᵐ[
        Measure.infinitePi fun _ : ℕ => P] fun ω => a / (a + n) * ∫ y, f y ∂Q₀ +
          n / (a + n) * empMean f n (samplePrefix n ω) := by
    filter_upwards [ae_integral_opinion_triggerRule Q₀ ha hA hk hPA hf hB] with ω hω
    exact hω n
  have h2 : Measurable fun ω : ℕ → E => (n : ℝ) / (a + n) * empMean f n (samplePrefix n ω) :=
    ((measurable_empMean hf n).comp (measurable_samplePrefix n)).const_mul _
  rw [variance_congr h1, variance_const_add h2.aestronglyMeasurable, variance_const_mul,
    variance_empMean_samplePrefix hf (memLp_two_of_abs_le hf hB)]



theorem tendsto_mul_variance_opinion_triggerRule :
    Tendsto (fun n : ℕ => n *
      Var[fun ω => ∫ y, f y ∂((triggerRule Q₀ ha hA k).opinion n (samplePrefix n ω));
        Measure.infinitePi fun _ : ℕ => P]) atTop (𝓝 Var[f; P]) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) / (a + n)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun n : ℕ => 1 - a / (a + n)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_add_nat (a := a) a)
    rw [sub_zero] at h2
    refine h2.congr fun n => ?_
    have h3 : a + n ≠ 0 := by positivity
    field_simp
    ring
  have h4 := (h1.pow 2).mul_const Var[f; P]
  rw [one_pow, one_mul] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [variance_opinion_triggerRule Q₀ ha hA hk hPA hf hB n]
  field_simp

 
theorem tendstoInDistribution_opinion_triggerRule {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ν : Measure Ω} [IsProbabilityMeasure ν] {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 Var[f; P].toNNReal) ν) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) =>
      √n * (∫ y, f y ∂((triggerRule Q₀ ha hA k).opinion n (samplePrefix n ω)) - ∫ y, f y ∂P))
      atTop Z (fun _ => Measure.infinitePi fun _ : ℕ => P) ν := by
  have h1 := tendstoInDistribution_empMean hf (memLp_two_of_abs_le (q := P) hf hB) hZ
  have hm (n : ℕ) : Measurable fun ω : ℕ → E =>
      √n * (∫ y, f y ∂((triggerRule Q₀ ha hA k).opinion n (samplePrefix n ω)) - ∫ y, f y ∂P) :=
    ((((triggerRule Q₀ ha hA k).measurable_predictiveMean hf n).comp
      (measurable_samplePrefix n)).sub_const _).const_mul _
  have hm' (n : ℕ) : Measurable fun ω : ℕ → E =>
      √n * (empMean f n (samplePrefix n ω) - ∫ y, f y ∂P) :=
    (((measurable_empMean hf n).comp (measurable_samplePrefix n)).sub_const _).const_mul _
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ Z h1 ?_ fun n => (hm n).aemeasurable
  refine tendstoInMeasure_of_tendsto_ae
    (fun n => ((hm n).sub (hm' n)).aestronglyMeasurable) ?_
  filter_upwards [ae_tendsto_displacement_triggerRule Q₀ ha hA hk hPA hf hB] with ω hω
  refine hω.congr fun n => ?_
  simp only [Pi.sub_apply]
  ring




theorem ae_tendsto_mul_variance_terminalLaw_triggerRule [Nonempty E] (hη : 0 < a * Q₀.real A) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n : ℕ =>
      n * Var[id; (triggerRule Q₀ ha hA k).terminalLaw f n (samplePrefix n ω)]) atTop
      (𝓝 (k / (k + a * Q₀.real A) * Var[f; P])) := by
  filter_upwards [ae_tendsto_futureLoss_triggerRule Q₀ ha hA hk hPA hf hB hη,
    ae_tendsto_variance_triggerRule Q₀ ha hA hk hPA hf hB] with ω hL hV
  have h1 := tendsto_mul_variance_terminalLaw (triggerRule Q₀ ha hA k) ha hf hB
    (l := atTop.map fun n => (⟨n, samplePrefix n ω⟩ : Σ n, Fin n → E))
    (tendsto_map'_iff.2 tendsto_id) (tendsto_map'_iff.2 hV) (tendsto_map'_iff.2 hL)
  have h2 : Var[f; P] - a * Q₀.real A / (k + a * Q₀.real A) * Var[f; P] =
      k / (k + a * Q₀.real A) * Var[f; P] := by
    have h3 : (k : ℝ) + a * Q₀.real A ≠ 0 := by positivity
    field_simp
    ring
  rw [h2] at h1
  exact tendsto_map'_iff.1 h1

end Sampling

section Clock

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a) {A : Set E} [DecidablePred (· ∈ A)]
  (hA : MeasurableSet A) {k i : ℕ} {l : Filter (Σ n, Fin n → E)}
  (hη : 0 < a * Q₀.real A) (hN : Tendsto (fun p : Σ n, Fin n → E => p.1) l atTop)
  (hi : ∀ᶠ p : Σ n, Fin n → E in l, hitCount A p.2 = i)

include hη hN hi



theorem tendsto_integral_terminalClock (hik : i < k) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Tendsto (fun p : Σ n, Fin n → E => ∫ ω, ψ (terminalClock A k a p.2 ω)
      ∂(continuation ((triggerRule Q₀ ha hA k).future p.1) p.2)) l
      (𝓝 (∫ u, ψ u ∂(betaMeasure (a * Q₀.real A + i) (k - i)))) := by
  have h := tendsto_integral_clock_sin Q₀ ha hA (f := fun _ => 0) (B := 0) (v := 0)
    measurable_const (fun _ => by rw [abs_zero]) hη hN hik hi
    (tendsto_const_nhds.congr fun p => (variance_zero _).symm) 0 (Real.pi / 2) hψ
  simpa only [zero_mul, zero_add, Real.sin_pi_div_two, mul_one, NNReal.coe_zero, mul_zero,
    neg_zero, Real.exp_zero] using h

 
theorem tendstoInDistribution_terminalClock [l.IsCountablyGenerated] (hik : i < k) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ν : Measure Ω} [IsProbabilityMeasure ν] {V : Ω → ℝ}
    (hV : HasLaw V (betaMeasure (k - i) (a * Q₀.real A + i)) ν) :
    TendstoInDistribution (fun (p : Σ n, Fin n → E) (ω : ℕ → E) => 1 - terminalClock A k a p.2 ω) l
      V (fun p => continuation ((triggerRule Q₀ ha hA k).future p.1) p.2) ν := by
  have hm (p : Σ n, Fin n → E) : Measurable fun ω : ℕ → E => 1 - terminalClock A k a p.2 ω :=
    (measurable_terminalClock hA ha p.2).const_sub 1
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ (fun p => (hm p).aemeasurable)
    hV.aemeasurable]
  intro ψ
  have h1 := tendsto_integral_terminalClock Q₀ ha hA hη hN hi hik
    (ψ := fun u => ψ (1 - u)) (by fun_prop)
  have h2 : ∫ u, ψ (1 - u) ∂(betaMeasure (a * Q₀.real A + i) (k - i)) = ∫ ω, ψ (V ω) ∂ν := by
    have h3 : ∫ u, ψ (1 - u) ∂(betaMeasure (a * Q₀.real A + i) (k - i)) =
        ∫ v, ψ v ∂((betaMeasure (a * Q₀.real A + i) (k - i)).map fun u => 1 - u) :=
      (integral_map (by fun_prop) ψ.continuous.aestronglyMeasurable).symm
    rw [h3, map_one_sub_betaMeasure, ← hV.map_eq,
      integral_map hV.aemeasurable ψ.continuous.aestronglyMeasurable]
  rw [h2] at h1
  exact h1



theorem tendstoInDistribution_visit [l.IsCountablyGenerated] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ν : Measure Ω} [IsProbabilityMeasure ν] {V : Ω → ℝ}
    (hV : HasLaw V (betaMeasure 1 (a * Q₀.real A + i)) ν) :
    TendstoInDistribution (fun (p : Σ n, Fin n → E) (ω : ℕ → E) =>
        1 - (p.1 : ℝ) / (p.1 + waitingTime A ω : ℕ)) l V
      (fun p => continuation ((triggerRule Q₀ ha hA (i + 1)).future p.1) p.2) ν := by
  have h0 : HasLaw V (betaMeasure ((i + 1 : ℕ) - i) (a * Q₀.real A + i)) ν := by
    rwa [Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
  have h1 := tendstoInDistribution_terminalClock Q₀ ha hA hη hN hi (Nat.lt_succ_self i) h0
  refine tendstoInDistribution_of_abs_sub_le h1 (fun p => ?_)
    ((tendsto_const_div_add_nat (a := a) a).comp hN) ?_
  · have h2 : Measurable fun ω : ℕ → E => ((p.1 + waitingTime A ω : ℕ) : ℝ) :=
      measurable_from_nat.comp ((measurable_waitingTime hA).const_add _)
    exact ((h2.const_div _).const_sub 1).aemeasurable
  · filter_upwards [hi] with p hp
    have h3 : 0 < a * Q₀.real A + hitCount A p.2 := by positivity
    filter_upwards [ae_exists_visit Q₀ ha hA (k := i + 1) (by omega) h3] with ω hω
    rw [terminalClock_eq ha (by omega) hω]
    have hw : (1 : ℝ) ≤ waitingTime A ω := by exact_mod_cast Nat.succ_pos _
    have hn : (0 : ℝ) ≤ p.1 := Nat.cast_nonneg _
    have h4 : 0 < (p.1 : ℝ) + waitingTime A ω := by linarith
    have h5 : 0 < a + ((p.1 : ℝ) + waitingTime A ω) := by linarith
    have h6 : 1 - (p.1 : ℝ) / (p.1 + waitingTime A ω : ℕ) -
        (1 - (a + p.1) / (a + (p.1 + waitingTime A ω : ℕ))) =
        a * waitingTime A ω / ((p.1 + waitingTime A ω) * (a + (p.1 + waitingTime A ω))) := by
      push_cast
      field_simp
      ring
    simp only [Function.comp_apply]
    rw [h6, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by linarith)]
    have h7 : (waitingTime A ω : ℝ) * (a + p.1) ≤
        (p.1 + waitingTime A ω) * (a + (p.1 + waitingTime A ω)) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) h4.le
    calc a * waitingTime A ω * (a + p.1) = a * (waitingTime A ω * (a + p.1)) := by ring
      _ ≤ a * ((p.1 + waitingTime A ω) * (a + (p.1 + waitingTime A ω))) :=
        mul_le_mul_of_nonneg_left h7 ha.le

 
theorem tendsto_integral_visit_weight :
    Tendsto (fun p : Σ n, Fin n → E => ∫ ω, (p.1 : ℝ) / (a + (p.1 + waitingTime A ω : ℕ) + 1)
      ∂(continuation ((triggerRule Q₀ ha hA (i + 1)).future p.1) p.2)) l
      (𝓝 ((a * Q₀.real A + i) / (a * Q₀.real A + i + 1))) := by
  have hη0 : 0 < a * Q₀.real A + i := by positivity
  have h1 := tendsto_integral_terminalClock Q₀ ha hA hη hN hi (Nat.lt_succ_self i) continuous_id
  have h2 : ∫ u, id u ∂(betaMeasure (a * Q₀.real A + i) ((i + 1 : ℕ) - i)) =
      (a * Q₀.real A + i) / (a * Q₀.real A + i + 1) := by
    have h3 := integral_pow_betaMeasure hη0 one_pos 1
    simp only [pow_one, ascPochhammer_one, Polynomial.eval_X] at h3
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
    exact h3
  rw [h2] at h1
  have h4 : Tendsto (fun p : Σ n, Fin n → E =>
      ∫ ω, (p.1 : ℝ) / (a + (p.1 + waitingTime A ω : ℕ) + 1)
        ∂(continuation ((triggerRule Q₀ ha hA (i + 1)).future p.1) p.2) -
      ∫ ω, id (terminalClock A (i + 1) a p.2 ω)
        ∂(continuation ((triggerRule Q₀ ha hA (i + 1)).future p.1) p.2)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_div_add_nat (a := a) (a + 1)).comp hN)
    filter_upwards [hi] with p hp
    have hx : hitCount A p.2 < i + 1 := by omega
    have hm : Measurable fun ω : ℕ → E =>
        (p.1 : ℝ) / (a + (p.1 + waitingTime A ω : ℕ) + 1) := by
      have h2 : Measurable fun ω : ℕ → E => ((p.1 + waitingTime A ω : ℕ) : ℝ) :=
        measurable_from_nat.comp ((measurable_waitingTime hA).const_add _)
      exact ((h2.const_add a).add_const 1).const_div _
    have hi1 : Integrable (fun ω : ℕ → E => (p.1 : ℝ) / (a + (p.1 + waitingTime A ω : ℕ) + 1))
        (continuation ((triggerRule Q₀ ha hA (i + 1)).future p.1) p.2) := by
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
      push_cast
      have hw : (0 : ℝ) ≤ waitingTime A ω := Nat.cast_nonneg _
      linarith
    have hi2 : Integrable (fun ω : ℕ → E => id (terminalClock A (i + 1) a p.2 ω))
        (continuation ((triggerRule Q₀ ha hA (i + 1)).future p.1) p.2) := by
      refine Integrable.of_bound
        (measurable_terminalClock hA ha p.2).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
      have h5 := terminalClock_mem ha hx ω
      rw [id, Real.norm_of_nonneg h5.1]
      exact h5.2
    rw [← integral_sub hi1 hi2]
    refine (norm_integral_le_of_norm_le_const (C := (a + 1) / (a + p.1)) ?_).trans ?_
    · filter_upwards [ae_exists_visit Q₀ ha hA hx (by positivity)] with ω hω
      rw [id, terminalClock_eq ha (by omega) hω]
      have hw : (1 : ℝ) ≤ waitingTime A ω := by exact_mod_cast Nat.succ_pos _
      have hn : (0 : ℝ) ≤ p.1 := Nat.cast_nonneg _
      have h5 : 0 < a + ((p.1 : ℝ) + waitingTime A ω) := by linarith
      push_cast
      have h6 : (p.1 : ℝ) / (a + (p.1 + waitingTime A ω) + 1) -
          (a + p.1) / (a + (p.1 + waitingTime A ω)) =
          -((a + p.1 / (a + (p.1 + waitingTime A ω) + 1)) / (a + (p.1 + waitingTime A ω))) := by
        field_simp
        ring
      have h7 : (p.1 : ℝ) / (a + (p.1 + waitingTime A ω) + 1) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      rw [h6, norm_neg, Real.norm_of_nonneg (by positivity)]
      exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
    · rw [probReal_univ, mul_one]
      exact le_rfl
  simpa using h4.add h1





theorem tendsto_futureLoss_of_visit {f : E → ℝ} {B : ℝ} (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    {v : ℝ} (hv : Tendsto (fun p : Σ n, Fin n → E =>
      Var[f; (triggerRule Q₀ ha hA (i + 1)).opinion p.1 p.2]) l (𝓝 v)) :
    Tendsto (fun p : Σ n, Fin n → E => (triggerRule Q₀ ha hA (i + 1)).futureLoss f p.1 p.2) l
      (𝓝 ((a * Q₀.real A + i) / (a * Q₀.real A + i + 1) * v)) := by
  have h1 := (tendsto_integral_visit_weight Q₀ ha hA hη hN hi).mul_const v
  have h2 : Tendsto (fun p : Σ n, Fin n → E =>
      |Var[f; (triggerRule Q₀ ha hA (i + 1)).opinion p.1 p.2] - v| + 5 * B ^ 2 / √(a + p.1)) l
      (𝓝 0) := by
    have h3 : Tendsto (fun p : Σ n, Fin n → E => √(a + (p.1 : ℝ))) l atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _
        (tendsto_natCast_atTop_atTop.comp hN))
    have h4 : Tendsto (fun p : Σ n, Fin n → E =>
        |Var[f; (triggerRule Q₀ ha hA (i + 1)).opinion p.1 p.2] - v|) l (𝓝 0) := by
      have h5 := (hv.sub_const v).abs
      rwa [sub_self, abs_zero] at h5
    simpa using h4.add (h3.const_div_atTop (5 * B ^ 2))
  have h6 : Tendsto (fun p : Σ n, Fin n → E =>
      (triggerRule Q₀ ha hA (i + 1)).futureLoss f p.1 p.2 -
        (∫ ω, (p.1 : ℝ) / (a + (p.1 + waitingTime A ω : ℕ) + 1)
          ∂(continuation ((triggerRule Q₀ ha hA (i + 1)).future p.1) p.2)) * v) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [hi] with p hp
    have hx : hitCount A p.2 + 1 = i + 1 := by omega
    have hη1 : 0 < a * Q₀.real A + hitCount A p.2 := by positivity
    set μ := continuation ((triggerRule Q₀ ha hA (i + 1)).future p.1) p.2 with hμ
    set W : (ℕ → E) → ℝ := fun ω => (p.1 : ℝ) / (a + (p.1 + waitingTime A ω : ℕ) + 1) with hW
    set T : (ℕ → E) → ℝ := fun ω => Var[f; (triggerRule Q₀ ha hA (i + 1)).opinion
      (p.1 + waitingTime A ω) (joinedHistory p.2 (waitingTime A ω) ω)] with hT
    have hWm : Measurable W := by
      have h2 : Measurable fun ω : ℕ → E => ((p.1 + waitingTime A ω : ℕ) : ℝ) :=
        measurable_from_nat.comp ((measurable_waitingTime hA).const_add _)
      exact ((h2.const_add a).add_const 1).const_div _
    have hW1 (ω : ℕ → E) : W ω ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [hW, div_le_one (by positivity)]
      push_cast
      have hw : (0 : ℝ) ≤ waitingTime A ω := Nat.cast_nonneg _
      linarith
    have hWn (ω : ℕ → E) : ‖W ω‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (hW1 ω).1]
      exact (hW1 ω).2
    have hTi : Integrable T μ := by
      refine (integral_abs_variance_visit_sub_le Q₀ ha hA hx hη1 hf hB 0).1.congr
        (ae_of_all _ fun ω => ?_)
      simp only [sub_zero]
      exact abs_of_nonneg (variance_nonneg _ _)
    have hD := integral_abs_variance_visit_sub_le Q₀ ha hA hx hη1 hf hB v
    have hWT : Integrable (fun ω => W ω * T ω) μ :=
      hTi.bdd_mul hWm.aestronglyMeasurable (ae_of_all _ hWn)
    have hWi : Integrable W μ := Integrable.of_bound hWm.aestronglyMeasurable 1 (ae_of_all _ hWn)
    have h7 : (triggerRule Q₀ ha hA (i + 1)).futureLoss f p.1 p.2 = ∫ ω, W ω * T ω ∂μ := by
      rw [futureLoss_triggerRule Q₀ ha hA hx hη1 hf hB, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [hW, hT]
      ring
    rw [h7, ← integral_mul_const, ← integral_sub hWT (hWi.mul_const v)]
    refine (norm_integral_le_integral_norm _).trans (le_trans ?_ hD.2)
    refine integral_mono_of_nonneg (ae_of_all _ fun ω => norm_nonneg _) hD.1
      (ae_of_all _ fun ω => ?_)
    simp only
    rw [← mul_sub, norm_mul, Real.norm_eq_abs (T ω - v)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hWn ω)
  simpa using h6.add h1

end Clock

end HarmonicRule

end CovarianceLoss.GaussianInterval

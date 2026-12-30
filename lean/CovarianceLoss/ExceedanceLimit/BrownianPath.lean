import CovarianceLoss.GaussianInterval.TriggerVector
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
















namespace CovarianceLoss.ExceedanceLimit

open MeasureTheory ProbabilityTheory Filter CovarianceLoss.HilbertCoupling
open scoped Topology ENNReal NNReal RealInnerProductSpace

 
theorem lintegral_measure_section {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {ρ : Measure X} [SFinite ρ] {μ : Measure Ω} [SFinite μ] {A : Set (X × Ω)}
    (hA : MeasurableSet A) :
    ∫⁻ ω, ρ {x | (x, ω) ∈ A} ∂μ = ∫⁻ x, μ {ω | (x, ω) ∈ A} ∂ρ := by
  have h1 := Measure.prod_apply_symm (μ := ρ) (ν := μ) hA
  rw [Measure.prod_apply hA] at h1
  exact h1.symm




structure IsBrownianPath {Ω' H : Type*} [MeasurableSpace Ω'] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] (ν : Measure Ω') (S : H →L[ℝ] H)
    (B : ℝ≥0 → Ω' → H) : Prop where
  measurable : Measurable (Function.uncurry B)
  zero : ∀ᵐ ω ∂ν, B 0 ω = 0
  indep : HasIndepIncrements B ν
  increment : ∀ s t : ℝ≥0, s ≤ t → ∀ u, ν.map (fun ω => ⟪u, B t ω - B s ω⟫) =
    gaussianReal 0 (((t : ℝ) - s) * ⟪S u, u⟫).toNNReal

namespace IsBrownianPath

variable {Ω' H : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] {S : H →L[ℝ] H} {B : ℝ≥0 → Ω' → H}
  (hB : IsBrownianPath ν S B)

include hB

omit [IsProbabilityMeasure ν] [CompleteSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem measurable_eval (t : ℝ≥0) : Measurable (B t) :=
  hB.measurable.comp (measurable_const.prodMk measurable_id)

omit [IsProbabilityMeasure ν] [CompleteSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem map_inner_eval (t : ℝ≥0) (u : H) :
    ν.map (fun ω => ⟪u, B t ω⟫) = gaussianReal 0 ((t : ℝ) * ⟪S u, u⟫).toNNReal := by
  have h1 := hB.increment 0 t (zero_le) u
  rw [NNReal.coe_zero, sub_zero] at h1
  rw [← h1]
  refine Measure.map_congr ?_
  filter_upwards [hB.zero] with ω hω
  rw [hω, sub_zero]

 
theorem map_increment {s t : ℝ≥0} (h : s ≤ t) :
    ν.map (fun ω => B t ω - B s ω) = ν.map fun ω => √((t : ℝ) - s) • B 1 ω := by
  have hδ : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.2 (by exact_mod_cast h)
  have hm1 : Measurable fun ω => B t ω - B s ω := (hB.measurable_eval t).sub (hB.measurable_eval s)
  have hm2 : Measurable fun ω => √((t : ℝ) - s) • B 1 ω := (hB.measurable_eval 1).const_smul _
  have h1 : (ν.map fun ω => B t ω - B s ω).toProbabilityMeasure =
      (ν.map fun ω => √((t : ℝ) - s) • B 1 ω).toProbabilityMeasure := by
    refine eq_of_inner_laws fun u => ProbabilityMeasure.toMeasure_injective ?_
    have hu : Measurable fun x : H => ⟪u, x⟫ := by fun_prop
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure, Measure.map_map hu hm1,
      Measure.map_map hu hm2]
    have h2 : (fun x : H => ⟪u, x⟫) ∘ (fun ω => √((t : ℝ) - s) • B 1 ω) =
        (fun r : ℝ => √((t : ℝ) - s) * r) ∘ fun ω => ⟪u, B 1 ω⟫ := by
      funext ω
      exact real_inner_smul_right _ _ _
    have h3 := Measure.map_map (μ := ν) (g := fun r : ℝ => √((t : ℝ) - s) * r)
      (f := fun ω => ⟪u, B 1 ω⟫) (by fun_prop) (hu.comp (hB.measurable_eval 1))
    rw [h2, ← h3, hB.map_inner_eval 1 u, gaussianReal_map_const_mul]
    refine (hB.increment s t h u).trans ?_
    congr 1
    · rw [mul_zero]
    · refine NNReal.eq ?_
      rw [NNReal.coe_one, one_mul, NNReal.coe_mul, Real.toNNReal_mul hδ, NNReal.coe_mul,
        Real.coe_toNNReal _ hδ]
      congr 1
      exact (Real.sq_sqrt hδ).symm
  exact congrArg (fun q : ProbabilityMeasure H => (q : Measure H)) h1

theorem map_eval (t : ℝ≥0) : ν.map (B t) = ν.map fun ω => √(t : ℝ) • B 1 ω := by
  have h1 := hB.map_increment (zero_le (a := t))
  rw [NNReal.coe_zero, sub_zero] at h1
  rw [← h1]
  refine Measure.map_congr ?_
  filter_upwards [hB.zero] with ω hω
  rw [hω, sub_zero]

section Seminorm

variable {p : Seminorm ℝ H} (hp : Continuous p)

include hp

 
theorem measure_seminorm_rel {x : ℝ} (hx : 0 < x) {r : ℝ → ℝ → Prop}
    (hr : MeasurableSet {q : ℝ × ℝ | r q.1 q.2})
    (hr' : ∀ y, 0 ≤ y → (r x (√x * y) ↔ r x (y ^ 2))) :
    ν {ω | r x (p (B x.toNNReal ω))} = ν {ω | r x (p (B 1 ω) ^ 2)} := by
  have hA : MeasurableSet {z : H | r x (p z)} :=
    hr.preimage (measurable_const.prodMk hp.measurable)
  have hm : Measurable fun ω => √(x.toNNReal : ℝ) • B 1 ω := (hB.measurable_eval 1).const_smul _
  have h1 := congrArg (fun m : Measure H => m {z | r x (p z)}) (hB.map_eval x.toNNReal)
  rw [Measure.map_apply (hB.measurable_eval _) hA, Measure.map_apply hm hA] at h1
  refine h1.trans (congrArg ν ?_)
  ext ω
  rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, map_smul_eq_mul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.coe_toNNReal _ hx.le]
  exact hr' _ (apply_nonneg p _)

 
theorem ae_measure_level_eq_zero :
    ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), ν {ω | p (B x.toNNReal ω) = x} = 0 := by
  have hm : Measurable fun ω => p (B 1 ω) ^ 2 :=
    (hp.measurable.comp (hB.measurable_eval 1)).pow_const 2
  have h1 : Set.Countable {x : ℝ | 0 < ν {ω | p (B 1 ω) ^ 2 = x}} :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun x => hm (measurableSet_singleton x))
      fun x y hxy => Set.disjoint_left.2 fun ω hx hy => hxy (Eq.trans (Eq.symm hx) hy)
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [h1.ae_notMem volume] with x hx h0
  have h0' : (0 : ℝ) < x := h0
  rw [hB.measure_seminorm_rel hp h0' (r := fun x y => y = x)
    (measurableSet_eq_fun measurable_snd measurable_fst) fun y hy => ?_]
  · exact nonpos_iff_eq_zero.1 (not_lt.1 hx)
  · have h2 : 0 < √x := Real.sqrt_pos.2 h0'
    have h3 : √x * √x = x := Real.mul_self_sqrt h0'.le
    constructor
    · intro h
      have h4 : y = √x := mul_left_cancel₀ h2.ne' (h.trans h3.symm)
      rw [h4, sq, h3]
    · intro h
      rw [← Real.sqrt_sq hy, h, h3]

omit [IsProbabilityMeasure ν] [CompleteSpace H] [SecondCountableTopology H] in
theorem measurableSet_exceedance {r : ℝ → ℝ → Prop}
    (hr : MeasurableSet {q : ℝ × ℝ | r q.1 q.2}) :
    MeasurableSet {q : ℝ × Ω' | r q.1 (p (B q.1.toNNReal q.2))} := by
  have h1 : Measurable fun q : ℝ × Ω' => (q.1, p (B q.1.toNNReal q.2)) :=
    measurable_fst.prodMk (hp.measurable.comp (hB.measurable.comp
      ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)))
  exact h1 hr

 
theorem lintegral_volume_limit {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ ω, volume (Set.Ioi a ∩ {x | x < p (B x.toNNReal ω)}) ∂ν =
      ∫⁻ ω, ENNReal.ofReal (p (B 1 ω) ^ 2 - a) ∂ν := by
  have hm : Measurable fun ω => p (B 1 ω) ^ 2 :=
    (hp.measurable.comp (hB.measurable_eval 1)).pow_const 2
  have h1 : MeasurableSet {q : ℝ × Ω' | q.1 < p (B q.1.toNNReal q.2)} :=
    hB.measurableSet_exceedance hp (r := (· < ·)) (measurableSet_lt measurable_fst measurable_snd)
  have h2 : MeasurableSet {q : ℝ × Ω' | q.1 < p (B 1 q.2) ^ 2} :=
    measurableSet_lt measurable_fst (hm.comp measurable_snd)
  have h3 := lintegral_measure_section (μ := ν) (ρ := volume.restrict (Set.Ioi a)) h1
  have h4 := lintegral_measure_section (μ := ν) (ρ := volume.restrict (Set.Ioi a)) h2
  have h5 : ∫⁻ x in Set.Ioi a, ν {ω | x < p (B x.toNNReal ω)} =
      ∫⁻ x in Set.Ioi a, ν {ω | x < p (B 1 ω) ^ 2} := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx' : 0 < x := lt_of_le_of_lt ha hx
    refine hB.measure_seminorm_rel hp hx' (r := (· < ·))
      (measurableSet_lt measurable_fst measurable_snd) fun y hy => ?_
    have h6 : 0 < √x := Real.sqrt_pos.2 hx'
    have h7 : √x * √x = x := Real.mul_self_sqrt hx'.le
    have h8 : √x < y ↔ x < y ^ 2 := by
      rw [← pow_lt_pow_iff_left₀ h6.le hy two_ne_zero, Real.sq_sqrt hx'.le]
    rw [← h8]
    constructor
    · intro h
      exact lt_of_mul_lt_mul_left (h7.trans_lt h) h6.le
    · intro h
      exact h7.symm.trans_lt (mul_lt_mul_of_pos_left h h6)
  have h9 (ω : Ω') (A : Set ℝ) : volume (Set.Ioi a ∩ A) = volume.restrict (Set.Ioi a) A := by
    rw [Measure.restrict_apply' measurableSet_Ioi, Set.inter_comm]
  have h10 (ω : Ω') : volume.restrict (Set.Ioi a) {x | (x, ω) ∈ {q : ℝ × Ω' |
      q.1 < p (B 1 q.2) ^ 2}} = ENNReal.ofReal (p (B 1 ω) ^ 2 - a) := by
    rw [← h9 ω, ← Real.volume_Ioo]
    rfl
  calc ∫⁻ ω, volume (Set.Ioi a ∩ {x | x < p (B x.toNNReal ω)}) ∂ν
      = ∫⁻ ω, volume.restrict (Set.Ioi a) {x | (x, ω) ∈ {q : ℝ × Ω' |
          q.1 < p (B q.1.toNNReal q.2)}} ∂ν := lintegral_congr fun ω => h9 ω _
    _ = ∫⁻ x in Set.Ioi a, ν {ω | x < p (B x.toNNReal ω)} := h3
    _ = ∫⁻ x in Set.Ioi a, ν {ω | x < p (B 1 ω) ^ 2} := h5
    _ = _ := h4.symm.trans (lintegral_congr h10)

end Seminorm

section Covariance

variable {E H' : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {Φ : E → H}
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] [MeasurableSpace H']
  [BorelSpace H'] [SecondCountableTopology H']

 
theorem memLp_eval_one : MemLp (B 1) 2 ν := by
  have hm := hB.measurable_eval 1
  have h1 := centered_of_inner_gaussian (G := (ν.map (B 1)).toProbabilityMeasure)
    (v := fun u => (((1 : ℝ≥0) : ℝ) * ⟪S u, u⟫).toNNReal) fun u => by
      rw [Measure.coe_toProbabilityMeasure, Measure.map_map (by fun_prop) hm]
      exact hB.map_inner_eval 1 u
  rw [Measure.coe_toProbabilityMeasure] at h1
  have h2 : IsGaussian (ν.map (B 1)) := h1.1
  exact (memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable).1 IsGaussian.memLp_two_id



theorem integral_norm_sq_map (hS : S = featureCovariance P Φ) (hΦ : MemLp Φ 2 P)
    (L : H →L[ℝ] H') : ∫ ω, ‖L (B 1 ω)‖ ^ 2 ∂ν = featureVariance P fun y => L (Φ y) := by
  have hm : Measurable fun ω => L (B 1 ω) := L.continuous.measurable.comp (hB.measurable_eval 1)
  have hL : MemLp (fun y => L (Φ y)) 2 P := L.comp_memLp' hΦ
  have h1 := gaussian_feature_covariance (G := (ν.map fun ω => L (B 1 ω)).toProbabilityMeasure) hL
    fun u => by
      have h2 := hB.map_inner_eval 1 (ContinuousLinearMap.adjoint L u)
      rw [NNReal.coe_one, one_mul, hS, featureCovariance_diagonal hΦ] at h2
      simp only [ContinuousLinearMap.adjoint_inner_left] at h2
      rw [Measure.coe_toProbabilityMeasure, Measure.map_map (by fun_prop) hm]
      exact h2
  rw [Measure.coe_toProbabilityMeasure] at h1
  have h3 : IsGaussian (ν.map fun ω => L (B 1 ω)) := h1.1
  rw [← GaussianInterval.integral_norm_sq_of_featureCovariance h1.2.1 hL h1.2.2,
    integral_map hm.aemeasurable (by fun_prop)]

end Covariance

end IsBrownianPath

end CovarianceLoss.ExceedanceLimit

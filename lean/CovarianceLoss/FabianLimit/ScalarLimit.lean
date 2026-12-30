import Probability.Observation
import CovarianceLoss.FabianLimit.PowerRecursion
import CovarianceLoss.GaussianInterval.PrefixMartingale
import CovarianceLoss.LocalizedSampling.ShiftedIndex
import Mathlib.Probability.ConditionalExpectation












namespace CovarianceLoss.FabianLimit

open Filter MeasureTheory ProbabilityTheory Topology Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.LocalizedSampling
open scoped ENNReal RealInnerProductSpace

section Scale

variable {Ω Ω' H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] [NormedAddCommGroup H]
  [NormedSpace ℝ H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

 
theorem tendstoInDistribution_sqrt_smul {X : ℕ → Ω → H} {Z : Ω' → H}
    (h : TendstoInDistribution (fun (k : ℕ) ω => ((k : ℝ) + 1) ^ (1 / 2 : ℝ) • X k ω) atTop Z
      (fun _ => μ) P') :
    TendstoInDistribution (fun (n : ℕ) ω => √n • X n ω) atTop Z (fun _ => μ) P' := by
  set c : ℕ → ℝ := fun n => √(n / ((n : ℝ) + 1)) with hc
  have h1 : Tendsto c atTop (𝓝 1) := by
    have h2 := (Real.continuous_sqrt.tendsto 1).comp (tendsto_natCast_div_add_atTop (1 : ℝ))
    rwa [Real.sqrt_one] at h2
  have h3 : TendstoInMeasure μ (fun (n : ℕ) (_ : Ω) => c n) atTop fun _ => (1 : ℝ) :=
    tendstoInMeasure_of_tendsto_ae (fun n => aestronglyMeasurable_const) (.of_forall fun _ => h1)
  have h4 := h.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : H × ℝ => p.2 • p.1) (by fun_prop) h3 fun n => aemeasurable_const
  refine h4.congr (fun n => .of_forall fun ω => ?_) (.of_forall fun ω => one_smul ℝ _)
  have h5 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp only [hc]
  rw [smul_smul, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ h5.ne']

end Scale

section Sample

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]

 
theorem integral_next {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}
    (hg : AEStronglyMeasurable g P) (n : ℕ) :
    ∫ ω, g (ω n) ∂(Measure.infinitePi fun _ : ℕ => P) = ∫ y, g y ∂P :=
  Agreement.Probability.integral_comp_eval_infinitePi hg

 
theorem condExp_next {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : E → F} (hg : StronglyMeasurable g) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => P)[fun ω => g (ω n) | prefixFiltration E n]
      =ᵐ[Measure.infinitePi fun _ : ℕ => P] fun _ => ∫ y, g y ∂P := by
  have h1 : IndepFun (fun ω : ℕ → E => ω n) (samplePrefix n)
      (Measure.infinitePi fun _ : ℕ => P) := by
    refine IndepFun.symm ?_
    rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_samplePrefix n).aemeasurable
      (measurable_pi_apply n).aemeasurable, map_prefix_next, map_samplePrefix]
    congr 1
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => P) n).map_eq.symm
  have h2 := condExp_indep_eq (measurable_pi_apply n).comap_le ((prefixFiltration E).le n)
    (hg.comp_measurable (comap_measurable fun ω : ℕ → E => ω n)) h1
  refine h2.trans (.of_forall fun _ => ?_)
  exact integral_next hg.aestronglyMeasurable n

 
theorem tendsto_setIntegral_tail {h : E → ℝ} (hm : Measurable h) (h2 : MemLp h 2 P) {r : ℝ}
    (hr : 0 < r) (i : ℕ → ℕ) : Tendsto (fun j : ℕ =>
      ∫ ω in {ω : ℕ → E | r * (j : ℝ) ≤ ‖h (ω (i j))‖ ^ 2}, ‖h (ω (i j))‖ ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => P)) atTop (𝓝 0) := by
  set s : ℕ → Set E := fun j => {y | r * (j : ℝ) ≤ ‖h y‖ ^ 2} with hs
  have hsm (j : ℕ) : MeasurableSet (s j) := measurableSet_le measurable_const (hm.norm.pow_const 2)
  have hanti : Antitone s := fun j k hjk y hy =>
    (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hjk) hr.le).trans hy
  have h3 := tendsto_setIntegral_of_antitone hsm hanti
    ⟨0, (h2.integrable_norm_pow two_ne_zero).integrableOn⟩
  have h4 : ⋂ j, s j = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_
    obtain ⟨j, hj⟩ := exists_nat_gt (‖h y‖ ^ 2 / r)
    rw [div_lt_iff₀' hr] at hj
    exact absurd (hj.trans_le (Set.mem_iInter.1 hy j)) (lt_irrefl _)
  rw [h4, Measure.restrict_empty, integral_zero_measure] at h3
  refine h3.congr fun j => ?_
  have h5 := (measurePreserving_eval_infinitePi (fun _ : ℕ => P) (i j)).map_eq
  have h6 := setIntegral_map (μ := Measure.infinitePi fun _ : ℕ => P) (g := Function.eval (i j))
    (f := fun y => ‖h y‖ ^ 2) (hsm j) (hm.norm.pow_const 2).aestronglyMeasurable
    (measurable_pi_apply (i j)).aemeasurable
  rw [h5] at h6
  exact h6

variable {f : E → ℝ} {x : ℕ → (ℕ → E) → ℝ} {r p e : ℕ → ℝ} {g c t : ℝ}

theorem smul_one_apply (s y : ℝ) : (s • (1 : ℝ →L[ℝ] ℝ)) y = s * y := rfl

 
theorem condExp_inner_next_sq (hf : Measurable f) (n : ℕ) (u : ℝ) :
    (Measure.infinitePi fun _ : ℕ => P)[fun ω => ⟪u, f (ω (n - 1)) - ∫ y, f y ∂P⟫ ^ 2 |
      previous (prefixFiltration E) n] =ᵐ[Measure.infinitePi fun _ : ℕ => P]
        fun _ => ⟪u, (Var[f; P] • (1 : ℝ →L[ℝ] ℝ)) u⟫ := by
  have h1 : StronglyMeasurable fun y => ⟪u, f y - ∫ z, f z ∂P⟫ ^ 2 :=
    Measurable.stronglyMeasurable (by fun_prop)
  refine (condExp_next (P := P) h1 (n - 1)).trans (.of_forall fun _ => ?_)
  simp only
  rw [smul_one_apply, variance_eq_integral hf.aemeasurable]
  simp only [RCLike.inner_apply, conj_trivial, mul_pow]
  rw [integral_mul_const]
  ring

 
theorem powerRecursion_iid (hf : Measurable f) (hf2 : MemLp f 2 P) (hg : 1 / 2 < g)
    (hr : Tendsto r atTop (𝓝 g)) (hp : Tendsto p atTop (𝓝 c))
    (he : Tendsto (fun k : ℕ => √((k : ℝ) + 1) * e k) atTop (𝓝 t))
    (hx : ∀ k, AEStronglyMeasurable (x k) (Measure.infinitePi fun _ : ℕ => P))
    (hrec : ∀ k : ℕ, ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), x (k + 1) ω = x k ω +
      ((k : ℝ) + 1)⁻¹ * (p k * (f (ω k) - ∫ y, f y ∂P) + e k - r k * x k ω)) :
    PowerRecursion (Measure.infinitePi fun _ : ℕ => P) (previous (prefixFiltration E)) 1 1
      (fun n => x (n - 1)) (fun n ω => f (ω (n - 1)) - ∫ y, f y ∂P)
      (fun n _ => √(((n - 1 : ℕ) : ℝ) + 1) * e (n - 1)) (fun n _ => r (n - 1) • 1)
      (fun n _ => p (n - 1) • 1) (g • 1) (c • 1) (Var[f; P] • 1) t where
  alpha_pos := one_pos
  alpha_le_one := le_rfl
  coercive := by
    refine ⟨g - 1 / 2, by linarith, fun y => le_of_eq ?_⟩
    rw [betaPlus_one, sub_add_cancel, smul_one_apply, ← smul_eq_mul, ← smul_eq_mul,
      real_inner_smul_right, real_inner_self_eq_norm_sq, smul_eq_mul]
  measurable_state := fun n _ => hx _
  measurable_drift := fun n _ => stronglyMeasurable_const
  measurable_multiplier := fun n _ => stronglyMeasurable_const
  measurable_innovation := fun n hn => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h1 : Measurable[prefixFiltration E (k + 1)] fun ω : ℕ → E => ω k :=
      (measurable_prefix_next (Nat.lt_succ_self k)).snd
    exact ((hf.comp h1).sub_const _).stronglyMeasurable
  memLp_innovation := fun n _ => (hf2.sub (memLp_const _)).comp_measurePreserving
    (measurePreserving_eval_infinitePi (fun _ : ℕ => P) (n - 1))
  tendsto_drift := .of_forall fun ω => (hr.comp (tendsto_sub_atTop_nat 1)).smul_const _
  tendsto_multiplier := .of_forall fun ω => (hp.comp (tendsto_sub_atTop_nat 1)).smul_const _
  remainder := Or.inl (.of_forall fun ω => he.comp (tendsto_sub_atTop_nat 1))
  centred := fun n _ => by
    refine (condExp_next (P := P) (g := fun y => f y - ∫ z, f z ∂P)
      (hf.sub_const _).stronglyMeasurable (n - 1)).trans (.of_forall fun _ => ?_)
    simp only [Pi.zero_apply]
    rw [integral_sub (hf2.integrable one_le_two) (integrable_const _)]
    simp
  covariance_bounded := by
    refine ⟨0, fun n _ u => ?_⟩
    filter_upwards [condExp_inner_next_sq hf n u] with ω hω
    rw [hω, sub_self, abs_zero, zero_mul]
  tendsto_covariance := fun u => by
    filter_upwards [ae_all_iff.2 fun n : ℕ => condExp_inner_next_sq (P := P) hf n u] with ω hω
    exact tendsto_const_nhds.congr fun n => (hω n).symm
  lindeberg := Or.inl fun s hs => by
    simp only [Real.rpow_one]
    exact tendsto_setIntegral_tail (hf.sub_const _) (hf2.sub (memLp_const _)) hs fun j => j - 1
  recursion := fun n hn => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    filter_upwards [hrec k] with ω hω
    have h0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have e1 : ((k : ℝ) + 1) ^ (-(1 : ℝ) - 1 / 2) * √((k : ℝ) + 1) = ((k : ℝ) + 1)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add h0, ← Real.rpow_neg_one]
      norm_num
    have e2 : (-(1 + 1) / 2 : ℝ) = -1 := by norm_num
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, smul_one_apply, smul_eq_mul, e2,
      Real.rpow_neg_one]
    rw [hω, ← mul_assoc (((k : ℝ) + 1) ^ (-(1 : ℝ) - 1 / 2)), e1]
    ring




theorem tendstoInDistribution_iid (hf : Measurable f) (hf2 : MemLp f 2 P) (hg : 1 / 2 < g)
    (hr : Tendsto r atTop (𝓝 g)) (hp : Tendsto p atTop (𝓝 c))
    (he : Tendsto (fun k : ℕ => √((k : ℝ) + 1) * e k) atTop (𝓝 t))
    (hx : ∀ k, AEStronglyMeasurable (x k) (Measure.infinitePi fun _ : ℕ => P))
    (hrec : ∀ k : ℕ, ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), x (k + 1) ω = x k ω +
      ((k : ℝ) + 1)⁻¹ * (p k * (f (ω k) - ∫ y, f y ∂P) + e k - r k * x k ω)) :
    TendstoInDistribution (fun (n : ℕ) ω => √n * x n ω) atTop id
      (fun _ => Measure.infinitePi fun _ : ℕ => P)
        (gaussianReal (t / (g - 1 / 2)) (c ^ 2 * Var[f; P] / (2 * g - 1)).toNNReal) := by
  have hg1 : 0 < g - 1 / 2 := by linarith
  have hg2 : 0 < 2 * g - 1 := by linarith
  set v : ℝ := c ^ 2 * Var[f; P] / (2 * g - 1) with hv
  set w : ℝ := t / (g - 1 / 2) with hw
  have hv0 : 0 ≤ v := div_nonneg (mul_nonneg (sq_nonneg c) (variance_nonneg f P)) hg2.le
  have hadj (s : ℝ) : ContinuousLinearMap.adjoint (s • (1 : ℝ →L[ℝ] ℝ)) = s • 1 := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, star_one, star_trivial]
  have hB : g • (1 : ℝ →L[ℝ] ℝ) - (betaPlus 1 1 / 2) • 1 = (g - 1 / 2) • 1 := by
    rw [betaPlus_one]
    exact (sub_smul g (1 / 2) (1 : ℝ →L[ℝ] ℝ)).symm
  have hin (y z : ℝ) : ⟪y, z⟫ = z * y := rfl
  have h := (powerRecursion_iid hf hf2 hg hr hp he hx hrec).tendstoInDistribution (M := v • 1)
    (w := w) (P' := gaussianReal w v.toNNReal) (Y := fun y => y - w)
    (fun y => by
      rw [smul_one_apply, hin, mul_assoc]
      exact mul_nonneg hv0 (mul_self_nonneg y))
    (fun y => by
      rw [hB, hadj, hadj]
      simp only [ContinuousLinearMap.comp_apply, smul_one_apply, hin]
      rw [hv]
      field_simp
      ring)
    (by rw [hB, smul_one_apply, hw, mul_div_cancel₀ _ hg1.ne'])
    (measurable_id.sub_const w).aemeasurable
    (fun u => by
      rw [gaussianReal_map_sub_const, sub_self, charFun_gaussianReal, Real.coe_toNNReal v hv0,
        smul_one_apply, hin, Complex.ofReal_exp]
      congr 1
      push_cast
      ring)
  simp only [sub_add_cancel, Nat.add_sub_cancel] at h
  exact tendstoInDistribution_sqrt_smul h

end Sample

end CovarianceLoss.FabianLimit

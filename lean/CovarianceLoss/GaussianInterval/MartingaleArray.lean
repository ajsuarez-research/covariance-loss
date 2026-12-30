import CovarianceLoss.GaussianInterval.AsymptoticFields
import CovarianceLoss.GaussianInterval.StoppedProduct
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.FixedKernel
open scoped ENNReal Topology

variable {Ω : Type*}

section Selection

variable {m₀ : MeasurableSpace Ω} {μ : Measure Ω}



theorem exists_index_tendsto_ae {Y : ℕ → ℕ → Ω → ℝ}
    (h : ∀ n, TendstoInMeasure μ (Y n) atTop fun _ => 0) :
    ∃ N : ℕ → ℕ, ∀ ℓ : ℕ → ℕ, (∀ n, N n ≤ ℓ n) →
      ∀ᵐ ω ∂μ, Tendsto (fun n => Y n (ℓ n) ω) atTop (𝓝 0) := by
  have h1 (n : ℕ) : ∃ N, ∀ j, N ≤ j →
      μ {ω | (1 / 2 : ℝ) ^ n ≤ ‖Y n j ω - 0‖} ≤ (1 / 2 : ℝ≥0∞) ^ n := by
    have h2 := (tendstoInMeasure_iff_norm.1 (h n)) ((1 / 2 : ℝ) ^ n) (by positivity)
    exact eventually_atTop.1 (h2.eventually (ge_mem_nhds (ENNReal.pow_pos (by simp) n)))
  choose N hN using h1
  refine ⟨N, fun ℓ hℓ => ?_⟩
  have h3 : ∑' n, μ {ω | (1 / 2 : ℝ) ^ n ≤ ‖Y n (ℓ n) ω - 0‖} ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun n => hN n (ℓ n) (hℓ n))
    rw [ENNReal.tsum_geometric]
    simp
  filter_upwards [ae_eventually_notMem h3] with ω hω
  refine squeeze_zero_norm' ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
    (by norm_num) (by norm_num))
  filter_upwards [hω] with n hn
  simp only [not_le, sub_zero] at hn
  exact hn.le

end Selection

section Pointwise

variable {ψ : ℕ → ℕ → Ω → ℝ} {ω : Ω} {ℓ : ℕ → ℕ} {T S θ : ℕ → ℝ} {W u a : ℝ}



theorem tendsto_mcleishCorrection_row (t : ℝ) (hS : ∀ n j, |ψ n j ω| ≤ S n)
    (hS0 : Tendsto S atTop (𝓝 0))
    (hV : Tendsto (fun n => ∑ j ∈ range (ℓ n), ψ n j ω ^ 2) atTop (𝓝 u)) :
    Tendsto (fun n => mcleishCorrection (ψ n) t (ℓ n) ω) atTop
      (𝓝 ((Real.exp (-(t ^ 2 * u) / 2) : ℝ) : ℂ)) := by
  have h1 : Tendsto (fun n => |t| * S n) atTop (𝓝 0) := by
    have h := hS0.const_mul |t|
    rwa [mul_zero] at h
  have h2 : Tendsto (fun n => ∑ j ∈ range (ℓ n), expRemainder (t * ψ n j ω)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n => |t| ^ 3 * (S n * ∑ j ∈ range (ℓ n), ψ n j ω ^ 2)) atTop (𝓝 0) := by
      have h := (hS0.mul hV).const_mul (|t| ^ 3)
      rwa [zero_mul, mul_zero] at h
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [h1.eventually (ge_mem_nhds one_half_pos)] with n hn
    exact norm_sum_expRemainder_le_sum t (hS n) hn (ℓ n)
  have h3 : Tendsto (fun n => -(t ^ 2 * ∑ j ∈ range (ℓ n), ψ n j ω ^ 2) / 2) atTop
      (𝓝 (-(t ^ 2 * u) / 2)) := (hV.const_mul (t ^ 2)).neg.div_const 2
  have h4 := (Complex.continuous_exp.tendsto _).comp
    (((Complex.continuous_ofReal.tendsto _).comp h3).add h2)
  rw [add_zero, ← Complex.ofReal_exp] at h4
  exact h4



theorem tendsto_exp_sub_smul_mcleish (t : ℝ) (hS : ∀ n j, |ψ n j ω| ≤ S n)
    (hS0 : Tendsto S atTop (𝓝 0)) (hW : ∀ n j, |ψ n j ω| ≤ W)
    (hT : Tendsto (fun n => ∑ j ∈ range (ℓ n), ψ n j ω - T n) atTop (𝓝 0))
    (hV : Tendsto (fun n => ∑ j ∈ range (ℓ n), ψ n j ω ^ 2) atTop (𝓝 u)) (ha : 0 ≤ a)
    (hu : u < a) (hθ : Tendsto θ atTop (𝓝 (Real.exp (-(t ^ 2 * u) / 2)))) :
    Tendsto (fun n => Complex.exp (((t * T n : ℝ) : ℂ) * Complex.I) -
      θ n • mcleish (levelStep (ψ n) a) t (ℓ n) ω) atTop (𝓝 0) := by
  set C := Real.exp (t ^ 2 * a / 2) * (1 + |t| * W) with hC
  set e : ℕ → ℂ := fun n =>
    Complex.exp (((t * (∑ j ∈ range (ℓ n), ψ n j ω - T n) : ℝ) : ℂ) * Complex.I) with he
  have h1 : Tendsto e atTop (𝓝 1) := by
    have h := (Complex.continuous_exp.tendsto _).comp
      (((Complex.continuous_ofReal.tendsto _).comp (hT.const_mul t)).mul_const Complex.I)
    rw [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h
    exact h
  have h2 : Tendsto (fun n => mcleishCorrection (ψ n) t (ℓ n) ω - (θ n : ℂ)) atTop (𝓝 0) := by
    have h := (tendsto_mcleishCorrection_row t hS hS0 hV).sub
      ((Complex.continuous_ofReal.tendsto _).comp hθ)
    rwa [sub_self] at h
  have h3 : Tendsto (fun n => ‖1 - e n‖ + C * ‖mcleishCorrection (ψ n) t (ℓ n) ω - (θ n : ℂ)‖)
      atTop (𝓝 0) := by
    have h := (h1.const_sub 1).norm.add (h2.norm.const_mul C)
    rwa [sub_self, norm_zero, mul_zero, add_zero] at h
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [hV.eventually (gt_mem_nhds hu)] with n hn
  have h4 : Complex.exp (((t * T n : ℝ) : ℂ) * Complex.I) * e n =
      mcleish (levelStep (ψ n) a) t (ℓ n) ω * mcleishCorrection (ψ n) t (ℓ n) ω := by
    rw [mcleish_levelStep_of_lt t hn, ← exp_sum_eq, he, ← Complex.exp_add, ← add_mul,
      ← Complex.ofReal_add]
    congr 3
    ring
  have h5 : Complex.exp (((t * T n : ℝ) : ℂ) * Complex.I) -
      θ n • mcleish (levelStep (ψ n) a) t (ℓ n) ω =
      Complex.exp (((t * T n : ℝ) : ℂ) * Complex.I) * (1 - e n) +
        mcleish (levelStep (ψ n) a) t (ℓ n) ω *
          (mcleishCorrection (ψ n) t (ℓ n) ω - (θ n : ℂ)) := by
    rw [mul_sub, mul_sub, h4, Complex.real_smul]
    ring
  rw [h5]
  refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_mcleish_levelStep_le ha t (hW n) (ℓ n)) (norm_nonneg _)

end Pointwise





structure ArrayConditions {m₀ : MeasurableSpace Ω} (μ : Measure Ω) (F : ℕ → Filtration ℕ m₀)
    (ψ : ℕ → ℕ → Ω → ℝ) (T : ℕ → Ω → ℝ) (k : ℕ → ℕ) (𝒰 : MeasurableSpace Ω) (W U : Ω → ℝ) :
    Prop where
  field_le : 𝒰 ≤ m₀
  asymptotic : AsymptoticField μ (fun n => F n (k n)) 𝒰
  adapted : ∀ n j, StronglyMeasurable[F n (j + 1)] (ψ n j)
  integrable : ∀ n j, Integrable (ψ n j) μ
  centred : ∀ n j, μ[ψ n j | F n j] =ᵐ[μ] 0
  sum_meas : ∀ n, AEStronglyMeasurable[m₀] (T n) μ
  sum_limit : ∀ n, TendstoInMeasure μ (fun h ω => ∑ j ∈ range h, ψ n j ω) atTop (T n)
  dominating : Integrable W μ
  dominated : ∀ᵐ ω ∂μ, ∀ n j, |ψ n j ω| ≤ W ω
  small : ∀ᵐ ω ∂μ, Tendsto (fun n => ⨆ j, |ψ n j ω|) atTop (𝓝 0)
  small_start : ∀ᵐ ω ∂μ, Tendsto (fun n => (k n : ℝ) * ⨆ j, |ψ n j ω|) atTop (𝓝 0)
  squares : ∀ᵐ ω ∂μ, Tendsto (fun n => ∑' j, ENNReal.ofReal (ψ n j ω ^ 2)) atTop
    (𝓝 (ENNReal.ofReal (U ω)))
  limit_field : Measurable[𝒰] U
  limit_nonneg : ∀ᵐ ω ∂μ, 0 ≤ U ω

namespace ArrayConditions

variable {𝒰 m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : ℕ → Filtration ℕ m₀} {ψ : ℕ → ℕ → Ω → ℝ} {T : ℕ → Ω → ℝ} {k : ℕ → ℕ} {W U : Ω → ℝ}



theorem exists_row_lengths (h : ArrayConditions μ F ψ T k 𝒰 W U) :
    ∃ ℓ : ℕ → ℕ, (∀ n, k n ≤ ℓ n) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => ∑ j ∈ range (ℓ n), ψ n j ω - T n ω) atTop (𝓝 0)) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => ∑ j ∈ range (ℓ n), ψ n j ω ^ 2) atTop (𝓝 (U ω)) := by
  have hψm (n j : ℕ) : Measurable (ψ n j) := ((h.adapted n j).mono ((F n).le _)).measurable
  set V : ℕ → Ω → ℝ≥0∞ := fun n ω => ∑' j, ENNReal.ofReal (ψ n j ω ^ 2) with hV
  have hVm (n : ℕ) : Measurable (V n) :=
    Measurable.tsum fun j => ((hψm n j).pow_const 2).ennreal_ofReal
  set r : ℕ → ℕ → Ω → ℝ := fun n i => (V n ⁻¹' {∞})ᶜ.indicator
    fun ω => (V n ω).toReal - ∑ j ∈ range i, ψ n j ω ^ 2 with hr
  have hrm (n i : ℕ) : Measurable (r n i) :=
    ((hVm n).ennreal_toReal.sub (Finset.measurable_fun_sum _ fun j _ =>
      (hψm n j).pow_const 2)).indicator (hVm n (measurableSet_singleton ∞)).compl
  have hr0 (n : ℕ) (ω : Ω) : Tendsto (fun i => r n i ω) atTop (𝓝 0) := by
    by_cases hω : V n ω = ∞
    · have h1 (i : ℕ) : r n i ω = 0 := Set.indicator_of_notMem (by simpa using hω) _
      simp only [h1, tendsto_const_nhds]
    · have h1 (i : ℕ) : r n i ω = (V n ω).toReal - ∑ j ∈ range i, ψ n j ω ^ 2 :=
        Set.indicator_of_mem (by simpa using hω) _
      have h2 := ENNReal.summable_toReal hω
      have h3 := h2.hasSum.tendsto_sum_nat
      rw [← ENNReal.tsum_toReal_eq fun j => ENNReal.ofReal_ne_top] at h3
      simp only [ENNReal.toReal_ofReal (sq_nonneg _)] at h3
      have h4 := h3.const_sub (V n ω).toReal
      rw [sub_self] at h4
      exact h4.congr fun i => (h1 i).symm
  obtain ⟨N₁, hN₁⟩ := exists_index_tendsto_ae (μ := μ)
    (Y := fun n i ω => ∑ j ∈ range i, ψ n j ω - T n ω) fun n => by
      have h1 := tendstoInMeasure_iff_norm.1 (h.sum_limit n)
      refine tendstoInMeasure_iff_norm.2 fun ε hε => ?_
      simpa only [sub_zero] using h1 ε hε
  obtain ⟨N₂, hN₂⟩ := exists_index_tendsto_ae (μ := μ) (Y := r) fun n =>
    tendstoInMeasure_of_tendsto_ae (fun i => (hrm n i).aestronglyMeasurable)
      (ae_of_all _ (hr0 n))
  refine ⟨fun n => max (k n) (max (N₁ n) (N₂ n)), fun n => le_max_left _ _,
    hN₁ _ fun n => (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  filter_upwards [hN₂ _ fun n => (le_max_right (N₁ n) (N₂ n)).trans (le_max_right (k n) _),
    h.squares, h.limit_nonneg] with ω h1 h2 h3
  have h4 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h2
  rw [ENNReal.toReal_ofReal h3] at h4
  have h5 := h4.sub h1
  rw [sub_zero] at h5
  refine h5.congr' ?_
  filter_upwards [h2.eventually (gt_mem_nhds (ENNReal.ofReal_lt_top (r := U ω)))] with n hn
  have h6 : r n (max (k n) (max (N₁ n) (N₂ n))) ω = (V n ω).toReal -
      ∑ j ∈ range (max (k n) (max (N₁ n) (N₂ n))), ψ n j ω ^ 2 :=
    Set.indicator_of_mem (by simpa using hn.ne) _
  rw [h6, Function.comp_apply, sub_sub_cancel]

 
theorem tendsto_condExp_exp_on (h : ArrayConditions μ F ψ T k 𝒰 W U) (t : ℝ) {a : ℝ}
    (ha : 0 ≤ a) : ∀ᵐ ω ∂μ, U ω < a →
      Tendsto (fun n => (μ[fun ω' => Complex.exp (((t * T n ω' : ℝ) : ℂ) * Complex.I) |
        F n (k n)]) ω) atTop (𝓝 ((Real.exp (-(t ^ 2 * U ω) / 2) : ℝ) : ℂ)) := by
  obtain ⟨ℓ, hkℓ, hsum, hsq⟩ := h.exists_row_lengths
  set A : Set Ω := {ω | U ω < a} with hAdef
  have hA : MeasurableSet[𝒰] A := h.limit_field measurableSet_Iio
  set θ : Ω → ℝ := A.indicator fun ω => Real.exp (-(t ^ 2 * U ω) / 2) with hθdef
  have hθA {ω : Ω} (hω : U ω < a) : θ ω = Real.exp (-(t ^ 2 * U ω) / 2) :=
    Set.indicator_of_mem (s := A) hω _
  have hθm : StronglyMeasurable[𝒰] θ :=
    ((Real.measurable_exp.comp (((h.limit_field.const_mul (t ^ 2)).neg).div_const
      2)).stronglyMeasurable).indicator hA
  have hθ0 (ω : Ω) : 0 ≤ θ ω := Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) ω
  have hθ1 : ∀ᵐ ω ∂μ, θ ω ≤ 1 := by
    filter_upwards [h.limit_nonneg] with ω hω
    refine (Set.indicator_le_self' (fun _ _ => (Real.exp_pos _).le) ω).trans ?_
    refine Real.exp_le_one_iff.2 ?_
    have h1 := mul_nonneg (sq_nonneg t) hω
    linarith
  have hθi : Integrable θ μ := Integrable.of_bound (hθm.mono h.field_le).aestronglyMeasurable 1 (by
    filter_upwards [hθ1] with ω hω
    rwa [Real.norm_of_nonneg (hθ0 ω)])
  set θ' : ℕ → Ω → ℝ := fun n => μ[θ | F n (k n)] with hθ'def
  have hθ'0 : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ θ' n ω :=
    ae_all_iff.2 fun n => condExp_nonneg (ae_of_all _ hθ0)
  have hθ'1 : ∀ᵐ ω ∂μ, ∀ n, θ' n ω ≤ 1 := by
    refine ae_all_iff.2 fun n => ?_
    have h1 := condExp_mono (m := F n (k n)) hθi (integrable_const (1 : ℝ)) hθ1
    rw [condExp_const ((F n).le _)] at h1
    exact h1
  have hθ'l : ∀ᵐ ω ∂μ, Tendsto (fun n => θ' n ω) atTop (𝓝 (θ ω)) := by
    have h1 := h.asymptotic θ hθi
    rwa [condExp_of_stronglyMeasurable h.field_le hθm hθi] at h1
  have hθ'm (n : ℕ) : StronglyMeasurable[F n (k n)] (θ' n) := stronglyMeasurable_condExp
  set L : ℕ → Ω → ℂ := fun n => mcleish (levelStep (ψ n) a) t (ℓ n) with hLdef
  have hLi (n : ℕ) : Integrable (L n) μ :=
    integrable_mcleish_levelStep (h.adapted n) (h.integrable n) a t (ℓ n)
  have hLb : ∀ᵐ ω ∂μ, ∀ n, ‖L n ω‖ ≤ Real.exp (t ^ 2 * a / 2) * (1 + |t| * W ω) := by
    filter_upwards [h.dominated] with ω hω n
    exact norm_mcleish_levelStep_le ha t (hω n) (ℓ n)
  set X : ℕ → Ω → ℂ := fun n ω => Complex.exp (((t * T n ω : ℝ) : ℂ) * Complex.I) with hXdef
  have hX1 (n : ℕ) (ω : Ω) : ‖X n ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hXm (n : ℕ) : AEStronglyMeasurable (X n) μ :=
    (by fun_prop : Continuous fun x : ℝ => Complex.exp (((t * x : ℝ) : ℂ) * Complex.I))
      |>.comp_aestronglyMeasurable (h.sum_meas n)
  have hXi (n : ℕ) : Integrable (X n) μ :=
    Integrable.of_bound (hXm n) 1 (ae_of_all _ fun ω => (hX1 n ω).le)
  have hθLi (n : ℕ) : Integrable (θ' n • L n) μ := (hLi n).bdd_smul 1
    ((hθ'm n).mono ((F n).le _)).aestronglyMeasurable (by
      filter_upwards [hθ'0, hθ'1] with ω h1 h2
      rw [Real.norm_of_nonneg (h1 n)]
      exact h2 n)
  have hW₁ : Integrable (fun ω => 1 + Real.exp (t ^ 2 * a / 2) * (1 + |t| * W ω)) μ :=
    (integrable_const 1).add (((integrable_const 1).add (h.dominating.const_mul |t|)).const_mul _)
  have hDb : ∀ᵐ ω ∂μ, ∀ n, ‖(X n - θ' n • L n) ω‖ ≤
      1 + Real.exp (t ^ 2 * a / 2) * (1 + |t| * W ω) := by
    filter_upwards [hθ'0, hθ'1, hLb] with ω h1 h2 h3 n
    refine (norm_sub_le _ _).trans (add_le_add (hX1 n ω).le ?_)
    rw [Pi.smul_apply', norm_smul, Real.norm_of_nonneg (h1 n)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h2 n)).trans (h3 n)
  have hDl : ∀ᵐ ω ∂μ, ω ∈ A → Tendsto (fun n => (X n - θ' n • L n) ω) atTop (𝓝 0) := by
    filter_upwards [h.dominated, h.small, hsum, hsq, hθ'l] with ω h1 h2 h3 h4 h5 hω
    rw [hθA hω] at h5
    exact tendsto_exp_sub_smul_mcleish t
      (fun n j => le_ciSup (f := fun j => |ψ n j ω|) ⟨W ω, by rintro _ ⟨i, rfl⟩; exact h1 n i⟩ j)
      h2 h1 h3 h4 ha hω h5
  have h1 := h.asymptotic.tendsto_condExp_zero_on h.field_le hW₁
    (fun n => (hXm n).sub (hθLi n).aestronglyMeasurable) hDb hA hDl
  have h2 : ∀ᵐ ω ∂μ, ∀ n, (μ[X n - θ' n • L n | F n (k n)]) ω =
      (μ[X n | F n (k n)]) ω - θ' n ω • mcleish (levelStep (ψ n) a) t (k n) ω := by
    refine ae_all_iff.2 fun n => ?_
    filter_upwards [condExp_sub (hXi n) (hθLi n) (F n (k n)),
      condExp_smul_of_aestronglyMeasurable_left (hθ'm n).aestronglyMeasurable (hθLi n) (hLi n),
      condExp_mcleish_levelStep (h.adapted n) (h.integrable n) (h.centred n) a t (hkℓ n)]
      with ω h3 h4 h5
    rw [h3, Pi.sub_apply, h4, Pi.smul_apply', h5]
  have h3 : ∀ᵐ ω ∂μ, Tendsto (fun n => mcleish (levelStep (ψ n) a) t (k n) ω) atTop (𝓝 1) := by
    filter_upwards [h.dominated, h.small_start] with ω h4 h5
    have h6 : Tendsto (fun n => Real.exp (|t| * (k n * ⨆ j, |ψ n j ω|)) - 1) atTop (𝓝 0) := by
      have h7 := ((Real.continuous_exp.tendsto _).comp (h5.const_mul |t|)).sub_const 1
      rwa [mul_zero, Real.exp_zero, sub_self] at h7
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h6
    exact norm_mcleish_levelStep_sub_one_le a t (fun j => le_ciSup (f := fun j => |ψ n j ω|)
      ⟨W ω, by rintro _ ⟨i, rfl⟩; exact h4 n i⟩ j) (k n)
  filter_upwards [h1, h2, h3, hθ'l] with ω h1 h2 h3 h4 hω
  rw [hθA hω] at h4
  have h5 := (h1 hω).add (h4.smul h3)
  rw [zero_add, Complex.real_smul, mul_one] at h5
  exact h5.congr fun n => by rw [h2 n, sub_add_cancel]



theorem tendsto_condExp_exp (h : ArrayConditions μ F ψ T k 𝒰 W U) (t : ℝ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[fun ω' => Complex.exp (((t * T n ω' : ℝ) : ℂ) * Complex.I) |
      F n (k n)]) ω) atTop (𝓝 ((Real.exp (-(t ^ 2 * U ω) / 2) : ℝ) : ℂ)) := by
  have h1 : ∀ᵐ ω ∂μ, ∀ a : ℕ, U ω < a →
      Tendsto (fun n => (μ[fun ω' => Complex.exp (((t * T n ω' : ℝ) : ℂ) * Complex.I) |
        F n (k n)]) ω) atTop (𝓝 ((Real.exp (-(t ^ 2 * U ω) / 2) : ℝ) : ℂ)) :=
    ae_all_iff.2 fun a => h.tendsto_condExp_exp_on t a.cast_nonneg
  filter_upwards [h1] with ω h1
  obtain ⟨a, ha⟩ := exists_nat_gt (U ω)
  exact h1 a ha

end ArrayConditions

end CovarianceLoss.GaussianInterval

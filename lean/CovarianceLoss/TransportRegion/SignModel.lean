import CovarianceLoss.TransportRegion.Collinear
import CovarianceLoss.TransportRegion.DelayedCell

















open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Dirichlet
  CovarianceLoss.HilbertCoupling
open scoped ENNReal

namespace CovarianceLoss.TransportRegion

 
def sgn (b : Bool) : ℝ := if b then 1 else -1

 
def signX (e : Bool × Bool) : ℝ := sgn e.1

 
def signY (e : Bool × Bool) : ℝ := sgn e.2

theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]

theorem sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> simp [sgn]

theorem abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

theorem abs_signX (e : Bool × Bool) : |signX e| = 1 := abs_sgn e.1

theorem abs_signY (e : Bool × Bool) : |signY e| = 1 := abs_sgn e.2

theorem measurable_signX : Measurable signX := measurable_of_countable _

theorem measurable_signY : Measurable signY := measurable_of_countable _

variable (ρ : Set.Icc (0 : ℝ) 1)



noncomputable def row (y : Bool) : Measure (Bool × Bool) :=
  ENNReal.ofReal ((1 + ρ) / 2) • Measure.dirac (y, y) +
    ENNReal.ofReal ((1 - ρ) / 2) • Measure.dirac (!y, y)

 
noncomputable def signLaw : Measure (Bool × Bool) :=
  ENNReal.ofReal (1 / 2) • row ρ true + ENNReal.ofReal (1 / 2) • row ρ false

 
noncomputable def signKernel : Kernel (Bool × Bool) (Bool × Bool) :=
  Kernel.ofFunOfCountable fun e ↦ row ρ e.2

theorem signKernel_apply (e : Bool × Bool) : signKernel ρ e = row ρ e.2 := rfl

theorem row_weights :
    ENNReal.ofReal ((1 + ρ) / 2) + ENNReal.ofReal ((1 - ρ) / 2) = 1 := by
  have h0 := ρ.2.1
  have h1 := ρ.2.2
  rw [← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_one]
  congr 1
  ring

theorem half_weights : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
  congr 1
  norm_num

instance isProbabilityMeasure_row (y : Bool) : IsProbabilityMeasure (row ρ y) := by
  refine ⟨?_⟩
  simp only [row, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact row_weights ρ

instance isProbabilityMeasure_signLaw : IsProbabilityMeasure (signLaw ρ) := by
  refine ⟨?_⟩
  simp only [signLaw, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact half_weights

instance isMarkovKernel_signKernel : IsMarkovKernel (signKernel ρ) :=
  ⟨fun e ↦ by rw [signKernel_apply]; infer_instance⟩

 
theorem integral_row (y : Bool) (f : Bool × Bool → ℝ) :
    ∫ e, f e ∂row ρ y = (1 + ρ) / 2 * f (y, y) + (1 - ρ) / 2 * f (!y, y) := by
  have h0 := ρ.2.1
  have h1 := ρ.2.2
  have i (e : Bool × Bool) (c : ℝ) : Integrable f (ENNReal.ofReal c • Measure.dirac e) :=
    Integrable.smul_measure .of_finite ENNReal.ofReal_ne_top
  rw [row, integral_add_measure (i _ _) (i _ _), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul, smul_eq_mul]

 
theorem integral_signLaw (f : Bool × Bool → ℝ) :
    ∫ e, f e ∂signLaw ρ = (1 + ρ) / 4 * (f (true, true) + f (false, false)) +
      (1 - ρ) / 4 * (f (false, true) + f (true, false)) := by
  have i (y : Bool) : Integrable f (ENNReal.ofReal (1 / 2) • row ρ y) :=
    Integrable.smul_measure .of_finite ENNReal.ofReal_ne_top
  rw [signLaw, integral_add_measure (i _) (i _), integral_smul_measure, integral_smul_measure,
    integral_row, integral_row, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul]
  simp only [Bool.not_true, Bool.not_false]
  ring

 
theorem signKernel_comp_row (y : Bool) : signKernel ρ ∘ₘ row ρ y = row ρ y := by
  have hd (e : Bool × Bool) : signKernel ρ ∘ₘ Measure.dirac e = signKernel ρ e :=
    Measure.dirac_bind (signKernel ρ).measurable e
  conv_lhs => rw [row]
  rw [Measure.comp_add, Measure.comp_smul, Measure.comp_smul, hd, hd, signKernel_apply,
    signKernel_apply, ← add_smul, row_weights, one_smul]

 
theorem isCellKernel_sign : IsCellKernel (signLaw ρ) (signKernel ρ) where
  invariant := by
    conv_lhs => rw [signLaw]
    rw [Measure.comp_add, Measure.comp_smul, Measure.comp_smul, signKernel_comp_row,
      signKernel_comp_row]
    rfl
  carried e := by
    rw [signKernel_apply, row, ae_add_measure_iff]
    constructor <;> refine Measure.ae_smul_measure ?_ _ <;> rw [ae_dirac_eq] <;>
      exact Filter.eventually_pure.2 rfl

 
theorem integral_signX_kernel (e : Bool × Bool) :
    ∫ y, signX y ∂signKernel ρ e = ρ * signY e := by
  rw [signKernel_apply, integral_row]
  simp only [signX, signY, sgn_not]
  ring

 
theorem integral_signY_kernel (e : Bool × Bool) :
    ∫ y, signY y ∂signKernel ρ e = signY e := by
  rw [signKernel_apply, integral_row]
  simp only [signY]
  ring

 
theorem featureVariance_signY_kernel (e : Bool × Bool) :
    featureVariance (signKernel ρ e) signY = 0 := by
  unfold featureVariance
  rw [integral_signY_kernel, signKernel_apply, integral_row]
  simp only [Real.norm_eq_abs, sq_abs, signY, sgn_sq]
  ring

theorem integral_signX_law : ∫ e, signX e ∂signLaw ρ = 0 := by
  rw [integral_signLaw]
  simp [signX, sgn]

theorem integral_signY_law : ∫ e, signY e ∂signLaw ρ = 0 := by
  rw [integral_signLaw]
  simp [signY, sgn]

theorem integral_signX_sq_law : ∫ e, signX e ^ 2 ∂signLaw ρ = 1 := by
  rw [integral_signLaw]
  simp only [signX, sgn_sq]
  ring

theorem integral_signY_sq_law : ∫ e, signY e ^ 2 ∂signLaw ρ = 1 := by
  rw [integral_signLaw]
  simp only [signY, sgn_sq]
  ring

 
theorem integral_residual_sq_law (β : ℝ) :
    ∫ e, (β * (signX e - ρ * signY e)) ^ 2 ∂signLaw ρ = β ^ 2 * (1 - ρ ^ 2) := by
  rw [integral_signLaw]
  simp only [signX, signY, sgn]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  ring

 
theorem integral_sgn_eq (p : Measure (Bool × Bool)) [IsProbabilityMeasure p]
    (φ : Bool × Bool → Bool) :
    ∫ e, sgn (φ e) ∂p = 2 * p.real {e | φ e = true} - 1 := by
  have hA : MeasurableSet {e : Bool × Bool | φ e = true} := .of_discrete
  have h (e : Bool × Bool) :
      sgn (φ e) = 2 * {e : Bool × Bool | φ e = true}.indicator 1 e - 1 := by
    by_cases he : φ e = true
    · simp [sgn, he]
      norm_num
    · simp [sgn, he]
  simp_rw [h]
  rw [integral_sub (.of_finite) (integrable_const _), integral_const_mul,
    integral_indicator_one hA, integral_const, probReal_univ, one_smul]

variable {E : Type*} [MeasurableSpace E]



theorem stick_real_law {s : ℝ} (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q]
    {A A' : Set E} (hA : MeasurableSet A) (hA' : MeasurableSet A') (h : q.real A = q.real A') :
    (stickLaw s hs q).map (fun p : ProbabilityMeasure E ↦ (p : Measure E).real A) =
      (stickLaw s hs q).map (fun p : ProbabilityMeasure E ↦ (p : Measure E).real A') := by
  have h₁ := stickLaw_beta hs q A hA
  have h₂ := stickLaw_beta hs q A' hA'
  simp only [evaluation_apply] at h₁ h₂
  rw [h₁, h₂, h]

 
theorem signLaw_real_cells :
    (signLaw ρ).real {e | e.1 = true} = (signLaw ρ).real {e | e.2 = true} := by
  rw [← integral_indicator_one .of_discrete, ← integral_indicator_one .of_discrete,
    integral_signLaw, integral_signLaw]
  simp



theorem stick_signX_law {s : ℝ} (hs : 0 < s) :
    (stickLaw s hs (signLaw ρ)).map
        (fun p : ProbabilityMeasure (Bool × Bool) ↦ ∫ e, signX e ∂(p : Measure (Bool × Bool))) =
      (stickLaw s hs (signLaw ρ)).map
        (fun p : ProbabilityMeasure (Bool × Bool) ↦ ∫ e, signY e ∂(p : Measure (Bool × Bool))) := by
  have hm (A : Set (Bool × Bool)) : Measurable
      fun p : ProbabilityMeasure (Bool × Bool) ↦ (p : Measure (Bool × Bool)).real A :=
    ((evaluation (Bool × Bool)).measurable_coe .of_discrete).ennreal_toReal
  have ha : Measurable fun t : ℝ ↦ 2 * t - 1 := by fun_prop
  have hx : (fun p : ProbabilityMeasure (Bool × Bool) ↦
      ∫ e, signX e ∂(p : Measure (Bool × Bool))) = (fun t : ℝ ↦ 2 * t - 1) ∘
        fun p : ProbabilityMeasure (Bool × Bool) ↦
          (p : Measure (Bool × Bool)).real {e | e.1 = true} :=
    funext fun p ↦ integral_sgn_eq (p : Measure (Bool × Bool)) Prod.fst
  have hy : (fun p : ProbabilityMeasure (Bool × Bool) ↦
      ∫ e, signY e ∂(p : Measure (Bool × Bool))) = (fun t : ℝ ↦ 2 * t - 1) ∘
        fun p : ProbabilityMeasure (Bool × Bool) ↦
          (p : Measure (Bool × Bool)).real {e | e.2 = true} :=
    funext fun p ↦ integral_sgn_eq (p : Measure (Bool × Bool)) Prod.snd
  rw [hx, hy, ← Measure.map_map ha (hm _), ← Measure.map_map ha (hm _),
    stick_real_law hs (signLaw ρ) .of_discrete .of_discrete (signLaw_real_cells ρ)]

variable {a : ℝ}



noncomputable def signRule (ha : 0 < a) (n : ℕ) : HarmonicRule (Bool × Bool) a :=
  delayedCell ha (isCellKernel_sign ρ) n

 
theorem signRule_opinion (ha : 0 < a) (n : ℕ) (x : Fin n → Bool × Bool) :
    (signRule ρ ha n).opinion n x = signLaw ρ :=
  delayedCell_opinion ha (isCellKernel_sign ρ) n x

 
theorem signRule_continues (ha : 0 < a) (n : ℕ) :
    ContinuesWith (signRule ρ ha n) n (signKernel ρ) :=
  delayedCell_futureSmoothing ha (isCellKernel_sign ρ) n

end CovarianceLoss.TransportRegion

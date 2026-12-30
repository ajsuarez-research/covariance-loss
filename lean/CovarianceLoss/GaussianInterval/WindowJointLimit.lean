import CovarianceLoss.GaussianInterval.BaselineBootstrap
import CovarianceLoss.GaussianInterval.WindowMean
import CovarianceLoss.GaussianInterval.WindowWeights
import Mathlib.Probability.Distributions.Gaussian.Multivariate













namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.Interior
open HarmonicRule (cellCount)
open scoped ENNReal NNReal Topology RealInnerProductSpace

universe u

section Gaussian

variable {k : ℕ} {p : Fin k → ℝ}

 
def cellCovariance (p : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal p - Matrix.vecMulVec p p

theorem dotProduct_cellCovariance_mulVec (p v : Fin k → ℝ) :
    dotProduct v ((cellCovariance p).mulVec v) = cellForm p v := by
  rw [cellCovariance, Matrix.sub_mulVec, dotProduct_sub, Matrix.vecMulVec_mulVec, cellForm]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_diagonal]
    ring
  · simp only [dotProduct, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

theorem cellForm_nonneg (h0 : ∀ j, 0 ≤ p j) (h1 : ∑ j, p j = 1) (v : Fin k → ℝ) :
    0 ≤ cellForm p v := by
  set s : ℝ := ∑ j, p j * v j with hs
  have h2 : cellForm p v = ∑ j, p j * (v j - s) ^ 2 := by
    have h3 (j : Fin k) : p j * (v j - s) ^ 2 =
        p j * v j ^ 2 - 2 * s * (p j * v j) + s ^ 2 * p j := by ring
    simp only [h3]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1,
      ← hs, cellForm, ← hs]
    ring
  rw [h2]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (h0 j) (sq_nonneg _)

theorem posSemidef_cellCovariance (h0 : ∀ j, 0 ≤ p j) (h1 : ∑ j, p j = 1) :
    (cellCovariance p).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext i j
    simp only [cellCovariance, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.diagonal_apply,
      Matrix.vecMulVec_apply, star_trivial]
    by_cases hij : i = j
    · rw [hij]
    · rw [ite_eq_right hij, ite_eq_right fun h => hij h.symm, mul_comm]
  · rw [star_trivial, dotProduct_cellCovariance_mulVec]
    exact cellForm_nonneg h0 h1 v

theorem charFun_cellGaussian (h0 : ∀ j, 0 ≤ p j) (h1 : ∑ j, p j = 1) {κ : ℝ} (hκ : 0 ≤ κ)
    (t : EuclideanSpace ℝ (Fin k)) :
    charFun (multivariateGaussian 0 (κ • cellCovariance p)) t =
      (Real.exp (-(κ / 2 * cellForm p t)) : ℂ) := by
  rw [charFun_multivariateGaussian ((posSemidef_cellCovariance h0 h1).smul hκ), inner_zero_right,
    Matrix.smul_mulVec, dotProduct_smul, dotProduct_cellCovariance_mulVec]
  push_cast
  congr 1
  simp only [zero_mul, smul_eq_mul]
  push_cast
  ring

end Gaussian

section Stack

variable {k : ℕ}

 
noncomputable def stack (U : Fin 3 → Fin k → ℝ) : EuclideanSpace ℝ (Fin 3 × Fin k) :=
  WithLp.toLp 2 fun q => U q.1 q.2

theorem inner_stack (U : Fin 3 → Fin k → ℝ) (t : EuclideanSpace ℝ (Fin 3 × Fin k)) :
    ⟪stack U, t⟫ = ∑ o, ∑ j, U o j * t (o, j) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [stack, RCLike.inner_apply, RCLike.conj_to_real]
  ring

theorem continuous_stack : Continuous fun G : Fin 3 → EuclideanSpace ℝ (Fin k) =>
    stack fun o j => G o j := by
  unfold stack
  fun_prop

 
theorem charFun_map_stack (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν]
    (t : EuclideanSpace ℝ (Fin 3 × Fin k)) :
    charFun ((Measure.pi fun _ : Fin 3 => ν).map fun G => stack fun o j => G o j) t =
      ∏ o, charFun ν (WithLp.toLp 2 fun j => t (o, j)) := by
  have h1 (G : Fin 3 → EuclideanSpace ℝ (Fin k)) :
      Complex.exp ((⟪stack fun o j => G o j, t⟫ : ℝ) * Complex.I) =
        ∏ o, Complex.exp ((⟪G o, WithLp.toLp 2 fun j => t (o, j)⟫ : ℝ) * Complex.I) := by
    have h2 : ⟪stack fun o j => G o j, t⟫ = ∑ o, ⟪G o, WithLp.toLp 2 fun j => t (o, j)⟫ := by
      rw [inner_stack]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [RCLike.inner_apply, RCLike.conj_to_real]
      ring
    rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, h2]
  rw [charFun_apply, integral_map continuous_stack.measurable.aemeasurable (by fun_prop)]
  simp only [h1, charFun_apply]
  exact integral_fintype_prod_eq_prod (fun o (x : EuclideanSpace ℝ (Fin k)) =>
    Complex.exp ((⟪x, WithLp.toLp 2 fun j => t (o, j)⟫ : ℝ) * Complex.I))

end Stack

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (Q₀ : Measure E) {J : ℕ}

 
noncomputable def cellOpinion (a : ℝ) (c : E → Fin (J + 1)) {n : ℕ} (x : Fin n → E)
    (j : Fin (J + 1)) : ℝ :=
  (a * Q₀.real (c ⁻¹' {j}) + cellCount c x j) / (a + n)



noncomputable def cellErrors (a : ℝ) (P : Measure E) (c : E → Fin (J + 1)) (n : ℕ)
    (p : (Fin n → E) × ProbabilityMeasure E × (ℕ → E)) : Fin 3 → Fin (J + 1) → ℝ :=
  ![fun j => √n * ((cellCount c p.1 j : ℝ) / n - P.real (c ⁻¹' {j})),
    fun j => √n * (cellVector c p.2.1 j - cellOpinion Q₀ a c p.1 j),
    fun j => √n * ((cellCount c (samplePrefix n p.2.2) j : ℝ) / n - cellVector c p.2.1 j)]

 
theorem window_eq_add_cellErrors (P : Measure E) (c : E → Fin (J + 1)) (n : ℕ)
    (p : (Fin n → E) × ProbabilityMeasure E × (ℕ → E)) (j : Fin (J + 1)) :
    √n * ((cellCount c (samplePrefix n p.2.2) j : ℝ) / n - P.real (c ⁻¹' {j})) =
      cellErrors Q₀ a P c n p 0 j + cellErrors Q₀ a P c n p 1 j + cellErrors Q₀ a P c n p 2 j +
        √n * (cellOpinion Q₀ a c p.1 j - (cellCount c p.1 j : ℝ) / n) := by
  simp only [cellErrors, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

variable {c : E → Fin (J + 1)}

omit Q₀ in
theorem samplingError_comp_cell (m : Measure E) [IsProbabilityMeasure m] (hc : Measurable c)
    (v : Fin (J + 1) → ℝ) {n : ℕ} (x : Fin n → E) : samplingError m (fun y => v (c y)) x =
      ∑ j, √n * ((cellCount c x j : ℝ) / n - m.real (c ⁻¹' {j})) * v j := by
  rw [samplingError, empMean, integral_comp_cell m hc v, sum_comp_eq_sum_cellCount x c v,
    Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

omit [MeasurableSpace E] Q₀ in
theorem abs_comp_cell_le (c : E → Fin (J + 1)) (v : Fin (J + 1) → ℝ) (y : E) :
    |v (c y)| ≤ ∑ j, |v j| :=
  Finset.single_le_sum (f := fun j => |v j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (c y))

omit Q₀ in
theorem measurable_comp_cell (hc : Measurable c) (v : Fin (J + 1) → ℝ) :
    Measurable fun y => v (c y) := (measurable_of_finite v).comp hc

variable [StandardBorelSpace E] [Nonempty E] [IsProbabilityMeasure Q₀] (ha : 0 < a)

omit [StandardBorelSpace E] [Nonempty E] in
theorem latentError_comp_cell [MeasurableSingletonClass E] (hc : Measurable c)
    (v : Fin (J + 1) → ℝ) {n : ℕ} (x : Fin n → E) (m : ProbabilityMeasure E) :
    (polyaRule Q₀ ha).latentError (fun y => v (c y)) x m =
      ∑ j, √n * (cellVector c m j - cellOpinion Q₀ a c x j) * v j := by
  have hm := measurable_comp_cell hc v
  have h1 : ∫ y, v (c y) ∂((polyaRule Q₀ ha).opinion n x) =
      ∑ j, cellOpinion Q₀ a c x j * v j := by
    rw [integral_polyaRule_opinion Q₀ ha hm.stronglyMeasurable
      (integrable_of_abs_le hm (abs_comp_cell_le c v)) n x, integral_comp_cell Q₀ hc v,
      sum_comp_eq_sum_cellCount x c v, smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cellOpinion]
    ring
  rw [latentError, h1, integral_comp_cell (m : Measure E) hc v, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cellVector, cell]
  ring

variable {P : Measure E} [IsProbabilityMeasure P]

omit [StandardBorelSpace E] [Nonempty E] [IsProbabilityMeasure P] in
theorem measurable_firstTwoErrors [MeasurableSingletonClass E] (hc : Measurable c)
    (u v : Fin (J + 1) → ℝ) (n : ℕ) :
    Measurable fun p : (Fin n → E) × ProbabilityMeasure E × (ℕ → E) =>
      samplingError P (fun y => u (c y)) p.1 +
        (polyaRule Q₀ ha).latentError (fun y => v (c y)) p.1 p.2.1 := by
  have h1 : Measurable fun p : (Fin n → E) × ProbabilityMeasure E × (ℕ → E) =>
      samplingError P (fun y => u (c y)) p.1 :=
    (measurable_samplingError P (measurable_comp_cell hc u) n).comp measurable_fst
  have h2 : Measurable fun p : (Fin n → E) × ProbabilityMeasure E × (ℕ → E) =>
      (polyaRule Q₀ ha).latentError (fun y => v (c y)) p.1 p.2.1 :=
    Measurable.comp (g := fun q : (Fin n → E) × ProbabilityMeasure E =>
      (polyaRule Q₀ ha).latentError (fun y => v (c y)) q.1 q.2)
        (f := fun p : (Fin n → E) × ProbabilityMeasure E × (ℕ → E) => (p.1, p.2.1))
          (measurable_latentError (polyaRule Q₀ ha) (measurable_comp_cell hc v) n)
            (measurable_fst.prodMk measurable_snd.fst)
  exact h1.add h2

theorem stronglyMeasurable_multinomialCharFun (hc : Measurable c) (w : Fin (J + 1) → ℝ) (n : ℕ) :
    StronglyMeasurable fun m : ProbabilityMeasure E => multinomialCharFun n (cellVector c m) w := by
  have h1 := stronglyMeasurable_window_charFun (measurable_comp_cell hc w) n
  simp only [integral_window_eq_multinomialCharFun hc] at h1
  exact h1

theorem norm_multinomialCharFun_le (hc : Measurable c) (w : Fin (J + 1) → ℝ) (n : ℕ)
    (m : ProbabilityMeasure E) : ‖multinomialCharFun n (cellVector c m) w‖ ≤ 1 := by
  rw [← integral_window_eq_multinomialCharFun hc]
  exact norm_window_charFun_le n m



theorem integral_joint_cells_eq (hc : Measurable c) (u v w : Fin (J + 1) → ℝ) (n : ℕ) :
    ∫ p, Complex.exp ((samplingError P (fun y => u (c y)) p.1 +
      (polyaRule Q₀ ha).latentError (fun y => v (c y)) p.1 p.2.1 +
        samplingError (p.2.1 : Measure E) (fun y => w (c y)) (samplePrefix n p.2.2) : ℝ) *
          Complex.I) ∂(latentLaw Q₀ ha P n) =
      ∫ p, Complex.exp ((samplingError P (fun y => u (c y)) p.1 +
        (polyaRule Q₀ ha).latentError (fun y => v (c y)) p.1 p.2.1 : ℝ) * Complex.I) *
          multinomialCharFun n (cellVector c p.2.1) w ∂(latentLaw Q₀ ha P n) := by
  have hX := measurable_firstTwoErrors Q₀ ha (P := P) hc u v n
  have hY : Measurable fun p : (Fin n → E) × ProbabilityMeasure E × (ℕ → E) =>
      samplingError (p.2.1 : Measure E) (fun y => w (c y)) (samplePrefix n p.2.2) :=
    (measurable_windowError (measurable_comp_cell hc w) n).comp measurable_snd
  have hG1 : StronglyMeasurable fun p : (Fin n → E) × ProbabilityMeasure E × (ℕ → E) =>
      Complex.exp ((samplingError P (fun y => u (c y)) p.1 +
        (polyaRule Q₀ ha).latentError (fun y => v (c y)) p.1 p.2.1 +
          samplingError (p.2.1 : Measure E) (fun y => w (c y)) (samplePrefix n p.2.2) : ℝ) *
            Complex.I) :=
    (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
      (hX.add hY)).mul_const Complex.I)).stronglyMeasurable
  have hG2 : StronglyMeasurable fun p : (Fin n → E) × ProbabilityMeasure E × (ℕ → E) =>
      Complex.exp ((samplingError P (fun y => u (c y)) p.1 +
        (polyaRule Q₀ ha).latentError (fun y => v (c y)) p.1 p.2.1 : ℝ) * Complex.I) *
          multinomialCharFun n (cellVector c p.2.1) w :=
    (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
      hX).mul_const Complex.I)).stronglyMeasurable.mul
        ((stronglyMeasurable_multinomialCharFun hc w n).comp_measurable measurable_snd.fst)
  rw [integral_latentLaw Q₀ ha P n hG1 (C := 1) fun p => by rw [Complex.norm_exp_ofReal_mul_I],
    integral_latentLaw Q₀ ha P n hG2 (C := 1) fun p => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact norm_multinomialCharFun_le hc w n p.2.1]
  refine integral_congr_ae (ae_of_all _ fun ω => integral_congr_ae (ae_of_all _ fun m => ?_))
  simp only
  rw [integral_const, probReal_univ, one_smul, ← integral_window_eq_multinomialCharFun hc,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

 
theorem tendsto_firstTwo_charFun (hc : Measurable c) (u v : Fin (J + 1) → ℝ) :
    Tendsto (fun n : ℕ => ∫ p, Complex.exp ((samplingError P (fun y => u (c y)) p.1 +
      (polyaRule Q₀ ha).latentError (fun y => v (c y)) p.1 p.2.1 : ℝ) * Complex.I)
        ∂(latentLaw Q₀ ha P n)) atTop
      (𝓝 ((Real.exp (-(1 / 2 * cellForm (fun j => P.real (c ⁻¹' {j})) u)) : ℂ) *
        (Real.exp (-(1 / 2 * cellForm (fun j => P.real (c ⁻¹' {j})) v)) : ℂ))) := by
  have h4 := tendsto_joint_charFun Q₀ ha (P := P) (measurable_comp_cell hc u)
    (abs_comp_cell_le c u) (measurable_comp_cell hc v) (abs_comp_cell_le c v) (h := fun _ => 0)
      measurable_const (B := 0) fun _ => by rw [abs_zero]
  have h5 (m : Measure E) (n : ℕ) (x : Fin n → E) : samplingError m (fun _ => (0 : ℝ)) x = 0 := by
    simp [samplingError, empMean]
  have h6 : Var[fun _ : E => (0 : ℝ); P] = 0 := variance_zero P
  simp only [h5, add_zero, h6, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, mul_one,
    variance_comp_cell P hc] at h4
  exact h4

 
theorem tendsto_integral_norm_multinomialCharFun (hc : Measurable c) (w : Fin (J + 1) → ℝ) :
    Tendsto (fun n : ℕ => ∫ p, ‖multinomialCharFun n (cellVector c p.2.1) w -
      (Real.exp (-(1 / 2 * cellForm (fun j => P.real (c ⁻¹' {j})) w)) : ℂ)‖
        ∂(latentLaw Q₀ ha P n)) atTop (𝓝 0) := by
  set c₃ : ℂ := (Real.exp (-(1 / 2 * cellForm (fun j => P.real (c ⁻¹' {j})) w)) : ℂ) with hc3
  have h1 := tendsto_integral_abs_of_tendsto_measure (μ := fun n => latentLaw Q₀ ha P n)
    (X := fun n p => ‖multinomialCharFun n (cellVector c p.2.1) w - c₃‖) (C := 1 + ‖c₃‖)
    (fun n => (((stronglyMeasurable_multinomialCharFun hc w n).comp_measurable
      measurable_snd.fst).sub stronglyMeasurable_const).norm.aestronglyMeasurable)
    (fun n => ae_of_all _ fun p => by
      rw [abs_norm]
      exact (norm_sub_le _ _).trans (add_le_add (norm_multinomialCharFun_le hc w n p.2.1) le_rfl))
    fun ε hε => by
      simp only [abs_norm]
      exact tendsto_measure_multinomialCharFun Q₀ ha hc w hε
  simp only [abs_norm] at h1
  exact h1




theorem tendsto_joint_cells_charFun (hc : Measurable c) (u v w : Fin (J + 1) → ℝ) :
    Tendsto (fun n : ℕ => ∫ p, Complex.exp ((samplingError P (fun y => u (c y)) p.1 +
      (polyaRule Q₀ ha).latentError (fun y => v (c y)) p.1 p.2.1 +
        samplingError (p.2.1 : Measure E) (fun y => w (c y)) (samplePrefix n p.2.2) : ℝ) *
          Complex.I) ∂(latentLaw Q₀ ha P n)) atTop
      (𝓝 ((Real.exp (-(1 / 2 * cellForm (fun j => P.real (c ⁻¹' {j})) u)) : ℂ) *
        (Real.exp (-(1 / 2 * cellForm (fun j => P.real (c ⁻¹' {j})) v)) : ℂ) *
          (Real.exp (-(1 / 2 * cellForm (fun j => P.real (c ⁻¹' {j})) w)) : ℂ))) := by
  simp only [integral_joint_cells_eq Q₀ ha hc u v w]
  set c₃ : ℂ := (Real.exp (-(1 / 2 * cellForm (fun j => P.real (c ⁻¹' {j})) w)) : ℂ) with hc3
  set A : ∀ n : ℕ, (Fin n → E) × ProbabilityMeasure E × (ℕ → E) → ℂ := fun n p =>
    Complex.exp ((samplingError P (fun y => u (c y)) p.1 +
      (polyaRule Q₀ ha).latentError (fun y => v (c y)) p.1 p.2.1 : ℝ) * Complex.I) with hAdef
  set Ψ : ∀ n : ℕ, (Fin n → E) × ProbabilityMeasure E × (ℕ → E) → ℂ := fun n p =>
    multinomialCharFun n (cellVector c p.2.1) w with hΨdef
  have hA (n : ℕ) : StronglyMeasurable (A n) :=
    (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
      (measurable_firstTwoErrors Q₀ ha (P := P) hc u v n)).mul_const Complex.I)).stronglyMeasurable
  have hA1 (n : ℕ) (p) : ‖A n p‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hΨ (n : ℕ) : StronglyMeasurable (Ψ n) :=
    (stronglyMeasurable_multinomialCharFun hc w n).comp_measurable measurable_snd.fst
  have hΨ1 (n : ℕ) (p) : ‖Ψ n p‖ ≤ 1 := norm_multinomialCharFun_le hc w n _
  have h2 : Tendsto (fun n : ℕ => ∫ p, ‖Ψ n p - c₃‖ ∂(latentLaw Q₀ ha P n)) atTop (𝓝 0) :=
    tendsto_integral_norm_multinomialCharFun Q₀ ha hc w
  have h3 := tendsto_firstTwo_charFun Q₀ ha (P := P) hc u v
  have h7 : Tendsto (fun n : ℕ => ∫ p, A n p * (Ψ n p - c₃) ∂(latentLaw Q₀ ha P n)) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) h2
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp only [norm_mul, hA1, one_mul]
  have h8 := h7.add (h3.mul_const c₃)
  rw [zero_add] at h8
  refine h8.congr fun n => ?_
  have hi1 : Integrable (A n) (latentLaw Q₀ ha P n) :=
    Integrable.of_bound (hA n).aestronglyMeasurable 1 (ae_of_all _ fun p => (hA1 n p).le)
  have hi2 : Integrable (fun p => A n p * (Ψ n p - c₃)) (latentLaw Q₀ ha P n) := by
    refine Integrable.of_bound
      ((hA n).mul ((hΨ n).sub stronglyMeasurable_const)).aestronglyMeasurable (1 + ‖c₃‖)
      (ae_of_all _ fun p => ?_)
    rw [norm_mul, hA1, one_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hΨ1 n p) le_rfl)
  rw [← integral_mul_const, ← integral_add hi2 (hi1.mul_const c₃)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only
  ring

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem inner_stack_cellErrors [MeasurableSingletonClass E] (hc : Measurable c) (n : ℕ)
    (p : (Fin n → E) × ProbabilityMeasure E × (ℕ → E))
    (t : EuclideanSpace ℝ (Fin 3 × Fin (J + 1))) : ⟪stack (cellErrors Q₀ a P c n p), t⟫ =
      samplingError P (fun y => t (0, c y)) p.1 +
        (polyaRule Q₀ ha).latentError (fun y => t (1, c y)) p.1 p.2.1 +
          samplingError (p.2.1 : Measure E) (fun y => t (2, c y)) (samplePrefix n p.2.2) := by
  rw [inner_stack, Fin.sum_univ_three, samplingError_comp_cell P hc fun j => t (0, j),
    latentError_comp_cell Q₀ ha hc fun j => t (1, j),
    samplingError_comp_cell (p.2.1 : Measure E) hc fun j => t (2, j)]
  rfl

omit [StandardBorelSpace E] [Nonempty E] [IsProbabilityMeasure Q₀] [IsProbabilityMeasure P] in
theorem measurable_stack_cellErrors (hc : Measurable c) (n : ℕ) :
    Measurable fun p : (Fin n → E) × ProbabilityMeasure E × (ℕ → E) =>
      stack (cellErrors Q₀ a P c n p) := by
  have hx : Measurable fun x : Fin n → E => fun j => (cellCount c x j : ℝ) := by
    have h1 : Measurable fun x : Fin n → E => fun i : Fin n => c (x i) :=
      Measurable.of_eval fun i => hc.comp (measurable_pi_apply i)
    exact (measurable_of_finite fun z : Fin n → Fin (J + 1) =>
      fun j => (cellCount id z j : ℝ)).comp h1
  have h1 (j : Fin (J + 1)) : Measurable fun p : (Fin n → E) × ProbabilityMeasure E × (ℕ → E) =>
      (cellCount c p.1 j : ℝ) :=
    ((measurable_pi_apply j).comp hx).comp measurable_fst
  have h2 (j : Fin (J + 1)) : Measurable fun p : (Fin n → E) × ProbabilityMeasure E × (ℕ → E) =>
      (cellCount c (samplePrefix n p.2.2) j : ℝ) :=
    ((measurable_pi_apply j).comp hx).comp ((measurable_samplePrefix n).comp measurable_snd.snd)
  have h3 (j : Fin (J + 1)) : Measurable fun p : (Fin n → E) × ProbabilityMeasure E × (ℕ → E) =>
      cellVector c p.2.1 j :=
    ((measurable_pi_apply j).comp (measurable_cellVector hc)).comp measurable_snd.fst
  refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun q => ?_)
  obtain ⟨o, j⟩ := q
  have h4 := h1 j
  have h5 := h2 j
  have h6 := h3 j
  fin_cases o
  · exact ((h4.div_const _).sub_const _).const_mul _
  · exact (h6.sub (((h4.const_add _).div_const _))).const_mul _
  · exact ((h5.div_const _).sub h6).const_mul _



theorem tendstoInDistribution_cellErrors (hc : Measurable c) :
    TendstoInDistribution (fun n (p : (Fin n → E) × ProbabilityMeasure E × (ℕ → E)) =>
        stack (cellErrors Q₀ a P c n p)) atTop
      (fun G : Fin 3 → EuclideanSpace ℝ (Fin (J + 1)) => stack fun o j => G o j)
      (fun n => latentLaw Q₀ ha P n)
      (Measure.pi fun _ : Fin 3 =>
        multivariateGaussian 0 (cellCovariance fun j => P.real (c ⁻¹' {j}))) := by
  have h0 (j : Fin (J + 1)) : 0 ≤ P.real (c ⁻¹' {j}) := measureReal_nonneg
  have h1 : ∑ j, P.real (c ⁻¹' {j}) = 1 := by
    have h2 := integral_comp_cell P hc fun _ => (1 : ℝ)
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h2
    exact h2.symm
  have hg (t : EuclideanSpace ℝ (Fin (J + 1))) :
      charFun (multivariateGaussian 0 (cellCovariance fun j => P.real (c ⁻¹' {j}))) t =
        (Real.exp (-(1 / 2 * cellForm (fun j => P.real (c ⁻¹' {j})) t)) : ℂ) := by
    have h3 := charFun_cellGaussian h0 h1 zero_le_one t
    rwa [one_smul] at h3
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n => (measurable_stack_cellErrors Q₀ hc n).aemeasurable)
    continuous_stack.measurable.aemeasurable fun t => ?_
  rw [charFun_map_stack, Fin.prod_univ_three, hg, hg, hg]
  refine (tendsto_joint_cells_charFun Q₀ ha (P := P) hc (fun j => t (0, j)) (fun j => t (1, j))
    fun j => t (2, j)).congr fun n => ?_
  rw [charFun_apply, integral_map (measurable_stack_cellErrors Q₀ hc n).aemeasurable (by fun_prop)]
  simp only [inner_stack_cellErrors Q₀ ha hc]

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem sqrt_sum_sq_cellOpinion_sub_le (hc : Measurable c) (ha : 0 < a) {n : ℕ} (hn : 0 < n)
    (x : Fin n → E) :
    √n * √(∑ j, (cellOpinion Q₀ a c x j - (cellCount c x j : ℝ) / n) ^ 2) ≤
      √2 * a * √n / (a + n) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have han : 0 < a + n := by positivity
  set q : Fin (J + 1) → ℝ := fun j => Q₀.real (c ⁻¹' {j}) with hq
  set r : Fin (J + 1) → ℝ := fun j => (cellCount c x j : ℝ) / n with hr
  have hq0 (j : Fin (J + 1)) : 0 ≤ q j := measureReal_nonneg
  have hr0 (j : Fin (J + 1)) : 0 ≤ r j := div_nonneg (Nat.cast_nonneg _) hn'.le
  have hq1 : ∑ j, q j = 1 := by
    have h2 := integral_comp_cell Q₀ hc fun _ => (1 : ℝ)
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h2
    exact h2.symm
  have hr1 : ∑ j, r j = 1 := by
    have h2 := sum_comp_eq_sum_cellCount x c fun _ => (1 : ℝ)
    simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    rw [hr, ← Finset.sum_div, ← h2, div_self hn'.ne']
  have h1 (j : Fin (J + 1)) : cellOpinion Q₀ a c x j - (cellCount c x j : ℝ) / n =
      a / (a + n) * (q j - r j) := by
    rw [cellOpinion, hq, hr]
    field_simp
    ring
  have h2 (v : Fin (J + 1) → ℝ) (h0 : ∀ j, 0 ≤ v j) (h3 : ∑ j, v j = 1) : ∑ j, v j ^ 2 ≤ 1 := by
    rw [← h3]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [sq]
    refine mul_le_of_le_one_left (h0 j) ?_
    rw [← h3]
    exact Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ j)
  have h4 : ∑ j, (q j - r j) ^ 2 ≤ 2 := by
    have h5 (j : Fin (J + 1)) : (q j - r j) ^ 2 ≤ q j ^ 2 + r j ^ 2 := by
      nlinarith [mul_nonneg (hq0 j) (hr0 j)]
    refine (Finset.sum_le_sum fun j _ => h5 j).trans ?_
    rw [Finset.sum_add_distrib]
    linarith [h2 q hq0 hq1, h2 r hr0 hr1]
  simp only [h1, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  calc √n * (a / (a + n) * √(∑ j, (q j - r j) ^ 2)) ≤ √n * (a / (a + n) * √2) := by
        gcongr
    _ = √2 * a * √n / (a + n) := by ring

 
theorem tendstoInDistribution_windowFrequencies (hc : Measurable c) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) => (WithLp.toLp 2 fun j =>
        √n * ((cellCount c (nextBlock n ω) j : ℝ) / n - P.real (c ⁻¹' {j})) :
          EuclideanSpace ℝ (Fin (J + 1)))) atTop id
      (fun n => hybridLaw (polyaRule Q₀ ha) P n)
      (multivariateGaussian 0 ((3 : ℝ) • cellCovariance fun j => P.real (c ⁻¹' {j}))) := by
  have h0 (j : Fin (J + 1)) : 0 ≤ P.real (c ⁻¹' {j}) := measureReal_nonneg
  have h1 : ∑ j, P.real (c ⁻¹' {j}) = 1 := by
    have h2 := integral_comp_cell P hc fun _ => (1 : ℝ)
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h2
    exact h2.symm
  have hm (n : ℕ) : Measurable fun ω : ℕ → E => (WithLp.toLp 2 fun j =>
      √n * ((cellCount c (nextBlock n ω) j : ℝ) / n - P.real (c ⁻¹' {j})) :
        EuclideanSpace ℝ (Fin (J + 1))) := by
    have h2 : Measurable fun ω : ℕ → E => fun i : Fin n => c (nextBlock n ω i) :=
      Measurable.of_eval fun i => hc.comp ((measurable_pi_apply i).comp (measurable_nextBlock n))
    exact (measurable_of_finite fun z : Fin n → Fin (J + 1) => (WithLp.toLp 2 fun j =>
      √n * ((cellCount id z j : ℝ) / n - P.real (c ⁻¹' {j})) :
        EuclideanSpace ℝ (Fin (J + 1)))).comp h2
  refine TendstoInDistribution.of_tendsto_charFun (fun n => (hm n).aemeasurable) aemeasurable_id
    fun t => ?_
  rw [Measure.map_id, charFun_cellGaussian h0 h1 (by norm_num) t]
  set f : E → ℝ := fun y => t (c y) with hf
  have hfm : Measurable f := measurable_comp_cell hc t
  have hfb : ∀ y, |f y| ≤ ∑ j, |t j| := abs_comp_cell_le c t
  have h3 := (squeeze_zero_norm (norm_block_charFun_sub_le Q₀ ha (P := P) hfm hfb)
    (tendsto_const_mul_sqrt_div ha (2 * a * ∑ j, |t j|))).add
      (tendsto_joint_cells_charFun Q₀ ha (P := P) hc t t t)
  have hexp : (Real.exp (-(1 / 2 * cellForm (fun j => P.real (c ⁻¹' {j})) t)) : ℂ) *
      (Real.exp (-(1 / 2 * cellForm (fun j => P.real (c ⁻¹' {j})) t)) : ℂ) *
        (Real.exp (-(1 / 2 * cellForm (fun j => P.real (c ⁻¹' {j})) t)) : ℂ) =
          (Real.exp (-(3 / 2 * cellForm (fun j => P.real (c ⁻¹' {j})) t)) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  rw [zero_add, hexp] at h3
  refine h3.congr fun n => ?_
  rw [sub_add_cancel, ← integral_block_hybridLaw Q₀ ha hfm n, charFun_apply,
    integral_map (hm n).aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have h4 : ⟪(WithLp.toLp 2 fun j => √n * ((cellCount c (nextBlock n ω) j : ℝ) / n -
      P.real (c ⁻¹' {j})) : EuclideanSpace ℝ (Fin (J + 1))), t⟫ =
        samplingError P f (nextBlock n ω) := by
    rw [samplingError_comp_cell P hc t, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [RCLike.inner_apply, RCLike.conj_to_real]
    ring
  simp only [h4]

end HarmonicRule

end CovarianceLoss.GaussianInterval

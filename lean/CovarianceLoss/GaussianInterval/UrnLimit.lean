import CovarianceLoss.GaussianInterval.UrnMoments
import CovarianceLoss.StickMarginals














namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath
open scoped ENNReal NNReal Topology

universe u v

theorem integral_pow_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    ∫ x, x ^ n ∂(betaMeasure a b) =
      (ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (a + b) := by
  have := isProbabilityMeasureBeta ha hb
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Dirichlet.beta_moment_step ha hb n
    have h1 : 0 < (ascPochhammer ℝ n).eval (a + b) := ascPochhammer_pos _ _ (by positivity)
    have h2 : 0 < a + b + n := by positivity
    rw [ih] at h
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, eq_div_iff (by positivity)]
    calc (∫ x, x ^ (n + 1) ∂(betaMeasure a b)) * ((ascPochhammer ℝ n).eval (a + b) * (a + b + n))
        = ((a + b + n) * ∫ x, x ^ (n + 1) ∂(betaMeasure a b)) *
            (ascPochhammer ℝ n).eval (a + b) := by ring
      _ = (ascPochhammer ℝ n).eval a * (a + n) := by
        rw [h]
        field_simp

section Steps

variable {H E : Type u} [MeasurableSpace H] [MeasurableSpace E] {J : Type v} [Fintype J]
  {q : (k : ℕ) → Kernel (History H E k) E} [∀ k, IsMarkovKernel (q k)]
  {r : (k : ℕ) → Kernel (History H E k × E) E} [∀ k, IsMarkovKernel (r k)] {s : ℝ}
  [MeasurableSpace J] [MeasurableSingletonClass J] {c : E → J}
  [StandardBorelSpace E] [Nonempty E]

 
theorem map_pathTerminal_cell (hq : HarmonicSteps q r s) (hs : 0 < s) (hc : Measurable c)
    (hr : KeepsCells r c) (h : H) (j : J) (h0 : 0 < (q 0 (start h)).real (c ⁻¹' {j}))
    (h1 : (q 0 (start h)).real (c ⁻¹' {j}) < 1) :
    (continuation q h).map (pathTerminal q ((c ⁻¹' {j}).indicator 1) h) =
      betaMeasure (s * (q 0 (start h)).real (c ⁻¹' {j}))
        (s * (1 - (q 0 (start h)).real (c ⁻¹' {j}))) := by
  classical
  set A : Set E := c ⁻¹' {j} with hA
  set p₀ : ℝ := (q 0 (start h)).real A with hp₀
  have ha : 0 < s * p₀ := mul_pos hs h0
  have hb : 0 < s * (1 - p₀) := mul_pos hs (sub_pos.2 h1)
  have hAm : MeasurableSet A := hc (measurableSet_singleton j)
  have hm : Measurable (A.indicator (1 : E → ℝ)) := measurable_one.indicator hAm
  have hbound (y : E) : |A.indicator (1 : E → ℝ) y| ≤ 1 := by
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy, Pi.one_apply, abs_one]
    · rw [indicator_of_notMem hy, abs_zero]
      exact zero_le_one
  have hT : Measurable (pathTerminal q (A.indicator 1) h) := measurable_pathTerminal_right _ hm h
  have := isProbabilityMeasureBeta ha hb
  have hprob : IsProbabilityMeasure
      ((continuation q h).map (pathTerminal q (A.indicator 1) h)) := inferInstance
  refine Dirichlet.bounded_measure_ext (B := 1) ?_ ?_ fun n => ?_
  · rw [ae_map_iff hT.aemeasurable (measurableSet_le measurable_norm measurable_const)]
    filter_upwards [(hq.harmonicPath hs.le hm hbound h).terminal_bound
      (hq.ae_tendsto_pathTerminal hs.le hm hbound h)] with p hp
    exact hp
  · filter_upwards [Dirichlet.beta_open_interval _ _] with x hx
    rw [Real.norm_of_nonneg hx.1.le]
    exact hx.2.le
  · rw [integral_map hT.aemeasurable (by fun_prop), integral_pow_betaMeasure ha hb]
    have h2 := integral_prod_pathTerminal_pow hq hs hc hr h (Pi.single j n)
    have h3 (p : ℕ → E) : ∏ l, pathTerminal q ((c ⁻¹' {l}).indicator 1) h p ^
        (Pi.single j n : J → ℕ) l = pathTerminal q (A.indicator 1) h p ^ n := by
      rw [Finset.prod_eq_single j (fun l _ hl => by rw [Pi.single_eq_of_ne hl, pow_zero])
        (fun hj => absurd (Finset.mem_univ j) hj), Pi.single_eq_same]
    simp only [h3] at h2
    rw [h2, cellScore, Finset.prod_eq_single j
      (fun l _ hl => by rw [Pi.single_eq_of_ne hl, ascPochhammer_zero, Polynomial.eval_one])
      (fun hj => absurd (Finset.mem_univ j) hj), Pi.single_eq_same, Finset.sum_pi_single',
      ite_eq_left (Finset.mem_univ j), Nat.cast_zero, add_zero]
    congr 2
    ring

end Steps

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a) {J : Type v}

 
def Keeps (c : E → J) : Prop :=
  ∀ n (x : Fin n → E) (y : E), ∀ᵐ z ∂(R.smoothing n (x, y)), c z = c y

variable {R}

theorem Keeps.keepsCells {c : E → J} (hR : R.Keeps c) (n : ℕ) :
    KeepsCells (R.futureSmoothing n) c := fun k p => hR (n + k) _ p.2

variable [StandardBorelSpace E] [Nonempty E]



theorem terminalLaw_cell [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] {c : E → J}
    (hR : R.Keeps c) (ha : 0 < a) (hc : Measurable c) (n : ℕ) (x : Fin n → E) (j : J)
    (h0 : 0 < (R.opinion n x).real (c ⁻¹' {j})) (h1 : (R.opinion n x).real (c ⁻¹' {j}) < 1) :
    R.terminalLaw ((c ⁻¹' {j}).indicator 1) n x =
      betaMeasure ((a + n) * (R.opinion n x).real (c ⁻¹' {j}))
        ((a + n) * (1 - (R.opinion n x).real (c ⁻¹' {j}))) := by
  rw [← R.future_zero n x] at h0 h1 ⊢
  rw [terminalLaw_apply _ (measurable_one.indicator (hc (measurableSet_singleton j)))]
  exact map_pathTerminal_cell (R.harmonicSteps n) (by positivity) hc (hR.keepsCells n) x j h0 h1

variable (R)

 
theorem terminalLaw_affine (ha : 0 < a) {g : E → ℝ} {B : ℝ} (hg : Measurable g)
    (hB : ∀ x, |g x| ≤ B) (b d : ℝ) (n : ℕ) (x : Fin n → E) :
    R.terminalLaw (fun y => b + d * g y) n x =
      (R.terminalLaw g n x).map fun z => b + d * z := by
  have hf : Measurable fun y => b + d * g y := (hg.const_mul d).const_add b
  rw [terminalLaw_apply _ hf, terminalLaw_apply _ hg,
    Measure.map_map (by fun_prop) (measurable_pathTerminal_right _ hg x)]
  refine Measure.map_congr ?_
  filter_upwards [(R.harmonicSteps n).ae_tendsto_pathTerminal (by positivity) hg hB x] with p hp
  have h1 (k : ℕ) : pathMean (R.future n) (fun y => b + d * g y) x k p =
      b + d * pathMean (R.future n) g x k p := by
    have hi : Integrable g (R.future n k (withStart x k p)) := integrable_of_abs_le hg hB
    rw [pathMean, integral_add (integrable_const b) (hi.const_mul d), integral_const,
      probReal_univ, one_smul, integral_const_mul]
    rfl
  have h2 : Tendsto (fun k => pathMean (R.future n) (fun y => b + d * g y) x k p) atTop
      (𝓝 (b + d * pathTerminal (R.future n) g x p)) := by
    simp only [h1]
    exact (hp.const_mul d).const_add b
  exact h2.limsup_eq

end HarmonicRule

end CovarianceLoss.GaussianInterval

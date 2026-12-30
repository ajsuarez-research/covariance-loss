import CovarianceLoss.EmpiricalWeak
import CovarianceLoss.Intervention.KernelChange
import CovarianceLoss.Intervention.StateUpdate












namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E] {a : ℝ}

section Rule

variable (R : HarmonicRule E a)

 
theorem telescoped_real_opinion (ha : 0 ≤ a) (A : Set E) (ω : ℕ → E) (n : ℕ) :
    (a + n) * (R.opinion n (samplePrefix n ω)).real A =
      a * (R.opinion 0 (samplePrefix 0 ω)).real A + ∑ i ∈ range n, (Measure.dirac (ω i)).real A +
        ∑ i ∈ range n, ((R.smoothing i (samplePrefix i ω, ω i)).real A -
          (Measure.dirac (ω i)).real A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : a + n + 1 ≠ 0 := by positivity
    have h := real_opinion_snoc R ha n (samplePrefix n ω) (ω n) A
    rw [← samplePrefix_succ] at h
    have h1 : (a + (n + 1 : ℕ)) * (R.opinion (n + 1) (samplePrefix (n + 1) ω)).real A =
        (a + n) * (R.opinion n (samplePrefix n ω)).real A +
          (R.smoothing n (samplePrefix n ω, ω n)).real A := by
      rw [h, Nat.cast_succ]
      field_simp
      ring
    rw [h1, ih, sum_range_succ, sum_range_succ]
    ring



theorem telescoped_opinion (ha : 0 ≤ a) (ω : ℕ → E) (n : ℕ) :
    (a + n) • (R.opinion n (samplePrefix n ω)).toSignedMeasure =
      a • (R.opinion 0 (samplePrefix 0 ω)).toSignedMeasure +
        ∑ i ∈ range n, (Measure.dirac (ω i)).toSignedMeasure +
          ∑ i ∈ range n, ((R.smoothing i (samplePrefix i ω, ω i)).toSignedMeasure -
            (Measure.dirac (ω i)).toSignedMeasure) := by
  ext A hA
  have h := telescoped_real_opinion R ha A ω n
  simpa only [smul_apply, add_apply, sub_apply, sum_apply, smul_eq_mul,
    Measure.toSignedMeasure_apply_measurable hA] using h

end Rule

namespace Mixture

variable {R : HarmonicRule E a} (M : Mixture R) {m : ℕ → ℝ}

 
theorem real_smoothing_sub_dirac (n : ℕ) (x : Fin n → E) (y : E) (A : Set E) :
    (R.smoothing n (x, y)).real A - (Measure.dirac y).real A =
      M.weight n x * ((M.kernel n (x, y)).real A - (Measure.dirac y).real A) := by
  have h0 := M.weight_nonneg n x
  have h1 := M.weight_le_one n x
  rw [M.smoothing_eq, measureReal_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.2 h1), ENNReal.toReal_ofReal h0, ← measureReal_def,
    ← measureReal_def]
  ring





theorem telescoped_sub_empirical (ha : 0 ≤ a) (ω : ℕ → E) {n : ℕ} (hn : 0 < n) :
    (a + n) • ((R.opinion n (samplePrefix n ω)).toSignedMeasure -
        (n : ℝ)⁻¹ • ∑ i ∈ range n, (Measure.dirac (ω i)).toSignedMeasure) =
      a • ((R.opinion 0 (samplePrefix 0 ω)).toSignedMeasure -
        (n : ℝ)⁻¹ • ∑ i ∈ range n, (Measure.dirac (ω i)).toSignedMeasure) +
          ∑ i ∈ range n, M.weight i (samplePrefix i ω) •
            ((M.kernel i (samplePrefix i ω, ω i)).toSignedMeasure -
              (Measure.dirac (ω i)).toSignedMeasure) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  ext A hA
  have h := telescoped_real_opinion R ha A ω n
  simp only [M.real_smoothing_sub_dirac] at h
  simp only [smul_apply, add_apply, sub_apply, sum_apply, smul_eq_mul,
    Measure.toSignedMeasure_apply_measurable hA]
  rw [mul_sub, h]
  field_simp
  ring




theorem half_tvDist_opinion_empirical_le (ha : 0 ≤ a) (hm : M.WithinBudget m) (n : ℕ)
    (ω : ℕ → E) :
    tvDist (R.opinion (n + 1) (samplePrefix (n + 1) ω)) (empiricalProbability n ω : Measure E) / 2 ≤
      (a + m (n + 1)) / (a + (n + 1 : ℕ)) := by
  refine half_tvDist_le fun A hA => ?_
  have h := M.abs_measureReal_sub_le ha hm hA n.succ_pos (samplePrefix (n + 1) ω)
  rw [empiricalProbability_mass n ω hA, Finset.sum_range]
  exact h

 
theorem tendsto_tvDist_opinion_empirical (ha : 0 ≤ a) (hm : M.WithinBudget m)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) (ω : ℕ → E) :
    Tendsto (fun n : ℕ => tvDist (R.opinion (n + 1) (samplePrefix (n + 1) ω))
      (empiricalProbability n ω : Measure E)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 2 * (a / (n + 1 : ℕ) + m (n + 1) / (n + 1 : ℕ))) atTop (𝓝 0) := by
    have h2 := ((tendsto_const_div_atTop_nhds_zero_nat a).add hmn).const_mul 2
    rw [add_zero, mul_zero] at h2
    exact (tendsto_add_atTop_iff_nat 1).2 h2
  refine squeeze_zero (fun n => tvDist_nonneg) (fun n => ?_) h1
  have h3 := M.half_tvDist_opinion_empirical_le ha hm n ω
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hE : Nonempty E := ⟨ω 0⟩
  have h4 : (a + m (n + 1)) / (a + (n + 1 : ℕ)) ≤ (a + m (n + 1)) / (n + 1 : ℕ) :=
    div_le_div_of_nonneg_left (add_nonneg ha (hm.nonneg _)) hn (by linarith)
  rw [← add_div]
  linarith

end Mixture

end CovarianceLoss.Intervention

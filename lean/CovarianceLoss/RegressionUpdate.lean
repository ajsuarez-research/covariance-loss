import CovarianceLoss.RegressionHorizon
import Mathlib.Analysis.InnerProductSpace.LinearMap

open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open scoped NNReal ENNReal RealInnerProductSpace

namespace CovarianceLoss.HilbertCoupling.FixedDesign

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def gain (V : H →L[ℝ] H) (x : H) : ℝ := (1 + ⟪x, V x⟫)⁻¹

noncomputable def weight (V : H →L[ℝ] H) (x : H) (s : ℝ) : H :=
  (s * gain V x) • V x

theorem step_innovation (V : H →L[ℝ] H) (x b : H) (s e : ℝ) :
    b + (gain V x * ((⟪x, b⟫ + s * e) - ⟪x, b⟫)) • V x =
      b + e • weight V x s := by
  rw [weight, smul_smul, add_sub_cancel_left]
  congr 2
  ring

variable {V : ℕ → H →L[ℝ] H} {x : ℕ → H}

def Updates (V : ℕ → H →L[ℝ] H) (x : ℕ → H) : Prop :=
  ∀ j, V (j + 1) = V j - gain (V j) (x j) • rankOne ℝ (V j (x j)) (V j (x j))

theorem Updates.drop (h : Updates V x) (j : ℕ) (u : H) :
    ⟪u, V j u⟫ - ⟪u, V (j + 1) u⟫ = gain (V j) (x j) * ⟪u, V j (x j)⟫ ^ 2 := by
  rw [h j]
  change _ - ⟪u, V j u - gain (V j) (x j) • (⟪V j (x j), u⟫ • V j (x j))⟫ = _
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm (V j (x j)) u]
  ring

theorem Updates.weight_sq (h : Updates V x) (s : ℕ → ℝ) (j : ℕ) (u : H) :
    ⟪u, weight (V j) (x j) (s j)⟫ ^ 2 = (s j ^ 2 * gain (V j) (x j)) *
      (⟪u, V j u⟫ - ⟪u, V (j + 1) u⟫) := by
  rw [h.drop, weight, real_inner_smul_right]
  ring

noncomputable def weights (V : ℕ → H →L[ℝ] H) (x : ℕ → H) (s : ℕ → ℝ) (n k : ℕ) :
    Fin k → H := fun i ↦ weight (V (n + i.val)) (x (n + i.val)) (s (n + i.val))

variable {s : ℕ → ℝ} {c : ℝ}

theorem Updates.conjugate_sum (h : Updates V x) (hs : ∀ j, s j ^ 2 * gain (V j) (x j) = c)
    (n k : ℕ) (u : H) :
    (∑ i, ⟪u, weights V x s n k i⟫ ^ 2) + c * ⟪u, V (n + k) u⟫ = c * ⟪u, V n u⟫ := by
  have htel := Finset.sum_range_sub' (fun j ↦ ⟪u, V (n + j) u⟫) k
  simp only [Nat.add_zero, ← Nat.add_assoc] at htel
  unfold weights
  rw [Fin.sum_univ_eq_sum_range
    (fun i ↦ ⟪u, weight (V (n + i)) (x (n + i)) (s (n + i))⟫ ^ 2)]
  simp_rw [h.weight_sq, hs, ← Finset.mul_sum, htel]
  ring

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem Updates.completed_variance (h : Updates V x)
    (hs : ∀ j, s j ^ 2 * gain (V j) (x j) = c) (n k : ℕ)
    {P : Measure ℝ} [IsProbabilityMeasure P] (hp : MemLp id 2 P) (hv : Var[id; P] = 1)
    {T : Measure H} [IsProbabilityMeasure T] (u : H) {t : ℝ≥0}
    (ht : T.map (fun y ↦ ⟪u, y⟫) = gaussianReal 0 t) (he : (t : ℝ) = c * ⟪u, V (n + k) u⟫) :
    Var[fun y ↦ ⟪u, y⟫; blockLaw (weights V x s n k) P ∗ T] = c * ⟪u, V n u⟫ := by
  rw [variance_with_tail _ hp hv u ht, he, h.conjugate_sum hs]

theorem Updates.completed_law [CompleteSpace H] (h : Updates V x)
    (hs : ∀ j, s j ^ 2 * gain (V j) (x j) = c) (n k : ℕ)
    (G : ℕ → Measure H) [∀ j, IsProbabilityMeasure (G j)] (v : ℕ → H → ℝ≥0)
    (hg : ∀ j u, (G j).map (fun y ↦ ⟪u, y⟫) = gaussianReal 0 (v j u))
    (he : ∀ j u, (v j u : ℝ) = c * ⟪u, V j u⟫) :
    blockLaw (weights V x s n k) (gaussianReal 0 1) ∗ G (n + k) = G n := by
  refine gaussian_with_tail _ (hg (n + k)) (hg n) fun u ↦ ?_
  rw [he, he, h.conjugate_sum hs]

end CovarianceLoss.HilbertCoupling.FixedDesign

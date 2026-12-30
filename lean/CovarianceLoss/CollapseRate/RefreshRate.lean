import CovarianceLoss.CollapseRate.Rate
import CovarianceLoss.SpectralCollapse.RefreshRule








namespace CovarianceLoss.CollapseRate

open MeasureTheory Matrix CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
  CovarianceLoss.GaussianInterval.PersistentSmoother

universe u

variable {E : Type u} [Fintype E] [DecidableEq E]

 
theorem eq_of_isTangentEigenvalue_refreshMatrix {c : ℝ} {q : EuclideanSpace ℝ E} {z : ℂ}
    (h : IsTangentEigenvalue (refreshMatrix c q) z) : z = c := by
  obtain ⟨v, hv, hsum, hKv⟩ := h
  rw [transpose_refreshMatrix_mulVec c q hsum] at hKv
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  have h1 := congrFun hKv i
  exact (mul_right_cancel₀ hi (by simpa using h1)).symm

theorem trace_refreshMatrix (c : ℝ) (p : openSimplex E) :
    (refreshMatrix c (p : EuclideanSpace ℝ E)).trace = c * Fintype.card E + (1 - c) := by
  simp only [trace, diag_apply, refreshMatrix_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    p.2.2]
  simp

variable [MeasurableSpace E] [MeasurableSingletonClass E]



theorem refresh_collapse_rate {c a : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (hc0 : c ≠ 0) (hc : c < 1 / 2)
    (ha : 0 < a) (q₀ p : openSimplex E) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ < ((Fintype.card E : ℝ) - 1) * (1 / 2 - c)) :
    (∀ r : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
        {ω | √n * ‖((refresh (E := E) c h0 h1).state ha q₀ n (samplePrefix n ω) :
          EuclideanSpace ℝ E) - p‖ ≤ r} ≤ C * (n : ℝ) ^ (-ρ)) ∧
    ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
        {ω | (p : EuclideanSpace ℝ E) ∈ ((refresh (E := E) c h0 h1).rule ha q₀).credibleBall
          (fun x => EuclideanSpace.single x (1 : ℝ)) α n (samplePrefix n ω)} ≤
            C * (n : ℝ) ^ (-ρ) :=
  spectral_collapse_rate (refresh (E := E) c h0 h1) ha q₀ p
    (continuous_refreshMatrix c).continuousAt
    (fun z hz => by
      rw [eq_of_isTangentEigenvalue_refreshMatrix hz]
      exact ⟨by exact_mod_cast hc0, by rwa [Complex.ofReal_re]⟩) hρ0 (by
      change ρ < _ - (refreshMatrix c (p : EuclideanSpace ℝ E)).trace
      rw [trace_refreshMatrix]
      linarith)

end CovarianceLoss.CollapseRate

import CovarianceLoss.SpectralCollapse.BinaryCollapse








namespace CovarianceLoss.ModelClass

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
open scoped Topology

theorem flip_threshold_le_quarter {k : ℕ} (hk : k ≠ 0) :
    (1 - (2 : ℝ) ^ (-(1 / (k : ℝ)))) / 2 ≤ 1 / 4 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
  have h1 : 1 / (k : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hk1
  have h2 : (2 : ℝ) ^ (-(1 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / (k : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg h1)
  rw [Real.rpow_neg_one] at h2
  linarith





theorem flip_quarter_collapse {k : ℕ} (hk : k ≠ 0) {a : ℝ} (ha : 0 < a)
    (q₀ : openSimplex (Fin k → Bool)) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ =>
      (Measure.infinitePi fun _ : ℕ =>
        vecLaw (uniformPoint (Fin k → Bool) : EuclideanSpace ℝ (Fin k → Bool))).real
      {ω | (uniformPoint (Fin k → Bool) : EuclideanSpace ℝ (Fin k → Bool)) ∈
        ((flipSmoother k (1 / 4) (by norm_num) (by norm_num)).rule ha q₀).credibleBall
          (fun x => EuclideanSpace.single x (1 : ℝ)) α n (samplePrefix n ω)}) atTop (𝓝 0) :=
  flip_collapse hk (by norm_num) (by norm_num) (flip_threshold_le_quarter hk) ha q₀ hα

end CovarianceLoss.ModelClass

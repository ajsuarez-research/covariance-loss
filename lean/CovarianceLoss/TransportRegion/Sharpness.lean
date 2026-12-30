import CovarianceLoss.TransportRegion.PrintedContinuity













open MeasureTheory ProbabilityTheory
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Dirichlet
  CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

variable {a : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {e₀ e₁ : H}




theorem uniform_coefficient_sharp (ha : 0 < a) (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1)
    (h₀₁ : ⟪e₀, e₁⟫ = 0) {c : ℝ} (hc : c < 2) :
    ∃ (n : ℕ) (ρ : Set.Icc (0 : ℝ) 1), 1 ≤ n ∧ ∀ x : Fin n → Bool × Bool,
      let R := signRule ρ ha n
      let Φ : Bool × Bool → H := planar e₀ e₁ 1 signX fun e ↦ 0 * signY e
      let q := R.opinion n x
      let F := fun u : H ↦ Real.sqrt n • (u - ∫ e, Φ e ∂q)
      let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
      let L' := (stickLaw (a + n) (by positivity) q).map
        (F ∘ fun p : ProbabilityMeasure (Bool × Bool) ↦ ∫ e, Φ e ∂(p : Measure (Bool × Bool)))
      let W := Real.sqrt (quadraticTransportSq L L').toReal
      (∀ e, ‖Φ e‖ = 1) ∧ 0 < W ∧ c * W < R.featureLoss Φ n x := by
  obtain ⟨t, ht0, ht2, hct⟩ : ∃ t : ℝ, 0 ≤ t ∧ t < 2 ∧ c ≤ t :=
    ⟨max c 0, le_max_right _ _, max_lt hc (by norm_num), le_max_left _ _⟩
  have hd : 0 < (2 - t) * (2 + 3 * t) := mul_pos (by linarith) (by linarith)
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * t ^ 2 * (a + 1) / ((2 - t) * (2 + 3 * t)))
  rw [div_lt_iff₀ hd] at hm
  have hn : 1 ≤ m + 1 := Nat.le_add_left 1 m
  have key : ∀ σ : ℝ, 0 ≤ σ → σ ^ 2 = ((m + 1 : ℕ) : ℝ) / (a + ((m + 1 : ℕ) : ℝ) + 1) →
      0 < σ ∧ t < (1 + t / 2) * σ := by
    intro σ hσ0 hσ2
    have hN : (0 : ℝ) < a + ((m + 1 : ℕ) : ℝ) + 1 := by positivity
    have hpos : 0 < σ := by
      refine lt_of_le_of_ne hσ0 fun h ↦ ?_
      rw [← h, zero_pow two_ne_zero, eq_comm, div_eq_zero_iff] at hσ2
      rcases hσ2 with h' | h'
      · exact absurd h' (by positivity)
      · exact absurd h' hN.ne'
    refine ⟨hpos, ?_⟩
    by_contra hcon
    have hsq : ((1 + t / 2) * σ) ^ 2 ≤ t ^ 2 :=
      pow_le_pow_left₀ (by positivity) (not_lt.1 hcon) 2
    rw [mul_pow, hσ2, ← mul_div_assoc, div_le_iff₀ hN] at hsq
    push_cast at hsq
    nlinarith [hsq, hm, hd]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Set.Icc (0 : ℝ) 1, (ρ : ℝ) = t / 2 :=
    ⟨⟨t / 2, by constructor <;> linarith⟩, rfl⟩
  refine ⟨m + 1, ρ, hn, fun x ↦ ?_⟩
  have h := printed_upper_boundary (e₀ := e₀) (e₁ := e₁) ρ ha hn h₀ h₁ h₀₁ x
  intro R Φ q F L L' W
  obtain ⟨σ, hσ0, hσ2, hW, hΩ⟩ : ∃ σ : ℝ, 0 ≤ σ ∧
      σ ^ 2 = ((m + 1 : ℕ) : ℝ) / (a + ((m + 1 : ℕ) : ℝ) + 1) ∧ W = (1 - ρ) * σ ∧
        R.featureLoss Φ (m + 1) x = (1 + ρ) * (σ * W) :=
    ⟨_, Real.sqrt_nonneg _, h⟩
  obtain ⟨hσ, hlt⟩ := key σ hσ0 hσ2
  rw [hρ] at hW hΩ
  have hW0 : 0 < W := by
    rw [hW]
    exact mul_pos (by linarith) hσ
  refine ⟨fun e ↦ ?_, hW0, ?_⟩
  · change ‖(1 * signX e) • e₀ + (0 * signY e) • e₁‖ = 1
    rw [zero_mul, zero_smul, add_zero, one_mul, norm_smul, Real.norm_eq_abs, abs_signX, h₀,
      mul_one]
  · rw [hΩ, ← mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hct hW0.le)
      (mul_lt_mul_of_pos_right hlt hW0)

end CovarianceLoss.TransportRegion

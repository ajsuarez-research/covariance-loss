import CovarianceLoss.GaussianInterval.PosteriorLaw

open MeasureTheory Filter Topology
open scoped ENNReal

namespace CovarianceLoss.GaussianInterval

variable {Ω : Type*} [MeasurableSpace Ω] {S : Measure Ω}

def VanishesUnder (S : Measure Ω) (X : ℕ → Ω → ℝ≥0∞) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n ↦ S {ω | ε ≤ X n ω}) atTop (𝓝 0)

theorem vanishesUnder_prefix {E : Type*} [MeasurableSpace E] (P : Measure E)
    (X : ∀ n, (Fin n → E) → ℝ≥0∞) :
    VanishesUnder (Measure.infinitePi fun _ : ℕ ↦ P) (fun n ω ↦ X n (samplePrefix n ω)) ↔
      VanishesInProbability P X := Iff.rfl

theorem vanishesUnder_enorm {F : Type*} [NormedAddCommGroup F] {X : ℕ → Ω → F} :
    VanishesUnder S (fun n ω ↦ ‖X n ω‖ₑ) ↔ TendstoInMeasure S X atTop 0 := by
  simp only [VanishesUnder, TendstoInMeasure, Pi.zero_apply, edist_zero_right]

variable {A B C : ℕ → Ω → ℝ≥0∞}

omit [MeasurableSpace Ω] in
theorem eventual_small_of_sequences
    (h : ∀ (n : ℕ → ℕ), Tendsto n atTop atTop → ∀ ω : ℕ → Ω,
      Tendsto (fun i ↦ A (n i) (ω i)) atTop (𝓝 0) →
      Tendsto (fun i ↦ B (n i) (ω i)) atTop (𝓝 0) →
      Tendsto (fun i ↦ C (n i) (ω i)) atTop (𝓝 0))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∃ N : ℕ,
      ∀ n ≥ N, ∀ ω, A n ω < δ → B n ω < δ → C n ω < ε := by
  by_contra! hbad
  let d := fun i : ℕ ↦ ENNReal.ofReal (1 / ((i : ℝ) + 1))
  have hd (i : ℕ) : 0 < d i := ENNReal.ofReal_pos.mpr (by positivity)
  have hlim : Tendsto d atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose n hn ω ha hb hc using fun i ↦ hbad (d i) (hd i) i
  have h' := h n (tendsto_atTop_mono hn tendsto_id) ω
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le)
      (fun i ↦ (ha i).le))
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le)
      (fun i ↦ (hb i).le))
  obtain ⟨i, hi⟩ := (h'.eventually_lt_const hε).exists
  exact (hc i).not_gt hi

theorem VanishesUnder.transfer (ha : VanishesUnder S A) (hb : VanishesUnder S B)
    (h : ∀ (n : ℕ → ℕ), Tendsto n atTop atTop → ∀ ω : ℕ → Ω,
      Tendsto (fun i ↦ A (n i) (ω i)) atTop (𝓝 0) →
      Tendsto (fun i ↦ B (n i) (ω i)) atTop (𝓝 0) →
      Tendsto (fun i ↦ C (n i) (ω i)) atTop (𝓝 0)) :
    VanishesUnder S C := by
  intro ε hε
  obtain ⟨δ, hd, N, hn⟩ := eventual_small_of_sequences h hε
  have ht := (ha δ hd).add (hb δ hd)
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_ge_atTop N] with n hN
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  by_cases h₁ : δ ≤ A n ω
  · exact Or.inl h₁
  exact Or.inr (le_of_not_gt fun h₂ ↦ (hn n hN ω (lt_of_not_ge h₁) h₂).not_ge hω)

end CovarianceLoss.GaussianInterval

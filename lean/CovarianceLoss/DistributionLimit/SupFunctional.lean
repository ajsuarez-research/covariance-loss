import CovarianceLoss.DistributionLimit.LevelPath










namespace CovarianceLoss.DistributionLimit

open MeasureTheory Set Filter
open scoped Topology

variable {T S : Type*}

 
noncomputable def truncatedSup (φ : S → (T → ℝ) → ℝ) (g : T → ℝ) : ℝ := ⨆ i, min 1 |φ i g|

variable {φ : S → (T → ℝ) → ℝ}

theorem bddAbove_truncated (φ : S → (T → ℝ) → ℝ) (g : T → ℝ) :
    BddAbove (range fun i => min 1 |φ i g|) :=
  ⟨1, by rintro _ ⟨i, rfl⟩; exact min_le_left _ _⟩

theorem truncated_le (φ : S → (T → ℝ) → ℝ) (g : T → ℝ) (i : S) :
    min 1 |φ i g| ≤ truncatedSup φ g :=
  le_ciSup (bddAbove_truncated φ g) i

theorem truncatedSup_nonneg (φ : S → (T → ℝ) → ℝ) (g : T → ℝ) : 0 ≤ truncatedSup φ g :=
  Real.iSup_nonneg fun _ => le_min zero_le_one (abs_nonneg _)

variable [Nonempty S]

theorem truncatedSup_le {g : T → ℝ} {C : ℝ} (h : ∀ i, |φ i g| ≤ C) : truncatedSup φ g ≤ C :=
  ciSup_le fun i => (min_le_right _ _).trans (h i)

theorem truncatedSup_le_one (φ : S → (T → ℝ) → ℝ) (g : T → ℝ) : truncatedSup φ g ≤ 1 :=
  ciSup_le fun _ => min_le_left _ _



theorem isPathFunctional_iSup [Countable S] (hφ : ∀ i, Measurable (φ i)) {L : ℝ} (hL : 1 ≤ L)
    (h : ∀ i (g g' : T → ℝ) (δ : ℝ), (∀ t, |g t - g' t| ≤ δ) → |φ i g - φ i g'| ≤ L * δ) :
    IsPathFunctional fun g => truncatedSup φ g / L := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hle (g g' : T → ℝ) (δ : ℝ) (hδ : ∀ t, |g t - g' t| ≤ δ) :
      truncatedSup φ g ≤ truncatedSup φ g' + L * δ := by
    refine ciSup_le fun i => ?_
    have h1 := h i g g' δ hδ
    have h2 := truncated_le φ g' i
    have h3 : |φ i g| ≤ |φ i g'| + L * δ := by
      have := abs_sub_abs_le_abs_sub (φ i g) (φ i g')
      linarith
    have h4 : 0 ≤ L * δ := (abs_nonneg _).trans h1
    refine le_trans ?_ (add_le_add_left h2 _)
    rcases min_cases 1 |φ i g'| with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · rw [h5]
      exact (min_le_left _ _).trans (by linarith)
    · rw [h5]
      exact (min_le_right _ _).trans h3
  refine ⟨?_, fun g => ?_, fun g g' δ hδ => ?_⟩
  · exact (Measurable.iSup fun i => measurable_const.min
      (continuous_abs.measurable.comp (hφ i))).div_const _
  · rw [abs_div, abs_of_pos hL0, div_le_one hL0, abs_of_nonneg (truncatedSup_nonneg φ g)]
    exact (truncatedSup_le_one φ g).trans hL
  · have h1 := hle g g' δ hδ
    have h2 := hle g' g δ fun t => by rw [abs_sub_comm]; exact hδ t
    rw [← sub_div, abs_div, abs_of_pos hL0, div_le_iff₀ hL0, abs_le]
    constructor <;> linarith

end CovarianceLoss.DistributionLimit

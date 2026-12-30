import CovarianceLoss.GaussianInterval.CellCoverage
import Probability.Window










namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Set
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

 
noncomputable def shiftedMass (α β : ℝ) : ℝ :=
  stdCDF (normalQuantile (1 - α / 2) - β) - stdCDF (-normalQuantile (1 - α / 2) - β)

variable {α : ℝ}

theorem gaussianReal_Icc_eq_shiftedMass (hα : α ∈ Ioo (0 : ℝ) 1) (β : ℝ) :
    gaussianReal β 1 (Icc (-normalQuantile (1 - α / 2)) (normalQuantile (1 - α / 2))) =
      ENNReal.ofReal (shiftedMass α β) := by
  have hz0 := (gaussianReal_Icc_normalQuantile hα).2
  rw [← ofReal_measureReal (measure_ne_top _ _), gaussianReal_real_Icc β one_ne_zero (by linarith)]
  simp [shiftedMass]

theorem shiftedMass_nonneg (hα : α ∈ Ioo (0 : ℝ) 1) (β : ℝ) : 0 ≤ shiftedMass α β := by
  have hz0 := (gaussianReal_Icc_normalQuantile hα).2
  exact sub_nonneg.2 (strictMono_stdCDF.monotone (by linarith))

theorem shiftedMass_zero (hα : α ∈ Ioo (0 : ℝ) 1) : shiftedMass α 0 = 1 - α := by
  have h1 := (gaussianReal_Icc_normalQuantile hα).1
  rw [gaussianReal_Icc_eq_shiftedMass hα] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff (shiftedMass_nonneg hα 0) (by linarith [hα.2])).1 h1

theorem shiftedMass_lt (hα : α ∈ Ioo (0 : ℝ) 1) {β : ℝ} (hβ : β ≠ 0) :
    shiftedMass α β < 1 - α := by
  have h1 := gaussianReal_Icc_normalQuantile_lt hα hβ
  rw [gaussianReal_Icc_eq_shiftedMass hα] at h1
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hα.2])).1 h1

theorem continuous_shiftedMass (α : ℝ) : Continuous (shiftedMass α) :=
  (continuous_stdCDF.comp (continuous_const.sub continuous_id)).sub
    (continuous_stdCDF.comp (continuous_const.sub continuous_id))

theorem shiftedMass_neg (α β : ℝ) : shiftedMass α (-β) = shiftedMass α β := by
  have h1 : normalQuantile (1 - α / 2) - -β = -(-normalQuantile (1 - α / 2) - β) := by ring
  have h2 : -normalQuantile (1 - α / 2) - -β = -(normalQuantile (1 - α / 2) - β) := by ring
  rw [shiftedMass, h1, h2, stdCDF_neg, stdCDF_neg, shiftedMass]
  ring

theorem shiftedMass_abs (α β : ℝ) : shiftedMass α |β| = shiftedMass α β := by
  rcases abs_choice β with h | h <;> rw [h]
  exact shiftedMass_neg α β

 
theorem _root_.CovarianceLoss.PrintedSteps.strictAntiOn_shiftedMass (hα : α ∈ Ioo (0 : ℝ) 1) :
    StrictAntiOn (shiftedMass α) (Ici 0) := by
  let z := normalQuantile (1 - α / 2)
  have hz : 0 < z := (gaussianReal_Icc_normalQuantile hα).2
  have he : shiftedMass α = fun x ↦ stdCDF (x + z) - stdCDF (x - z) := by
    funext x
    rw [← shiftedMass_neg α x]
    change stdCDF (z - -x) - stdCDF (-z - -x) = _
    congr 1 <;> ring
  rw [he]
  exact Agreement.Probability.strictAntiOn_symmetric_window hasDerivAt_stdCDF stdPDF_lt_of_sq_lt hz

 
theorem antitoneOn_shiftedMass (hα : α ∈ Ioo (0 : ℝ) 1) :
    AntitoneOn (shiftedMass α) (Ici 0) := by
  exact (_root_.CovarianceLoss.PrintedSteps.strictAntiOn_shiftedMass hα).antitoneOn

theorem shiftedMass_le_of_le_abs (hα : α ∈ Ioo (0 : ℝ) 1) {β δ : ℝ} (hδ : 0 ≤ δ) (h : δ ≤ |β|) :
    shiftedMass α β ≤ shiftedMass α δ := by
  rw [← shiftedMass_abs α β]
  exact antitoneOn_shiftedMass hα hδ (hδ.trans h) h

variable {ι : Type*} {l : Filter ι} {u : ι → ℝ}

 
theorem tendsto_shiftedMass_zero (hα : α ∈ Ioo (0 : ℝ) 1)
    (hu : Tendsto (fun i => |u i|) l atTop) : Tendsto (fun i => shiftedMass α (u i)) l (𝓝 0) := by
  have h0 : Tendsto (fun i => normalQuantile (1 - α / 2) - |u i|) l atBot :=
    (tendsto_atBot_add_const_left l _ (tendsto_neg_atTop_atBot.comp hu)).congr fun i =>
      (sub_eq_add_neg _ _).symm
  have h1 : Tendsto (fun i => stdCDF (normalQuantile (1 - α / 2) - |u i|)) l (𝓝 0) :=
    (tendsto_cdf_atBot (gaussianReal 0 1)).comp h0
  refine squeeze_zero (fun i => shiftedMass_nonneg hα _) (fun i => ?_) h1
  rw [← shiftedMass_abs]
  exact sub_le_self _ (cdf_nonneg _ _)

 
theorem exists_subseq_tendsto_or (u : ℕ → ℝ) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    ((∃ b, Tendsto (fun k => u (ψ k)) atTop (𝓝 b)) ∨
      Tendsto (fun k => |u (ψ k)|) atTop atTop) := by
  obtain ⟨L, ψ, hψ, hL⟩ := CompactSpace.tendsto_subseq fun k => (u k : EReal)
  refine ⟨ψ, hψ, ?_⟩
  induction L with
  | bot => exact Or.inr (tendsto_abs_atBot_atTop.comp (EReal.tendsto_coe_nhds_bot_iff.1 hL))
  | coe b => exact Or.inl ⟨b, EReal.tendsto_coe.1 hL⟩
  | top => exact Or.inr (tendsto_abs_atTop_atTop.comp (EReal.tendsto_coe_nhds_top_iff.1 hL))

 
theorem tendsto_shiftedMass_iff (hα : α ∈ Ioo (0 : ℝ) 1) {u : ℕ → ℝ} :
    Tendsto (fun n => shiftedMass α (u n)) atTop (𝓝 (1 - α)) ↔ Tendsto u atTop (𝓝 0) := by
  constructor
  · intro h
    refine tendsto_of_subseq_tendsto fun φ hφ => ?_
    obtain ⟨ψ, hψ, ⟨b, hb⟩ | hb⟩ := exists_subseq_tendsto_or fun k => u (φ k)
    · have h1 := tendsto_nhds_unique (h.comp (hφ.comp hψ.tendsto_atTop))
        (((continuous_shiftedMass α).tendsto b).comp hb)
      have h2 : b = 0 := by
        by_contra hne
        exact (shiftedMass_lt hα hne).ne h1.symm
      exact ⟨ψ, h2 ▸ hb⟩
    · have h1 := tendsto_nhds_unique (h.comp (hφ.comp hψ.tendsto_atTop))
        (tendsto_shiftedMass_zero hα hb)
      linarith [hα.2]
  · intro h
    have h1 := ((continuous_shiftedMass α).tendsto 0).comp h
    rwa [shiftedMass_zero hα] at h1

 
theorem tendsto_shiftedMass_mul_sub (hα : α ∈ Ioo (0 : ℝ) 1) {r u : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun n => shiftedMass α (r n * u n) - shiftedMass α (u n)) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  obtain ⟨ψ, hψ, ⟨b, hb⟩ | hb⟩ := exists_subseq_tendsto_or fun k => u (φ k)
  · refine ⟨ψ, ?_⟩
    have h1 := (hr.comp (hφ.comp hψ.tendsto_atTop)).mul hb
    rw [one_mul] at h1
    have h2 := (((continuous_shiftedMass α).tendsto b).comp h1).sub
      (((continuous_shiftedMass α).tendsto b).comp hb)
    rwa [sub_self] at h2
  · refine ⟨ψ, ?_⟩
    have h1 : Tendsto (fun k => |r (φ (ψ k)) * u (φ (ψ k))|) atTop atTop := by
      have h3 := ((continuous_abs.tendsto 1).comp (hr.comp (hφ.comp hψ.tendsto_atTop)))
      rw [abs_one] at h3
      refine (h3.pos_mul_atTop one_pos hb).congr fun k => ?_
      rw [abs_mul]
      rfl
    have h2 := (tendsto_shiftedMass_zero hα h1).sub (tendsto_shiftedMass_zero hα hb)
    rwa [sub_self] at h2

section Asymptotic

variable {c u : ℕ → ℝ}

 
theorem tendsto_iff_shift_of_sub (hα : α ∈ Ioo (0 : ℝ) 1)
    (h : Tendsto (fun n => c n - shiftedMass α (u n)) atTop (𝓝 0)) :
    Tendsto c atTop (𝓝 (1 - α)) ↔ Tendsto u atTop (𝓝 0) := by
  rw [← tendsto_shiftedMass_iff hα]
  constructor <;> intro h1
  · simpa using h1.sub h
  · simpa using h.add h1

 
theorem tendsto_zero_of_sub (hα : α ∈ Ioo (0 : ℝ) 1)
    (h : Tendsto (fun n => c n - shiftedMass α (u n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => |u n|) atTop atTop) : Tendsto c atTop (𝓝 0) := by
  simpa using h.add (tendsto_shiftedMass_zero hα hu)



theorem eventually_le_of_sub (hα : α ∈ Ioo (0 : ℝ) 1)
    (h : Tendsto (fun n => c n - shiftedMass α (u n)) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hu : ∀ᶠ n in atTop, δ ≤ |u n|) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, c n ≤ shiftedMass α δ + ε := by
  filter_upwards [h.eventually_lt_const hε, hu] with n h1 h2
  linarith [shiftedMass_le_of_le_abs hα hδ h2]

end Asymptotic

end CovarianceLoss.Intervention

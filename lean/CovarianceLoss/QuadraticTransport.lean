import CovarianceLoss.MeanSquareLimit
import CovarianceLoss.TransportDef

open MeasureTheory Filter Topology
open scoped ENNReal

namespace CovarianceLoss

namespace HilbertCoupling

variable {Ω H : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {U V : Ω → H}

omit [IsProbabilityMeasure μ] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem squared_cost_integral (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) :
    (∫⁻ ω, edist (U ω) (V ω) ^ 2 ∂μ) = ENNReal.ofReal (∫ ω, ‖U ω - V ω‖ ^ 2 ∂μ) := by
  have h := (hU.sub hV).norm.integrable_sq
  simp only [Pi.sub_apply] at h
  rw [ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  apply lintegral_congr
  intro ω
  rw [edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _)]

theorem quadraticTransportSq_upper (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) :
    quadraticTransportSq (μ.map U) (μ.map V) ≤ ENNReal.ofReal (∫ ω, ‖U ω - V ω‖ ^ 2 ∂μ) := by
  have h := hU.aestronglyMeasurable.aemeasurable.prodMk hV.aestronglyMeasurable.aemeasurable
  have hfst : (μ.map (fun ω ↦ (U ω, V ω))).map Prod.fst = μ.map U :=
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h
  have hsnd : (μ.map (fun ω ↦ (U ω, V ω))).map Prod.snd = μ.map V :=
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable h
  refine iInf_le_of_le (μ.map (fun ω ↦ (U ω, V ω))) <| iInf_le_of_le inferInstance <|
    iInf_le_of_le hfst <| iInf_le_of_le hsnd ?_
  have hc : Measurable (fun z : H × H ↦ edist z.1 z.2 ^ 2) :=
    (measurable_fst.edist measurable_snd).pow_const 2
  rw [lintegral_map' hc.aemeasurable h]
  exact (squared_cost_integral hU hV).le

omit [IsProbabilityMeasure μ] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem reverse_triangle_sq (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) :
    ((eLpNorm V 2 μ).toReal - (eLpNorm U 2 μ).toReal) ^ 2 ≤
      ∫ ω, ‖U ω - V ω‖ ^ 2 ∂μ := by
  have h := abs_norm_sub_norm_le (hU.toLp U) (hV.toLp V)
  rw [← hU.toLp_sub hV, Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp] at h
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, sub_sq_comm, ← integral_sq_eq (hU.sub hV)] at hs
  exact hs

omit [IsProbabilityMeasure μ] in
theorem quadraticTransportSq_lower (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) :
    ENNReal.ofReal (((eLpNorm V 2 μ).toReal - (eLpNorm U 2 μ).toReal) ^ 2) ≤
      quadraticTransportSq (μ.map U) (μ.map V) := by
  refine le_iInf fun π ↦ le_iInf fun hπ ↦ le_iInf fun h₁ ↦ le_iInf fun h₂ ↦ ?_
  have hId (ν : Measure H) : AEStronglyMeasurable (id : H → H) ν :=
    measurable_id.stronglyMeasurable.aestronglyMeasurable
  have ha := hU.aestronglyMeasurable.aemeasurable
  have hb := hV.aestronglyMeasurable.aemeasurable
  have hf : MemLp Prod.fst 2 π := by
    have h : MemLp id 2 (π.map Prod.fst) := by
      rw [h₁, memLp_map_measure_iff (hId _) ha]
      exact hU
    exact h.comp_of_map measurable_fst.aemeasurable
  have hg : MemLp Prod.snd 2 π := by
    have h : MemLp id 2 (π.map Prod.snd) := by
      rw [h₂, memLp_map_measure_iff (hId _) hb]
      exact hV
    exact h.comp_of_map measurable_snd.aemeasurable
  have heu : eLpNorm U 2 μ = eLpNorm Prod.fst 2 π := by
    change eLpNorm (id ∘ U) 2 μ = eLpNorm (id ∘ Prod.fst) 2 π
    rw [← eLpNorm_map_measure (hId _) ha,
      ← eLpNorm_map_measure (hId _) measurable_fst.aemeasurable, h₁]
  have hev : eLpNorm V 2 μ = eLpNorm Prod.snd 2 π := by
    change eLpNorm (id ∘ V) 2 μ = eLpNorm (id ∘ Prod.snd) 2 π
    rw [← eLpNorm_map_measure (hId _) hb,
      ← eLpNorm_map_measure (hId _) measurable_snd.aemeasurable, h₂]
  rw [heu, hev, squared_cost_integral hf hg]
  exact ENNReal.ofReal_le_ofReal (reverse_triangle_sq hf hg)

theorem quadraticTransportSq_bounds (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) :
    let C := quadraticTransportSq (μ.map U) (μ.map V)
    C ≠ ∞ ∧
    ((eLpNorm V 2 μ).toReal - (eLpNorm U 2 μ).toReal) ^ 2 ≤ C.toReal ∧
    C.toReal ≤ ∫ ω, ‖U ω - V ω‖ ^ 2 ∂μ := by
  have hu := quadraticTransportSq_upper hU hV
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  have hl := ENNReal.toReal_mono hf (quadraticTransportSq_lower hU hV)
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at hl
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at hr
  exact ⟨hf, hl, hr⟩

theorem quadraticTransportSq_zero (hV : MemLp V 2 μ) (hz : U =ᵐ[μ] 0) :
    quadraticTransportSq (μ.map U) (μ.map V) = ENNReal.ofReal (∫ ω, ‖V ω‖ ^ 2 ∂μ) := by
  have hU : MemLp U 2 μ := (MemLp.zero : MemLp (0 : Ω → H) 2 μ).ae_eq hz.symm
  have hl := quadraticTransportSq_lower hU hV
  rw [eLpNorm_congr_ae hz, eLpNorm_zero, ENNReal.toReal_zero, sub_zero, ← integral_sq_eq hV] at hl
  refine le_antisymm ((quadraticTransportSq_upper hU hV).trans_eq ?_) hl
  congr 1
  apply integral_congr_ae
  filter_upwards [hz] with ω hω
  simp [hω]

theorem transport_of_cost_identity (hU : MemLp U 2 μ) (hV : MemLp V 2 μ)
    (hc : (∫ ω, ‖U ω - V ω‖ ^ 2 ∂μ) =
      (∫ ω, ‖V ω‖ ^ 2 ∂μ) - ∫ ω, ‖U ω‖ ^ 2 ∂μ) :
    let C := quadraticTransportSq (μ.map U) (μ.map V)
    let σ := Real.sqrt (∫ ω, ‖V ω‖ ^ 2 ∂μ)
    let W := Real.sqrt C.toReal
    let r := ∫ ω, ‖U ω - V ω‖ ^ 2 ∂μ
    C ≠ ∞ ∧ W ^ 2 ≤ r ∧ r ≤ 2 * σ * W := by
  obtain ⟨hf, hl, hu⟩ := quadraticTransportSq_bounds hU hV
  refine ⟨hf, by rw [Real.sq_sqrt ENNReal.toReal_nonneg]; exact hu, ?_⟩
  have h₀ : 0 ≤ ∫ ω, ‖U ω - V ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [integral_sq_eq hV, integral_sq_eq hU] at hc
  rw [hc, integral_sq_eq hV, Real.sqrt_sq ENNReal.toReal_nonneg]
  have hdiff := Real.sqrt_le_sqrt hl
  rw [Real.sqrt_sq_eq_abs] at hdiff
  let x := (eLpNorm V 2 μ).toReal
  let y := (eLpNorm U 2 μ).toReal
  have hxy : y ≤ x := by
    have hx : 0 ≤ x := ENNReal.toReal_nonneg
    change _ = x ^ 2 - y ^ 2 at hc
    nlinarith
  rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring]
  refine le_trans (mul_le_mul_of_nonneg_left (show x + y ≤ 2 * x by linarith)
    (sub_nonneg.2 hxy)) ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hdiff) (by positivity)

theorem scaled_transport [InnerProductSpace ℝ H] [CompleteSpace H]
    (hm : m ≤ m₀)
    (hV : MemLp V 2 μ) (hU : U =ᵐ[μ] μ[V | m]) (c : H) (n : ℕ) (Ωn : ℝ)
    (hcost : (∫ ω, ‖Real.sqrt n • (U ω - c) - Real.sqrt n • (V ω - c)‖ ^ 2 ∂μ) = Ωn) :
    let Z := fun ω ↦ Real.sqrt n • (U ω - c)
    let Z' := fun ω ↦ Real.sqrt n • (V ω - c)
    let C := quadraticTransportSq (μ.map Z) (μ.map Z')
    let σ := Real.sqrt (∫ ω, ‖Z' ω‖ ^ 2 ∂μ)
    let W := Real.sqrt C.toReal
    C ≠ ∞ ∧ W ^ 2 ≤ Ωn ∧ Ωn ≤ 2 * σ * W := by
  have hU₂ : MemLp U 2 μ := (hV.condExp (by norm_num)).ae_eq hU.symm
  have hZ : MemLp (fun ω ↦ Real.sqrt n • (U ω - c)) 2 μ :=
    (hU₂.sub (memLp_const c)).const_smul _
  have hZ' : MemLp (fun ω ↦ Real.sqrt n • (V ω - c)) 2 μ :=
    (hV.sub (memLp_const c)).const_smul _
  rw [← hcost]
  exact transport_of_cost_identity hZ hZ' (scaled_cost hm hV hU c n)

theorem freeze_sharp [NormedSpace ℝ H] (hV : MemLp V 2 μ) {c : H}
    (hu : U =ᵐ[μ] fun _ ↦ c) (n : ℕ) {τ : ℝ}
    (hτ : (∫ ω, ‖V ω - c‖ ^ 2 ∂μ) = τ) :
    let Z := fun ω ↦ Real.sqrt n • (U ω - c)
    let Z' := fun ω ↦ Real.sqrt n • (V ω - c)
    let C := quadraticTransportSq (μ.map Z) (μ.map Z')
    C = ENNReal.ofReal (n * τ) ∧
      (0 < n * τ → ∀ b : ℝ, C.toReal ≤ b * (n * τ) → 1 ≤ b) := by
  have hz : (fun ω ↦ Real.sqrt n • (U ω - c)) =ᵐ[μ] 0 := by
    filter_upwards [hu] with ω hω
    simp [hω]
  have hv : MemLp (fun ω ↦ Real.sqrt n • (V ω - c)) 2 μ :=
    (hV.sub (memLp_const c)).const_smul _
  have he := quadraticTransportSq_zero hv hz
  simp_rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg n),
    integral_const_mul, hτ] at he
  refine ⟨he, fun hpos b hb ↦ ?_⟩
  rw [he, ENNReal.toReal_ofReal hpos.le] at hb
  exact le_of_mul_le_mul_right (by rwa [one_mul]) hpos

theorem transport_tendsto_zero_iff {W r σ : ℕ → ℝ} {B : ℝ}
    (hw : ∀ n, 0 ≤ W n) (hl : ∀ n, W n ^ 2 ≤ r n) (hu : ∀ n, r n ≤ 2 * σ n * W n)
    (hb : ∀ n, σ n ≤ B) :
    Tendsto W atTop (𝓝 0) ↔ Tendsto r atTop (𝓝 0) := by
  constructor
  · intro h
    have ht := h.const_mul (2 * B)
    rw [mul_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n ↦ (sq_nonneg _).trans (hl n)) (fun n ↦ (hu n).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb n) (by norm_num)) (hw n)))
  · intro h
    have ht := h.sqrt
    rw [Real.sqrt_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht hw fun n ↦ ?_
    simpa only [Real.sqrt_sq (hw n)] using Real.sqrt_le_sqrt (hl n)

omit [IsProbabilityMeasure μ] in
theorem transport_in_measure_iff {W r σ : ℕ → Ω → ℝ}
    (hw : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ W n ω)
    (hl : ∀ n, ∀ᵐ ω ∂μ, W n ω ^ 2 ≤ r n ω)
    (hu : ∀ n, ∀ᵐ ω ∂μ, r n ω ≤ 2 * σ n ω * W n ω)
    (hb : ∀ δ : ℝ≥0∞, 0 < δ → ∃ B : ℝ, 0 < B ∧
      ∀ᶠ n in atTop, μ {ω | B < σ n ω} ≤ δ) :
    TendstoInMeasure μ W atTop 0 ↔ TendstoInMeasure μ r atTop 0 := by
  simp only [tendstoInMeasure_iff_norm, Pi.zero_apply, sub_zero, Real.norm_eq_abs,
    ENNReal.tendsto_nhds_zero]
  constructor
  · intro ht ε hε δ hδ
    obtain ⟨B, hb₀, hb₁⟩ := hb (δ / 2) (ENNReal.half_pos hδ.ne')
    filter_upwards [hb₁, ht (ε / (2 * B)) (by positivity) (δ / 2)
      (ENNReal.half_pos hδ.ne')] with n hn h
    refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans
      ((add_le_add hn h).trans_eq (ENNReal.add_halves _)))
    filter_upwards [hw n, hl n, hu n] with ω hw₀ hl₀ hu₀
    change ε ≤ |r n ω| → B < σ n ω ∨ ε / (2 * B) ≤ |W n ω|
    rw [abs_of_nonneg ((sq_nonneg _).trans hl₀), abs_of_nonneg hw₀]
    intro hε₀
    refine or_iff_not_imp_left.2 fun hσ ↦ (div_le_iff₀' (by positivity)).2 ?_
    exact (hε₀.trans hu₀).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_of_not_gt hσ) (by norm_num)) hw₀)
  · intro ht ε hε δ hδ
    filter_upwards [ht (ε ^ 2) (by positivity) δ hδ] with n hn
    refine le_trans (measure_mono_ae ?_) hn
    filter_upwards [hl n] with ω h
    intro hε₀
    have hsq := pow_le_pow_left₀ hε.le hε₀ 2
    rw [sq_abs] at hsq
    exact (hsq.trans h).trans (le_abs_self _)

end HilbertCoupling
end CovarianceLoss

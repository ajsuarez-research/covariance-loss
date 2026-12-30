import CovarianceLoss.TransportRegion.LineBound
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic















open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.HilbertCoupling
open scoped ENNReal

namespace CovarianceLoss.TransportRegion

 
noncomputable def signLevel (b v : ℝ) : ℝ := if 0 < v then b else -b

theorem signLevel_of_pos {b v : ℝ} (h : 0 < v) : signLevel b v = b := ite_eq_left h

theorem signLevel_of_nonpos {b v : ℝ} (h : v ≤ 0) : signLevel b v = -b := ite_eq_right (not_lt.2 h)

theorem measurable_signLevel (b : ℝ) : Measurable (signLevel b) :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

theorem abs_signLevel {b : ℝ} (hb : 0 ≤ b) (v : ℝ) : |signLevel b v| = b := by
  unfold signLevel
  split_ifs
  · exact abs_of_nonneg hb
  · rw [abs_neg, abs_of_nonneg hb]

theorem signLevel_sub_sq {b : ℝ} (v : ℝ) : (signLevel b v - v) ^ 2 = (b - |v|) ^ 2 := by
  unfold signLevel
  split_ifs with h
  · rw [abs_of_pos h]
  · rw [abs_of_nonpos (not_lt.1 h)]
    ring

section Sign

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {V : Ω → ℝ}




theorem sign_coupling_cost (hV : MemLp V 2 μ) {b : ℝ} (hb : 0 ≤ b) :
    quadraticTransportSq (μ.map fun ω ↦ signLevel b (V ω)) (μ.map V) =
      ENNReal.ofReal (∫ ω, (signLevel b (V ω) - V ω) ^ 2 ∂μ) := by
  have hVm := hV.aestronglyMeasurable.aemeasurable
  have hUm : AEMeasurable (fun ω ↦ signLevel b (V ω)) μ :=
    (measurable_signLevel b).comp_aemeasurable hVm
  have hU : MemLp (fun ω ↦ signLevel b (V ω)) 2 μ :=
    MemLp.of_bound hUm.aestronglyMeasurable b (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_signLevel hb])
  refine le_antisymm ((quadraticTransportSq_upper hU hV).trans_eq ?_) ?_
  · simp only [Real.norm_eq_abs, sq_abs]
  · refine le_iInf fun π ↦ le_iInf fun hπ ↦ le_iInf fun hπ₁ ↦ le_iInf fun hπ₂ ↦ ?_
    have hId (ν : Measure ℝ) : AEStronglyMeasurable (id : ℝ → ℝ) ν :=
      measurable_id.stronglyMeasurable.aestronglyMeasurable
    have hf : MemLp Prod.fst 2 π := by
      have h : MemLp id 2 (π.map Prod.fst) := by
        rw [hπ₁, memLp_map_measure_iff (hId _) hUm]
        exact hU
      exact h.comp_of_map measurable_fst.aemeasurable
    have hg : MemLp Prod.snd 2 π := by
      have h : MemLp id 2 (π.map Prod.snd) := by
        rw [hπ₂, memLp_map_measure_iff (hId _) hVm]
        exact hV
      exact h.comp_of_map measurable_snd.aemeasurable
    have hker : ∀ᵐ z ∂π, |z.1| = b := by
      have h' : ∀ᵐ u ∂π.map Prod.fst, |u| = b := by
        rw [hπ₁]
        exact (ae_map_iff hUm (measurableSet_eq_fun continuous_abs.measurable measurable_const)).2
          (ae_of_all _ fun ω ↦ abs_signLevel hb _)
      exact ae_of_ae_map measurable_fst.aemeasurable h'
    have hc : Continuous fun v : ℝ ↦ (b - |v|) ^ 2 := by fun_prop
    have i₁ : Integrable (fun z : ℝ × ℝ ↦ (b - |z.2|) ^ 2) π := by
      have h := ((memLp_const b).sub hg.norm).integrable_sq
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using h
    have i₂ := (hf.sub hg).norm.integrable_sq
    simp only [Pi.sub_apply] at i₂
    rw [squared_cost_integral hf hg]
    simp_rw [signLevel_sub_sq]
    rw [← integral_snd_coupling hπ₂ hVm hc]
    refine ENNReal.ofReal_le_ofReal (integral_mono_ae i₁ i₂ (hker.mono fun z hz ↦ ?_))
    change (b - |z.2|) ^ 2 ≤ ‖z.1 - z.2‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs, ← hz]
    exact sq_le_sq.2 (abs_abs_sub_abs_le_abs_sub z.1 z.2)

end Sign

section Uniform

 
noncomputable def uniformSym : Measure ℝ := (2⁻¹ : ℝ≥0∞) • volume.restrict (Set.Icc (-1) 1)

instance isProbabilityMeasure_uniformSym : IsProbabilityMeasure uniformSym := by
  refine ⟨?_⟩
  rw [uniformSym, smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Icc, smul_eq_mul, show (1 : ℝ) - -1 = 2 by norm_num, ENNReal.ofReal_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem uniformSym_ae_mem : ∀ᵐ x ∂uniformSym, x ∈ Set.Icc (-1 : ℝ) 1 :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

theorem setIntegral_uniformSym_pos (f : ℝ → ℝ) :
    (∫ x in Set.Ioi 0, f x ∂uniformSym) = 2⁻¹ * ∫ x in (0 : ℝ)..1, f x := by
  have hs : Set.Ioi (0 : ℝ) ∩ Set.Icc (-1) 1 = Set.Ioc 0 1 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, by linarith, h.2⟩⟩
  rw [uniformSym, Measure.restrict_smul, Measure.restrict_restrict measurableSet_Ioi, hs,
    integral_smul_measure, intervalIntegral.integral_of_le zero_le_one, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul]

theorem setIntegral_uniformSym_nonpos (f : ℝ → ℝ) :
    (∫ x in Set.Iic 0, f x ∂uniformSym) = 2⁻¹ * ∫ x in (-1 : ℝ)..0, f x := by
  have hs : Set.Iic (0 : ℝ) ∩ Set.Icc (-1) 1 = Set.Icc (-1) 0 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, by linarith⟩⟩
  rw [uniformSym, Measure.restrict_smul, Measure.restrict_restrict measurableSet_Iic, hs,
    integral_smul_measure, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0), ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul]

 
theorem integral_uniformSym_split {f g₁ g₂ : ℝ → ℝ} (hf : Integrable f uniformSym)
    (h₁ : ∀ x, 0 < x → f x = g₁ x) (h₂ : ∀ x, x ≤ 0 → f x = g₂ x) :
    (∫ x, f x ∂uniformSym) =
      2⁻¹ * (∫ x in (0 : ℝ)..1, g₁ x) + 2⁻¹ * ∫ x in (-1 : ℝ)..0, g₂ x := by
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hf, Set.compl_Ioi,
    setIntegral_congr_fun measurableSet_Ioi (fun x (hx : x ∈ Set.Ioi (0 : ℝ)) ↦ h₁ x hx),
    setIntegral_congr_fun measurableSet_Iic (fun x (hx : x ∈ Set.Iic (0 : ℝ)) ↦ h₂ x hx),
    setIntegral_uniformSym_pos, setIntegral_uniformSym_nonpos]

 
theorem integral_quadratic (a b c₀ c₁ c₂ : ℝ) :
    (∫ x in a..b, (c₀ + c₁ * x + c₂ * x ^ 2)) =
      c₀ * (b - a) + c₁ * ((b ^ 2 - a ^ 2) / 2) + c₂ * ((b ^ 3 - a ^ 3) / 3) := by
  have h₁ : IntervalIntegrable (fun x : ℝ ↦ c₀ + c₁ * x) volume a b :=
    (by fun_prop : Continuous fun x : ℝ ↦ c₀ + c₁ * x).intervalIntegrable a b
  have h₂ : IntervalIntegrable (fun x : ℝ ↦ c₂ * x ^ 2) volume a b :=
    (by fun_prop : Continuous fun x : ℝ ↦ c₂ * x ^ 2).intervalIntegrable a b
  have h₃ : IntervalIntegrable (fun _ : ℝ ↦ c₀) volume a b := intervalIntegrable_const
  have h₄ : IntervalIntegrable (fun x : ℝ ↦ c₁ * x) volume a b :=
    (by fun_prop : Continuous fun x : ℝ ↦ c₁ * x).intervalIntegrable a b
  rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_add h₃ h₄,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow, smul_eq_mul]
  norm_num
  ring

theorem memLp_id_uniformSym : MemLp (id : ℝ → ℝ) 2 uniformSym :=
  MemLp.of_bound aestronglyMeasurable_id 1 (uniformSym_ae_mem.mono fun x hx ↦ by
    rw [id, Real.norm_eq_abs, abs_le]
    exact hx)

theorem memLp_signLevel_uniformSym (b : ℝ) : MemLp (signLevel b) 2 uniformSym :=
  MemLp.of_bound (measurable_signLevel b).aestronglyMeasurable |b| (ae_of_all _ fun x ↦ by
    unfold signLevel
    split_ifs
    · rw [Real.norm_eq_abs]
    · rw [Real.norm_eq_abs, abs_neg])

 
theorem threshold_atoms :
    (∫ x in Set.Ioi 0, (signLevel (1 / 2) x - x) ∂uniformSym) = 0 ∧
      (∫ x in Set.Iic 0, (signLevel (1 / 2) x - x) ∂uniformSym) = 0 := by
  constructor
  · rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x ↦ 1 / 2 + -1 * x + 0 * x ^ 2)
      (fun x hx ↦ by simp only [signLevel_of_pos hx]; ring), setIntegral_uniformSym_pos,
      integral_quadratic]
    norm_num
  · rw [setIntegral_congr_fun measurableSet_Iic (g := fun x ↦ -(1 / 2) + -1 * x + 0 * x ^ 2)
      (fun x hx ↦ by simp only [signLevel_of_nonpos hx]; ring), setIntegral_uniformSym_nonpos,
      integral_quadratic]
    norm_num



theorem threshold_condExp :
    signLevel (1 / 2) =ᵐ[uniformSym]
      uniformSym[id | MeasurableSpace.comap (fun x : ℝ ↦ decide (0 < x)) inferInstance] := by
  have hfm : Measurable fun x : ℝ ↦ decide (0 < x) := by
    refine measurable_to_bool ?_
    have h : (fun x : ℝ ↦ decide (0 < x)) ⁻¹' {true} = Set.Ioi 0 := by
      ext x
      simp
    rw [h]
    exact measurableSet_Ioi
  have hV : Integrable (fun x : ℝ ↦ x) uniformSym :=
    memLp_id_uniformSym.integrable (by norm_num)
  have hU := (memLp_signLevel_uniformSym (1 / 2)).integrable (by norm_num)
  have hUV : Integrable (fun x ↦ signLevel (1 / 2) x - x) uniformSym := hU.sub hV
  obtain ⟨a₁, a₂⟩ := threshold_atoms
  refine ae_eq_condExp_of_forall_setIntegral_eq hfm.comap_le hV (fun s _ _ ↦ hU.integrableOn)
    (fun s hs _ ↦ ?_) ?_
  · obtain ⟨t, -, rfl⟩ := hs
    have key : (∫ x in (fun x : ℝ ↦ decide (0 < x)) ⁻¹' t,
        (signLevel (1 / 2) x - x) ∂uniformSym) = 0 := by
      by_cases h₁ : true ∈ t <;> by_cases h₂ : false ∈ t
      · have e : (fun x : ℝ ↦ decide (0 < x)) ⁻¹' t = Set.univ := by
          ext x
          by_cases hx : 0 < x <;> simp [hx, h₁, h₂]
        rw [e, setIntegral_univ, ← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hUV,
          Set.compl_Ioi, a₁, a₂, add_zero]
      · have e : (fun x : ℝ ↦ decide (0 < x)) ⁻¹' t = Set.Ioi 0 := by
          ext x
          by_cases hx : 0 < x <;> simp [hx, h₁, h₂]
        rw [e, a₁]
      · have e : (fun x : ℝ ↦ decide (0 < x)) ⁻¹' t = Set.Iic 0 := by
          ext x
          by_cases hx : 0 < x <;> simp [hx, h₁, h₂, not_lt.1]
        rw [e, a₂]
      · have e : (fun x : ℝ ↦ decide (0 < x)) ⁻¹' t = ∅ := by
          ext x
          by_cases hx : 0 < x <;> simp [hx, h₁, h₂]
        rw [e, setIntegral_empty]
    rw [integral_sub hU.integrableOn hV.integrableOn, sub_eq_zero] at key
    exact key
  · have e : signLevel (1 / 2) =
        (fun c : Bool ↦ if c then (1 / 2 : ℝ) else -(1 / 2)) ∘ fun x : ℝ ↦ decide (0 < x) := by
      funext x
      simp [signLevel]
    rw [e]
    exact ((measurable_of_countable _).stronglyMeasurable.comp_measurable
      (comap_measurable _)).aestronglyMeasurable





theorem threshold_example :
    (signLevel (1 / 2) =ᵐ[uniformSym]
      uniformSym[id | MeasurableSpace.comap (fun x : ℝ ↦ decide (0 < x)) inferInstance]) ∧
    (∫ x, signLevel (1 / 2) x ∂uniformSym) = 0 ∧
    (∫ x, signLevel (1 / 2) x ^ 2 ∂uniformSym) = 1 / 4 ∧
    (∫ x, (x - signLevel (1 / 2) x) ∂uniformSym) = 0 ∧
    (∫ x, (x - signLevel (1 / 2) x) ^ 2 ∂uniformSym) = 1 / 12 ∧
    quadraticTransportSq (uniformSym.map (signLevel (1 / 2))) (uniformSym.map id) =
      ENNReal.ofReal (1 / 12) := by
  have hV := memLp_id_uniformSym
  have hU := memLp_signLevel_uniformSym (1 / 2)
  have hW : MemLp (fun x ↦ x - signLevel (1 / 2) x) 2 uniformSym := hV.sub hU
  have r₁ : (∫ x, signLevel (1 / 2) x ∂uniformSym) = 0 := by
    rw [integral_uniformSym_split (hU.integrable (by norm_num))
      (g₁ := fun x ↦ 1 / 2 + 0 * x + 0 * x ^ 2) (g₂ := fun x ↦ -(1 / 2) + 0 * x + 0 * x ^ 2)
      (fun x hx ↦ by simp only [signLevel_of_pos hx]; ring)
      (fun x hx ↦ by simp only [signLevel_of_nonpos hx]; ring), integral_quadratic,
      integral_quadratic]
    norm_num
  have r₂ : (∫ x, signLevel (1 / 2) x ^ 2 ∂uniformSym) = 1 / 4 := by
    rw [integral_uniformSym_split hU.integrable_sq
      (g₁ := fun x ↦ 1 / 4 + 0 * x + 0 * x ^ 2) (g₂ := fun x ↦ 1 / 4 + 0 * x + 0 * x ^ 2)
      (fun x hx ↦ by simp only [signLevel_of_pos hx]; ring)
      (fun x hx ↦ by simp only [signLevel_of_nonpos hx]; ring), integral_quadratic,
      integral_quadratic]
    norm_num
  have r₃ : (∫ x, (x - signLevel (1 / 2) x) ∂uniformSym) = 0 := by
    rw [integral_uniformSym_split (hW.integrable (by norm_num))
      (g₁ := fun x ↦ -(1 / 2) + 1 * x + 0 * x ^ 2) (g₂ := fun x ↦ 1 / 2 + 1 * x + 0 * x ^ 2)
      (fun x hx ↦ by simp only [signLevel_of_pos hx]; ring)
      (fun x hx ↦ by simp only [signLevel_of_nonpos hx]; ring), integral_quadratic,
      integral_quadratic]
    norm_num
  have r₄ : (∫ x, (x - signLevel (1 / 2) x) ^ 2 ∂uniformSym) = 1 / 12 := by
    rw [integral_uniformSym_split hW.integrable_sq
      (g₁ := fun x ↦ 1 / 4 + -1 * x + 1 * x ^ 2) (g₂ := fun x ↦ 1 / 4 + 1 * x + 1 * x ^ 2)
      (fun x hx ↦ by simp only [signLevel_of_pos hx]; ring)
      (fun x hx ↦ by simp only [signLevel_of_nonpos hx]; ring), integral_quadratic,
      integral_quadratic]
    norm_num
  refine ⟨threshold_condExp, r₁, r₂, r₃, r₄, ?_⟩
  refine (sign_coupling_cost (V := id) hV (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans ?_
  rw [← r₄]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    simp only [id]
    ring)

end Uniform

end CovarianceLoss.TransportRegion

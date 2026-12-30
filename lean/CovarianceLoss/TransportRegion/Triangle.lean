import CovarianceLoss.TransportSymmetry
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Disintegration.StandardBorel











open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace CovarianceLoss.TransportRegion

variable {H : Type*} [MeasurableSpace H] [PseudoEMetricSpace H] [OpensMeasurableSpace H]
  [SecondCountableTopology H]

 
theorem quadraticTransportSq_comm (P Q : Measure H) :
    quadraticTransportSq P Q = quadraticTransportSq Q P := by
  exact CovarianceLoss.quadraticTransportSq_comm_of_opensMeasurable P Q

variable [StandardBorelSpace H] [Nonempty H]



theorem glued_cost {P Q S : Measure H} (π θ : Measure (H × H)) [IsProbabilityMeasure π]
    [IsProbabilityMeasure θ] (hπ₁ : π.map Prod.fst = P) (hπ₂ : π.map Prod.snd = Q)
    (hθ₁ : θ.map Prod.fst = Q) (hθ₂ : θ.map Prod.snd = S) :
    quadraticTransportSq P S ^ (2 : ℝ)⁻¹ ≤
      (∫⁻ z, edist z.1 z.2 ^ 2 ∂π) ^ (2 : ℝ)⁻¹ + (∫⁻ z, edist z.1 z.2 ^ 2 ∂θ) ^ (2 : ℝ)⁻¹ := by
  have hQ : IsProbabilityMeasure Q := hπ₂ ▸ inferInstance
  let κ : Kernel H H := θ.condKernel
  have hθ : Q ⊗ₘ κ = θ := by
    rw [← hθ₁]
    exact θ.disintegrate θ.condKernel
  let κ' : Kernel (H × H) H := κ.comap Prod.snd measurable_snd
  let Γ : Measure ((H × H) × H) := π ⊗ₘ κ'
  let g : (H × H) × H → H × H := fun t ↦ (t.1.1, t.2)
  have hg : Measurable g := by fun_prop
  have hcomp : κ' ∘ₘ π = S := by
    have hS : κ ∘ₘ Q = S := by
      rw [← hθ₂, ← hθ]
      exact (Measure.snd_compProd Q κ).symm
    rw [← hS, ← hπ₂]
    ext s hs
    rw [Measure.bind_apply hs κ'.aemeasurable, Measure.bind_apply hs κ.aemeasurable,
      lintegral_map (κ.measurable_coe hs) measurable_snd]
    rfl
  have h₁ : (Γ.map g).map Prod.fst = P := by
    rw [Measure.map_map measurable_fst hg, ← hπ₁]
    have hf : Γ.map Prod.fst = π := Measure.fst_compProd π κ'
    rw [← hf, Measure.map_map measurable_fst measurable_fst]
    rfl
  have h₂ : (Γ.map g).map Prod.snd = S := by
    rw [Measure.map_map measurable_snd hg, ← hcomp]
    exact Measure.snd_compProd π κ'
  have c₁ : ∫⁻ t, edist t.1.1 t.1.2 ^ 2 ∂Γ = ∫⁻ z, edist z.1 z.2 ^ 2 ∂π := by
    rw [Measure.lintegral_compProd (by fun_prop)]
    simp
  have c₂ : ∫⁻ t, edist t.1.2 t.2 ^ 2 ∂Γ = ∫⁻ z, edist z.1 z.2 ^ 2 ∂θ := by
    have hm : Measurable fun y : H ↦ ∫⁻ b, edist y b ^ 2 ∂κ y :=
      Measurable.lintegral_kernel_prod_right' (f := fun z : H × H ↦ edist z.1 z.2 ^ 2)
        (by fun_prop)
    rw [Measure.lintegral_compProd (by fun_prop), ← hθ, Measure.lintegral_compProd (by fun_prop),
      ← hπ₂, lintegral_map hm measurable_snd]
    rfl
  have hc : quadraticTransportSq P S ≤ ∫⁻ t, edist t.1.1 t.2 ^ 2 ∂Γ := by
    refine iInf_le_of_le (Γ.map g) <|
      iInf_le_of_le inferInstance <|
      iInf_le_of_le h₁ <| iInf_le_of_le h₂ ?_
    rw [lintegral_map (by fun_prop) hg]
  have hm := ENNReal.lintegral_Lp_add_le (μ := Γ) (p := 2)
    (f := fun t ↦ edist t.1.1 t.1.2) (g := fun t ↦ edist t.1.2 t.2)
    (by fun_prop) (by fun_prop) (by norm_num)
  simp only [ENNReal.rpow_two, Pi.add_apply, one_div, c₁, c₂] at hm
  refine le_trans (ENNReal.rpow_le_rpow (hc.trans (lintegral_mono fun t ↦ ?_)) (by norm_num)) hm
  exact pow_le_pow_left (edist_triangle _ _ _) 2

 
theorem quadraticTransportSq_triangle (P Q S : Measure H) :
    quadraticTransportSq P S ^ (2 : ℝ)⁻¹ ≤
      quadraticTransportSq P Q ^ (2 : ℝ)⁻¹ + quadraticTransportSq Q S ^ (2 : ℝ)⁻¹ := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have step : ∀ (θ : Measure (H × H)) [IsProbabilityMeasure θ], θ.map Prod.fst = Q →
      θ.map Prod.snd = S → quadraticTransportSq P S ^ (2 : ℝ)⁻¹ ≤
        quadraticTransportSq P Q ^ (2 : ℝ)⁻¹ + (∫⁻ z, edist z.1 z.2 ^ 2 ∂θ) ^ (2 : ℝ)⁻¹ := by
    intro θ _ hθ₁ hθ₂
    rw [← tsub_le_iff_right, ENNReal.le_rpow_inv_iff h2]
    refine le_iInf fun π ↦ le_iInf fun _ ↦ le_iInf fun hπ₁ ↦ le_iInf fun hπ₂ ↦ ?_
    rw [← ENNReal.le_rpow_inv_iff h2, tsub_le_iff_right]
    exact glued_cost π θ hπ₁ hπ₂ hθ₁ hθ₂
  rw [← tsub_le_iff_left, ENNReal.le_rpow_inv_iff h2]
  refine le_iInf fun θ ↦ le_iInf fun _ ↦ le_iInf fun hθ₁ ↦ le_iInf fun hθ₂ ↦ ?_
  rw [← ENNReal.le_rpow_inv_iff h2, tsub_le_iff_left]
  exact step θ hθ₁ hθ₂

 
theorem sqrt_transport_triangle {P Q S : Measure H} (hPQ : quadraticTransportSq P Q ≠ ∞)
    (hQS : quadraticTransportSq Q S ≠ ∞) :
    quadraticTransportSq P S ≠ ∞ ∧
      Real.sqrt (quadraticTransportSq P S).toReal ≤
        Real.sqrt (quadraticTransportSq P Q).toReal +
          Real.sqrt (quadraticTransportSq Q S).toReal := by
  have h := quadraticTransportSq_triangle P Q S
  have hp : (0 : ℝ) ≤ 2⁻¹ := by norm_num
  have hr : quadraticTransportSq P Q ^ (2 : ℝ)⁻¹ + quadraticTransportSq Q S ^ (2 : ℝ)⁻¹ ≠ ∞ :=
    ENNReal.add_ne_top.2
      ⟨ENNReal.rpow_ne_top_of_nonneg hp hPQ, ENNReal.rpow_ne_top_of_nonneg hp hQS⟩
  have hfin : quadraticTransportSq P S ≠ ∞ := by
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at h
    exact hr (top_le_iff.1 h)
  refine ⟨hfin, ?_⟩
  have key : ∀ x : ℝ≥0∞, Real.sqrt x.toReal = (x ^ (2 : ℝ)⁻¹).toReal := fun x ↦ by
    rw [Real.sqrt_eq_rpow, one_div, ENNReal.toReal_rpow]
  rw [key, key, key, ← ENNReal.toReal_add (ENNReal.rpow_ne_top_of_nonneg hp hPQ)
    (ENNReal.rpow_ne_top_of_nonneg hp hQS)]
  exact ENNReal.toReal_mono hr h

end CovarianceLoss.TransportRegion

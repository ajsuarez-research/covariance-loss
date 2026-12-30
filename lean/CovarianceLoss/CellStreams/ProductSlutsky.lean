import CovarianceLoss.CellStreams.LabelPath
import CovarianceLoss.CellStreams.ProcessTerminal















namespace CovarianceLoss.CellStreams

open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace

universe v

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {J : Type v} [Fintype J]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H]

section Fixed

variable (μ : Measure Ω₁) [IsProbabilityMeasure μ] (ν : J → Measure Ω₂)
  [∀ j, IsProbabilityMeasure (ν j)] {D : Ω₁ → H} {Z : J → Ω₂ → H} (hD : Measurable D)
  (hZ : ∀ j, Measurable (Z j))
include hD hZ

 
theorem charFun_map_add_sum (v : J → ℝ) (u : H) :
    charFun ((μ.prod (Measure.infinitePi ν)).map fun q => D q.1 + ∑ j, v j • Z j (q.2 j)) u =
      charFun (μ.map D) u * ∏ j, charFun ((ν j).map (Z j)) (v j • u) := by
  have hF : Measurable fun y : J → Ω₂ => ∑ j, v j • Z j (y j) :=
    Finset.measurable_fun_sum _ fun j _ =>
      ((hZ j).comp (measurable_pi_apply j)).const_smul (v j)
  have hZ' : Measurable fun (y : J → Ω₂) j => Z j (y j) :=
    Measurable.of_eval fun j => (hZ j).comp (measurable_pi_apply j)
  have hS : Measurable fun z : J → H => ∑ j, v j • z j :=
    Finset.measurable_fun_sum _ fun j _ => (measurable_pi_apply j).const_smul (v j)
  have h1 : (μ.prod (Measure.infinitePi ν)).map (fun q => D q.1 + ∑ j, v j • Z j (q.2 j)) =
      (μ.map D) ∗ ((Measure.infinitePi ν).map fun y => ∑ j, v j • Z j (y j)) := by
    rw [Measure.conv, Measure.map_prod_map _ _ hD hF, Measure.map_map measurable_add
      (hD.prodMap hF)]
    rfl
  have h2 : (Measure.infinitePi ν).map (fun y => ∑ j, v j • Z j (y j)) =
      (Measure.pi fun j => (ν j).map (Z j)).map fun z => ∑ j, v j • z j := by
    rw [Measure.infinitePi_eq_pi, ← Measure.pi_map_pi fun j => (hZ j).aemeasurable,
      Measure.map_map hS hZ']
    rfl
  rw [h1, charFun_conv]
  congr 1
  rw [h2]
  exact charFun_map_weighted_sum (fun j => ((ν j).map (Z j)).toProbabilityMeasure) v u



theorem norm_charFun_sub_le_of_weights {V : J → Ω₁ → ℝ} (hV : ∀ j, Measurable (V j)) (v : J → ℝ)
    (hVi : ∀ j, Integrable (fun ω => V j ω - v j) μ) (hZi : ∀ j, Integrable (Z j) (ν j)) (u : H) :
    ‖charFun ((μ.prod (Measure.infinitePi ν)).map fun q => D q.1 + ∑ j, V j q.1 • Z j (q.2 j)) u -
        charFun ((μ.prod (Measure.infinitePi ν)).map fun q => D q.1 + ∑ j, v j • Z j (q.2 j)) u‖ ≤
      ∑ j, (∫ ω, |V j ω - v j| ∂μ) * ((∫ y, ‖Z j y‖ ∂ν j) * ‖u‖) := by
  have hm {W : J → Ω₁ → ℝ} (hW : ∀ j, Measurable (W j)) :
      Measurable fun q : Ω₁ × (J → Ω₂) => D q.1 + ∑ j, W j q.1 • Z j (q.2 j) :=
    (hD.comp measurable_fst).add (Finset.measurable_fun_sum _ fun j _ =>
      ((hW j).comp measurable_fst).smul
        ((hZ j).comp ((measurable_pi_apply j).comp measurable_snd)))
  have hv := hm (W := fun j _ => v j) fun j => measurable_const
  have hZe (j : J) : Integrable (fun y : J → Ω₂ => ‖Z j (y j)‖ * ‖u‖) (Measure.infinitePi ν) :=
    ((measurePreserving_eval_infinitePi ν j).integrable_comp_of_integrable (hZi j)).norm.mul_const _
  have hZu (j : J) : Integrable (fun y : J → Ω₂ => ⟪Z j (y j), u⟫) (Measure.infinitePi ν) :=
    ((measurePreserving_eval_infinitePi ν j).integrable_comp_of_integrable (hZi j)).inner_const u
  have hZI (j : J) : ∫ y : J → Ω₂, ‖Z j (y j)‖ * ‖u‖ ∂Measure.infinitePi ν =
      (∫ y, ‖Z j y‖ ∂ν j) * ‖u‖ := by
    rw [integral_mul_const]
    congr 1
    have h1 := (measurePreserving_eval_infinitePi ν j).map_eq
    rw [← h1, integral_map (measurable_pi_apply j).aemeasurable
      ((hZ j).norm.aestronglyMeasurable)]
  have hd (q : Ω₁ × (J → Ω₂)) : ⟪D q.1 + ∑ j, V j q.1 • Z j (q.2 j), u⟫ -
      ⟪D q.1 + ∑ j, v j • Z j (q.2 j), u⟫ = ∑ j, (V j q.1 - v j) * ⟪Z j (q.2 j), u⟫ := by
    rw [← inner_sub_left, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sub_smul, real_inner_smul_left]
  have hi (j : J) : Integrable (fun q : Ω₁ × (J → Ω₂) => (V j q.1 - v j) * ⟪Z j (q.2 j), u⟫)
      (μ.prod (Measure.infinitePi ν)) := (hVi j).mul_prod (hZu j)
  have hi' (j : J) : Integrable (fun q : Ω₁ × (J → Ω₂) => |V j q.1 - v j| * (‖Z j (q.2 j)‖ * ‖u‖))
      (μ.prod (Measure.infinitePi ν)) := (hVi j).abs.mul_prod (hZe j)
  rw [charFun_apply, charFun_apply, integral_map (hm hV).aemeasurable (by fun_prop),
    integral_map hv.aemeasurable (by fun_prop)]
  refine (norm_integral_cexp_sub_le ((hm hV).inner_const).aemeasurable
    (hv.inner_const).aemeasurable ?_).trans ?_
  · simp only [hd]
    exact integrable_finsetSum _ fun j _ => hi j
  · simp only [hd]
    calc ∫ q, |∑ j, (V j q.1 - v j) * ⟪Z j (q.2 j), u⟫| ∂μ.prod (Measure.infinitePi ν)
        ≤ ∫ q, ∑ j, |V j q.1 - v j| * (‖Z j (q.2 j)‖ * ‖u‖) ∂μ.prod (Measure.infinitePi ν) := by
          refine integral_mono (integrable_finsetSum _ fun j _ => hi j).abs
            (integrable_finsetSum _ fun j _ => hi' j) fun q => ?_
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ = ∑ j, (∫ ω, |V j ω - v j| ∂μ) * ((∫ y, ‖Z j y‖ ∂ν j) * ‖u‖) := by
          rw [integral_finsetSum _ fun j _ => hi' j]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hZI j]
          exact integral_prod_mul (μ := μ) (ν := Measure.infinitePi ν) (fun ω => |V j ω - v j|)
            fun y : J → Ω₂ => ‖Z j (y j)‖ * ‖u‖

end Fixed






theorem tendsto_charFun_slutsky {μ : ℕ → Measure Ω₁} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : ℕ → J → Measure Ω₂} [∀ n j, IsProbabilityMeasure (ν n j)] {D : ℕ → Ω₁ → H}
    {V : ℕ → J → Ω₁ → ℝ} {Z : ℕ → J → Ω₂ → H} (hD : ∀ n, Measurable (D n))
    (hV : ∀ n j, Measurable (V n j)) (hZ : ∀ n j, Measurable (Z n j)) {v : J → ℝ}
    (hVi : ∀ n j, Integrable (fun ω => V n j ω - v j) (μ n))
    (hZi : ∀ n j, Integrable (Z n j) (ν n j))
    (hV0 : ∀ j, Tendsto (fun n => ∫ ω, |V n j ω - v j| ∂μ n) atTop (𝓝 0)) {C : ℝ}
    (hZC : ∀ n j, ∫ y, ‖Z n j y‖ ∂ν n j ≤ C) {u : H} {φD : ℂ} {φ : J → ℂ}
    (h1 : Tendsto (fun n => charFun ((μ n).map (D n)) u) atTop (𝓝 φD))
    (h2 : ∀ j, Tendsto (fun n => charFun ((ν n j).map (Z n j)) (v j • u)) atTop (𝓝 (φ j))) :
    Tendsto (fun n => charFun (((μ n).prod (Measure.infinitePi (ν n))).map fun q =>
      D n q.1 + ∑ j, V n j q.1 • Z n j (q.2 j)) u) atTop (𝓝 (φD * ∏ j, φ j)) := by
  have h3 : Tendsto (fun n => charFun (((μ n).prod (Measure.infinitePi (ν n))).map fun q =>
      D n q.1 + ∑ j, v j • Z n j (q.2 j)) u) atTop (𝓝 (φD * ∏ j, φ j)) := by
    simp only [charFun_map_add_sum (μ _) (ν _) (hD _) (hZ _)]
    exact h1.mul (tendsto_finsetProd _ fun j _ => h2 j)
  have h4 : Tendsto (fun n => ∑ j, (∫ ω, |V n j ω - v j| ∂μ n) * (C * ‖u‖)) atTop (𝓝 0) := by
    have h5 := tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) =>
      (hV0 j).mul_const (C * ‖u‖)
    simpa using h5
  have h6 (n : ℕ) := (norm_charFun_sub_le_of_weights (μ n) (ν n) (hD n) (hZ n) (hV n) v (hVi n)
    (hZi n) u).trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hZC n j) (norm_nonneg u))
        (integral_nonneg fun _ => abs_nonneg _))
  have h7 := (squeeze_zero_norm h6 h4).add h3
  rw [zero_add] at h7
  refine h7.congr fun n => ?_
  ring

end CovarianceLoss.CellStreams

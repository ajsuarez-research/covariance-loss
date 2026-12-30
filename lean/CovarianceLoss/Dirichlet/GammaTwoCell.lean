import CovarianceLoss.Dirichlet.GammaChange
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

namespace CovarianceLoss.Dirichlet

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

noncomputable def gammaIndependentMeasure (a b : ℝ) : Measure GammaPlane :=
  Measure.pi ![gammaMeasure a 1, gammaMeasure b 1]

noncomputable def gammaBetaIndependentMeasure (a b : ℝ) : Measure GammaPlane :=
  Measure.pi ![gammaMeasure (a + b) 1, betaMeasure a b]

lemma gammaMeasure_Iic_eq_zero' {a r : ℝ} (_ha : 0 < a) (_hr : 0 < r) :
    gammaMeasure a r (Iic 0) = 0 := by
  rw [gammaMeasure, withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr (Iio_ae_eq_Iic (a := (0 : ℝ))).symm]
  exact lintegral_gammaPDF_of_nonpos le_rfl

noncomputable def gammaPairProdPDF (a b : ℝ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  gammaPDF a 1 z.1 * gammaPDF b 1 z.2

noncomputable def gammaBetaProdPDF (a b : ℝ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  gammaPDF (a + b) 1 z.1 * betaPDF a b z.2

lemma map_withDensity_comp' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {S : α → β} {D : β → ℝ≥0∞} (hS : Measurable S) (hD : Measurable D) :
    (μ.withDensity fun z => D (S z)).map S = (μ.map S).withDensity D := by
  ext B hB
  rw [Measure.map_apply hS hB, withDensity_apply _ (hS hB), withDensity_apply _ hB,
    setLIntegral_map hB hD hS]

lemma measurable_gammaPairProdPDF (a b : ℝ) : Measurable (gammaPairProdPDF a b) :=
  ((measurable_gammaPDFReal a 1).ennreal_ofReal.comp measurable_fst).mul
    ((measurable_gammaPDFReal b 1).ennreal_ofReal.comp measurable_snd)

lemma measurable_gammaBetaProdPDF (a b : ℝ) : Measurable (gammaBetaProdPDF a b) :=
  ((measurable_gammaPDFReal (a + b) 1).ennreal_ofReal.comp measurable_fst).mul
    ((measurable_betaPDFReal a b).ennreal_ofReal.comp measurable_snd)

lemma gammaIndependent_eq_withDensity (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    gammaIndependentMeasure a b = volume.withDensity (gammaPairPDF a b) := by
  let _ := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  let _ := isProbabilityMeasure_gammaMeasure hb zero_lt_one
  let e := MeasurableEquiv.finTwoArrow (α := ℝ)
  apply (MeasurableEquiv.map_measurableEquiv_injective e)
  have hlaw : Measure.map e (gammaIndependentMeasure a b) =
      (gammaMeasure a 1).prod (gammaMeasure b 1) :=
    (measurePreserving_finTwoArrow_vec (gammaMeasure a 1) (gammaMeasure b 1)).map_eq
  rw [hlaw]
  have hmap : Measure.map e (volume.withDensity (gammaPairProdPDF a b ∘ e)) =
      (Measure.map e volume).withDensity (gammaPairProdPDF a b) :=
    map_withDensity_comp' (volume : Measure GammaPlane)
      (S := e) (D := gammaPairProdPDF a b) e.measurable (measurable_gammaPairProdPDF a b)
  have hvol : Measure.map e (volume : Measure GammaPlane) = (volume : Measure (ℝ × ℝ)) :=
    (volume_preserving_finTwoArrow ℝ).map_eq
  rw [show gammaPairPDF a b = gammaPairProdPDF a b ∘ e from rfl, hmap, hvol]
  rw [gammaMeasure, gammaMeasure]
  have hprod := prod_withDensity (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (f := gammaPDF a 1) (g := gammaPDF b 1)
    (measurable_gammaPDFReal a 1).ennreal_ofReal
    (measurable_gammaPDFReal b 1).ennreal_ofReal
  exact hprod

lemma gammaBetaIndependent_eq_withDensity (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    gammaBetaIndependentMeasure a b = volume.withDensity (gammaBetaPDF a b) := by
  let _ := isProbabilityMeasure_gammaMeasure (add_pos ha hb) zero_lt_one
  let _ := isProbabilityMeasureBeta ha hb
  let e := MeasurableEquiv.finTwoArrow (α := ℝ)
  apply (MeasurableEquiv.map_measurableEquiv_injective e)
  have hlaw : Measure.map e (gammaBetaIndependentMeasure a b) =
      (gammaMeasure (a + b) 1).prod (betaMeasure a b) :=
    (measurePreserving_finTwoArrow_vec (gammaMeasure (a + b) 1) (betaMeasure a b)).map_eq
  rw [hlaw]
  have hmap : Measure.map e (volume.withDensity (gammaBetaProdPDF a b ∘ e)) =
      (Measure.map e volume).withDensity (gammaBetaProdPDF a b) :=
    map_withDensity_comp' (volume : Measure GammaPlane)
      (S := e) (D := gammaBetaProdPDF a b) e.measurable (measurable_gammaBetaProdPDF a b)
  have hvol : Measure.map e (volume : Measure GammaPlane) = (volume : Measure (ℝ × ℝ)) :=
    (volume_preserving_finTwoArrow ℝ).map_eq
  rw [show gammaBetaPDF a b = gammaBetaProdPDF a b ∘ e from rfl, hmap, hvol]
  rw [gammaMeasure, betaMeasure]
  have hprod := prod_withDensity (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (f := gammaPDF (a + b) 1) (g := betaPDF a b)
    (measurable_gammaPDFReal (a + b) 1).ennreal_ofReal
    (measurable_betaPDFReal a b).ennreal_ofReal
  exact hprod

lemma betaMeasure_Iic_eq_zero' (a b : ℝ) : betaMeasure a b (Iic 0) = 0 := by
  rw [betaMeasure, withDensity_apply _ measurableSet_Iic]
  exact setLIntegral_eq_zero measurableSet_Iic fun x hx => betaPDF_eq_zero_of_nonpos hx

lemma betaMeasure_Ici_one_eq_zero' (a b : ℝ) : betaMeasure a b (Ici 1) = 0 := by
  rw [betaMeasure, withDensity_apply _ measurableSet_Ici]
  exact setLIntegral_eq_zero measurableSet_Ici fun x hx => betaPDF_eq_zero_of_one_le hx

lemma ae_pos_of_map_Iic_zero {μ : Measure GammaPlane} {ν : Measure ℝ} {f : GammaPlane → ℝ}
    (hf : Measurable f) (hmap : μ.map f = ν) (hν : ν (Iic 0) = 0) :
    ∀ᵐ z ∂μ, 0 < f z := by
  have hz : μ (f ⁻¹' Iic 0) = 0 := by
    rw [← Measure.map_apply hf measurableSet_Iic, hmap]
    exact hν
  exact (measure_eq_zero_iff_ae_notMem.mp hz).mono fun z hz => not_le.mp hz

lemma ae_lt_one_of_map_Ici_zero {μ : Measure GammaPlane} {ν : Measure ℝ} {f : GammaPlane → ℝ}
    (hf : Measurable f) (hmap : μ.map f = ν) (hν : ν (Ici 1) = 0) :
    ∀ᵐ z ∂μ, f z < 1 := by
  have hz : μ (f ⁻¹' Ici 1) = 0 := by
    rw [← Measure.map_apply hf measurableSet_Ici, hmap]
    exact hν
  exact (measure_eq_zero_iff_ae_notMem.mp hz).mono fun z hz => not_le.mp hz

lemma gammaIndependent_map_eval_zero (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (gammaIndependentMeasure a b).map (Function.eval 0) = gammaMeasure a 1 := by
  let _ := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  let _ := isProbabilityMeasure_gammaMeasure hb zero_lt_one
  let _ : ∀ i, SigmaFinite (![gammaMeasure a 1, gammaMeasure b 1] i) := by
    intro i
    fin_cases i
    · change SigmaFinite (gammaMeasure a 1)
      infer_instance
    · change SigmaFinite (gammaMeasure b 1)
      infer_instance
  rw [gammaIndependentMeasure, Measure.pi_map_eval]
  have he : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [he]
  simp

lemma gammaIndependent_map_eval_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (gammaIndependentMeasure a b).map (Function.eval 1) = gammaMeasure b 1 := by
  let _ := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  let _ := isProbabilityMeasure_gammaMeasure hb zero_lt_one
  let _ : ∀ i, SigmaFinite (![gammaMeasure a 1, gammaMeasure b 1] i) := by
    intro i
    fin_cases i
    · change SigmaFinite (gammaMeasure a 1)
      infer_instance
    · change SigmaFinite (gammaMeasure b 1)
      infer_instance
  rw [gammaIndependentMeasure, Measure.pi_map_eval]
  have he : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [he]
  simp

lemma gammaBetaIndependent_map_eval_zero (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (gammaBetaIndependentMeasure a b).map (Function.eval 0) = gammaMeasure (a + b) 1 := by
  let _ := isProbabilityMeasure_gammaMeasure (add_pos ha hb) zero_lt_one
  let _ := isProbabilityMeasureBeta ha hb
  let _ : ∀ i, SigmaFinite (![gammaMeasure (a + b) 1, betaMeasure a b] i) := by
    intro i
    fin_cases i
    · change SigmaFinite (gammaMeasure (a + b) 1)
      infer_instance
    · change SigmaFinite (betaMeasure a b)
      infer_instance
  rw [gammaBetaIndependentMeasure, Measure.pi_map_eval]
  have he : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [he]
  simp

lemma gammaBetaIndependent_map_eval_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (gammaBetaIndependentMeasure a b).map (Function.eval 1) = betaMeasure a b := by
  let _ := isProbabilityMeasure_gammaMeasure (add_pos ha hb) zero_lt_one
  let _ := isProbabilityMeasureBeta ha hb
  let _ : ∀ i, SigmaFinite (![gammaMeasure (a + b) 1, betaMeasure a b] i) := by
    intro i
    fin_cases i
    · change SigmaFinite (gammaMeasure (a + b) 1)
      infer_instance
    · change SigmaFinite (betaMeasure a b)
      infer_instance
  rw [gammaBetaIndependentMeasure, Measure.pi_map_eval]
  have he : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [he]
  simp

lemma ae_gammaIndependent_positive (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∀ᵐ z ∂gammaIndependentMeasure a b, z ∈ gammaPositive := by
  have h0 := ae_pos_of_map_Iic_zero (μ := gammaIndependentMeasure a b)
    (ν := gammaMeasure a 1) (f := fun z => z 0) (measurable_pi_apply 0)
    (gammaIndependent_map_eval_zero a b ha hb) (gammaMeasure_Iic_eq_zero' ha zero_lt_one)
  have h1 := ae_pos_of_map_Iic_zero (μ := gammaIndependentMeasure a b)
    (ν := gammaMeasure b 1) (f := fun z => z 1) (measurable_pi_apply 1)
    (gammaIndependent_map_eval_one a b ha hb) (gammaMeasure_Iic_eq_zero' hb zero_lt_one)
  filter_upwards [h0, h1] with z hz0 hz1
  exact ⟨hz0, hz1⟩

lemma ae_gammaBetaIndependent_strip (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∀ᵐ z ∂gammaBetaIndependentMeasure a b, z ∈ gammaStrip := by
  have h0 := ae_pos_of_map_Iic_zero (μ := gammaBetaIndependentMeasure a b)
    (ν := gammaMeasure (a + b) 1) (f := fun z => z 0) (measurable_pi_apply 0)
    (gammaBetaIndependent_map_eval_zero a b ha hb)
    (gammaMeasure_Iic_eq_zero' (add_pos ha hb) zero_lt_one)
  have h1 := ae_pos_of_map_Iic_zero (μ := gammaBetaIndependentMeasure a b)
    (ν := betaMeasure a b) (f := fun z => z 1) (measurable_pi_apply 1)
    (gammaBetaIndependent_map_eval_one a b ha hb) (betaMeasure_Iic_eq_zero' a b)
  have h1' := ae_lt_one_of_map_Ici_zero (μ := gammaBetaIndependentMeasure a b)
    (ν := betaMeasure a b) (f := fun z => z 1) (measurable_pi_apply 1)
    (gammaBetaIndependent_map_eval_one a b ha hb) (betaMeasure_Ici_one_eq_zero' a b)
  filter_upwards [h0, h1, h1'] with z hz0 hz1 hz1'
  exact ⟨hz0, hz1, hz1'⟩

lemma map_gammaUnnormalizer (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (gammaBetaIndependentMeasure a b).map gammaUnnormalizer = gammaIndependentMeasure a b := by
  apply Measure.ext_of_lintegral (gammaIndependentMeasure a b)
  intro f hf
  have hν := ae_gammaBetaIndependent_strip a b ha hb
  have hμ := ae_gammaIndependent_positive a b ha hb
  have hL : (∫⁻ z, f (gammaUnnormalizer z) ∂gammaBetaIndependentMeasure a b) =
      ∫⁻ z in gammaStrip, gammaBetaPDF a b z * f (gammaUnnormalizer z) ∂volume := by
    calc
      (∫⁻ z, f (gammaUnnormalizer z) ∂gammaBetaIndependentMeasure a b) =
          ∫⁻ z in gammaStrip, f (gammaUnnormalizer z) ∂gammaBetaIndependentMeasure a b := by
        rw [Measure.restrict_eq_self_of_ae_mem hν]
      _ = ∫⁻ z in gammaStrip, gammaBetaPDF a b z * f (gammaUnnormalizer z) ∂volume := by
        rw [gammaBetaIndependent_eq_withDensity a b ha hb,
          restrict_withDensity gammaStrip_measurable]
        exact lintegral_withDensity_eq_lintegral_mul _ (measurable_gammaBetaPDF a b)
          (hf.comp measurable_gammaUnnormalizer)
  have hR : (∫⁻ z, f z ∂gammaIndependentMeasure a b) =
      ∫⁻ z in gammaPositive, gammaPairPDF a b z * f z ∂volume := by
    calc
      (∫⁻ z, f z ∂gammaIndependentMeasure a b) =
          ∫⁻ z in gammaPositive, f z ∂gammaIndependentMeasure a b := by
        rw [Measure.restrict_eq_self_of_ae_mem hμ]
      _ = ∫⁻ z in gammaPositive, gammaPairPDF a b z * f z ∂volume := by
        rw [gammaIndependent_eq_withDensity a b ha hb,
          restrict_withDensity gammaPositive_measurable]
        exact lintegral_withDensity_eq_lintegral_mul _ (measurable_gammaPairPDF a b) hf
  rw [lintegral_map hf measurable_gammaUnnormalizer, hL, hR, ← gammaUnnormalizer_image,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume) gammaStrip_measurable
      (fun z hz => (hasFDerivAt_gammaUnnormalizer z).hasFDerivWithinAt)
      gammaUnnormalizer_injOn (fun z => gammaPairPDF a b z * f z)]
  apply setLIntegral_congr_fun gammaStrip_measurable
  intro z hz
  dsimp only
  rw [← mul_assoc, gamma_density_transform ha hb hz]

lemma map_gammaSumRatio (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (gammaIndependentMeasure a b).map gammaSumRatio = gammaBetaIndependentMeasure a b := by
  have hInv := map_gammaUnnormalizer a b ha hb
  have hν := ae_gammaBetaIndependent_strip a b ha hb
  calc
    (gammaIndependentMeasure a b).map gammaSumRatio =
        ((gammaBetaIndependentMeasure a b).map gammaUnnormalizer).map gammaSumRatio := by
      rw [hInv]
    _ = (gammaBetaIndependentMeasure a b).map (gammaSumRatio ∘ gammaUnnormalizer) :=
      Measure.map_map measurable_gammaSumRatio measurable_gammaUnnormalizer
    _ = (gammaBetaIndependentMeasure a b).map id := by
      apply Measure.map_congr
      filter_upwards [hν] with z hz
      exact gammaSumRatio_unnormalizer hz
    _ = gammaBetaIndependentMeasure a b := Measure.map_id

end CovarianceLoss.Dirichlet

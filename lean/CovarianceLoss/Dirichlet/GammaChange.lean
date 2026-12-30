import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Determinant

namespace CovarianceLoss.Dirichlet

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

abbrev GammaPlane := Fin 2 → ℝ

noncomputable def gammaSumRatio (z : GammaPlane) : GammaPlane :=
  ![z 0 + z 1, z 0 / (z 0 + z 1)]

noncomputable def gammaUnnormalizer (z : GammaPlane) : GammaPlane :=
  ![z 0 * z 1, z 0 * (1 - z 1)]

noncomputable def gammaUnnormalizerDeriv (z : GammaPlane) : GammaPlane →L[ℝ] GammaPlane :=
  (Matrix.toLin' !![z 1, z 0; 1 - z 1, -z 0]).toContinuousLinearMap

def gammaPositive : Set GammaPlane :=
  (fun z : GammaPlane => z 0) ⁻¹' Ioi (0 : ℝ) ∩ (fun z : GammaPlane => z 1) ⁻¹' Ioi 0

def gammaStrip : Set GammaPlane :=
  (fun z : GammaPlane => z 0) ⁻¹' Ioi (0 : ℝ) ∩ (fun z : GammaPlane => z 1) ⁻¹' Ioo 0 1

lemma gammaPositive_measurable : MeasurableSet gammaPositive := by
  exact (isOpen_Ioi.preimage (continuous_apply (A := fun _ : Fin 2 => ℝ) 0)).measurableSet.inter
    (isOpen_Ioi.preimage (continuous_apply (A := fun _ : Fin 2 => ℝ) 1)).measurableSet

lemma gammaStrip_measurable : MeasurableSet gammaStrip := by
  exact (isOpen_Ioi.preimage (continuous_apply (A := fun _ : Fin 2 => ℝ) 0)).measurableSet.inter
    (isOpen_Ioo.preimage (continuous_apply (A := fun _ : Fin 2 => ℝ) 1)).measurableSet

lemma gammaUnnormalizer_apply_zero (z : GammaPlane) : gammaUnnormalizer z 0 = z 0 * z 1 := rfl
lemma gammaUnnormalizer_apply_one (z : GammaPlane) : gammaUnnormalizer z 1 = z 0 * (1 - z 1) := rfl

lemma gammaUnnormalizer_sumRatio {z : GammaPlane} (hz : z ∈ gammaPositive) :
    gammaUnnormalizer (gammaSumRatio z) = z := by
  have hs : 0 < z 0 + z 1 := add_pos hz.1 hz.2
  funext i
  fin_cases i
  · simp [gammaUnnormalizer, gammaSumRatio]
    field_simp
  · simp [gammaUnnormalizer, gammaSumRatio]
    field_simp
    ring

lemma gammaSumRatio_unnormalizer {z : GammaPlane} (hz : z ∈ gammaStrip) :
    gammaSumRatio (gammaUnnormalizer z) = z := by
  have hs : z 0 ≠ 0 := ne_of_gt hz.1
  funext i
  fin_cases i
  · simp [gammaSumRatio, gammaUnnormalizer]
    ring
  · simp [gammaSumRatio, gammaUnnormalizer]
    field_simp
    ring

lemma gammaUnnormalizer_injOn : InjOn gammaUnnormalizer gammaStrip := by
  intro z hz w hw hzw
  rw [← gammaSumRatio_unnormalizer hz, ← gammaSumRatio_unnormalizer hw, hzw]

lemma gammaUnnormalizer_image : gammaUnnormalizer '' gammaStrip = gammaPositive := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨mul_pos hw.1 hw.2.1, mul_pos hw.1 (sub_pos.mpr hw.2.2)⟩
  · intro hz
    refine ⟨gammaSumRatio z, ?_, gammaUnnormalizer_sumRatio hz⟩
    have hs : 0 < z 0 + z 1 := add_pos hz.1 hz.2
    refine ⟨hs, ?_, ?_⟩
    · exact div_pos hz.1 hs
    · have hz2 : 0 < z 1 := hz.2
      exact (div_lt_one hs).mpr (by linarith)

lemma hasFDerivAt_gammaUnnormalizer (z : GammaPlane) :
    HasFDerivAt gammaUnnormalizer (gammaUnnormalizerDeriv z) z := by
  have h0 : HasFDerivAt (fun w : GammaPlane => w 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) z := hasFDerivAt_apply 0 z
  have h1 : HasFDerivAt (fun w : GammaPlane => w 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) z := hasFDerivAt_apply 1 z
  apply hasFDerivAt_pi''
  intro i
  fin_cases i
  · have h := h0.mul h1
    convert h using 1
    · funext v
      rfl
    · ext v
      simp [gammaUnnormalizerDeriv, dotProduct, Fin.sum_univ_two]
      ring
  · have h := h0.mul ((hasFDerivAt_const (1 : ℝ) z).sub h1)
    convert h using 1
    · funext v
      simp [gammaUnnormalizer]
    · ext v
      simp [gammaUnnormalizerDeriv, dotProduct, Fin.sum_univ_two]
      ring

lemma det_gammaUnnormalizerDeriv (z : GammaPlane) : (gammaUnnormalizerDeriv z).det = -z 0 := by
  rw [gammaUnnormalizerDeriv, ContinuousLinearMap.det]
  change LinearMap.det (Matrix.toLin' !![z 1, z 0; 1 - z 1, -z 0]) = -z 0
  rw [Matrix.toLin'_apply', Matrix.det_mulVecLin]
  simp [Matrix.det_fin_two]
  ring

lemma abs_det_gammaUnnormalizerDeriv {z : GammaPlane} (hz : z ∈ gammaStrip) :
    |(gammaUnnormalizerDeriv z).det| = z 0 := by
  rw [det_gammaUnnormalizerDeriv, abs_neg, abs_of_pos hz.1]

noncomputable def gammaPairPDF (a b : ℝ) (z : GammaPlane) : ℝ≥0∞ :=
  gammaPDF a 1 (z 0) * gammaPDF b 1 (z 1)

noncomputable def gammaBetaPDF (a b : ℝ) (z : GammaPlane) : ℝ≥0∞ :=
  gammaPDF (a + b) 1 (z 0) * betaPDF a b (z 1)

lemma gamma_density_transform_real {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {z : GammaPlane} (hz : z ∈ gammaStrip) :
    z 0 * (gammaPDFReal a 1 (z 0 * z 1) * gammaPDFReal b 1 (z 0 * (1 - z 1))) =
      gammaPDFReal (a + b) 1 (z 0) * betaPDFReal a b (z 1) := by
  have hs : 0 < z 0 := hz.1
  have ht : 0 < z 1 := hz.2.1
  have ht1 : z 1 < 1 := hz.2.2
  have hx : 0 < z 0 * z 1 := mul_pos hs ht
  have hy : 0 < z 0 * (1 - z 1) := mul_pos hs (sub_pos.mpr ht1)
  simp only [gammaPDFReal, betaPDFReal, ite_eq_left hs.le, ite_eq_left hx.le, ite_eq_left hy.le,
    ite_eq_left (show 0 < z 1 ∧ z 1 < 1 from ⟨ht, ht1⟩), Real.one_rpow, one_mul]
  rw [Real.mul_rpow hs.le ht.le, Real.mul_rpow hs.le (sub_nonneg.mpr ht1.le),
    show a + b - 1 = (a - 1) + (b - 1) + 1 by ring, Real.rpow_add hs,
    Real.rpow_add hs, Real.rpow_one,
    show -z 0 = -(z 0 * z 1) + -(z 0 * (1 - z 1)) by ring, Real.exp_add]
  simp only [beta]
  field_simp [Real.Gamma_pos_of_pos ha, Real.Gamma_pos_of_pos hb,
    Real.Gamma_pos_of_pos (add_pos ha hb)]

lemma gamma_density_transform {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {z : GammaPlane} (hz : z ∈ gammaStrip) :
    ENNReal.ofReal |(gammaUnnormalizerDeriv z).det| * gammaPairPDF a b (gammaUnnormalizer z) =
      gammaBetaPDF a b z := by
  have hs : 0 < z 0 := hz.1
  have ht : 0 < z 1 := hz.2.1
  have ht1 : z 1 < 1 := hz.2.2
  have hx : 0 < z 0 * z 1 := mul_pos hs ht
  have hy : 0 < z 0 * (1 - z 1) := mul_pos hs (sub_pos.mpr ht1)
  rw [abs_det_gammaUnnormalizerDeriv hz]
  simp only [gammaPairPDF, gammaBetaPDF, gammaUnnormalizer_apply_zero,
    gammaUnnormalizer_apply_one, gammaPDF, betaPDF]
  rw [← ENNReal.ofReal_mul (gammaPDFReal_nonneg ha zero_lt_one _),
    ← ENNReal.ofReal_mul hs.le,
    ← ENNReal.ofReal_mul (gammaPDFReal_nonneg (add_pos ha hb) zero_lt_one _)]
  exact congrArg ENNReal.ofReal (gamma_density_transform_real ha hb hz)

lemma measurable_gammaPairPDF (a b : ℝ) : Measurable (gammaPairPDF a b) := by
  exact ((measurable_gammaPDFReal a 1).ennreal_ofReal.comp
    (continuous_apply (A := fun _ : Fin 2 => ℝ) 0).measurable).mul
    ((measurable_gammaPDFReal b 1).ennreal_ofReal.comp
    (continuous_apply (A := fun _ : Fin 2 => ℝ) 1).measurable)

lemma measurable_gammaBetaPDF (a b : ℝ) : Measurable (gammaBetaPDF a b) := by
  exact ((measurable_gammaPDFReal (a + b) 1).ennreal_ofReal.comp
    (continuous_apply (A := fun _ : Fin 2 => ℝ) 0).measurable).mul
    ((measurable_betaPDFReal a b).ennreal_ofReal.comp
    (continuous_apply (A := fun _ : Fin 2 => ℝ) 1).measurable)

lemma measurable_gammaUnnormalizer : Measurable gammaUnnormalizer := by
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact (measurable_pi_apply 0).mul (measurable_pi_apply 1)
  · exact (measurable_pi_apply 0).mul (measurable_const.sub (measurable_pi_apply 1))

lemma measurable_gammaSumRatio : Measurable gammaSumRatio := by
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact (measurable_pi_apply 0).add (measurable_pi_apply 1)
  · exact (measurable_pi_apply 0).div ((measurable_pi_apply 0).add (measurable_pi_apply 1))

end CovarianceLoss.Dirichlet

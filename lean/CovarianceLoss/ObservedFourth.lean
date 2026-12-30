import CovarianceLoss.HarmonicFourth
import CovarianceLoss.ObservedCost

open MeasureTheory ProbabilityTheory
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet
open scoped ENNReal

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

omit [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] in
theorem second_tail_of_fourth {P : Measure H} [IsFiniteMeasure P] (hi : MemLp id 4 P) {r : ℝ} (hr : 0 < r) :
    (∫ z in {z | r < ‖z‖}, ‖z‖ ^ 2 ∂P) ≤ (∫ z, ‖z‖ ^ 4 ∂P) / r ^ 2 := by
  have hi' := hi.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have h₂ : Integrable (fun z ↦ ‖z‖ ^ 2) P := hi'.norm.integrable_sq
  have h₄ : Integrable (fun z ↦ ‖z‖ ^ 4) P := hi.integrable_norm_pow (p := 4) (by decide)
  rw [le_div_iff₀ (by positivity), ← integral_mul_const]
  refine le_trans (setIntegral_mono_on (h₂.mul_const _).integrableOn h₄.integrableOn
    (measurableSet_lt measurable_const measurable_id.norm) ?_)
    (setIntegral_le_integral h₄ (ae_of_all _ fun _ ↦ by positivity))
  intro z hz
  change r < ‖z‖ at hz
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hz.le 2) (sq_nonneg ‖z‖)).trans_eq
    (by ring)

include ha in
theorem observed_fourth (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hb : ∀ z, ‖Φ z‖ ≤ B) :
    let q := R.opinion n x
    let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂q)
    let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
    let s := a + n
    let C := (n : ℝ) ^ 2 * B ^ 4 * fourthEnvelope s / ((s + 1) * (s + 2) * (s + 3))
    MemLp id 4 L ∧
    (∫ z, ‖z‖ ^ 4 ∂L) + R.featureLoss Φ n x ^ 2 ≤ C ∧ C ≤ 3 * B ^ 4 ∧
      ∀ r : ℝ, 0 < r → (∫ z in {z | r < ‖z‖}, ‖z‖ ^ 2 ∂L) ≤
        (C - R.featureLoss Φ n x ^ 2) / r ^ 2 := by
  intro q F L s C
  have hi : MemLp Φ 2 q := MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)
  have hF : Measurable F := (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  obtain ⟨hv, _⟩ := R.jointLaw_stick_fourth ha n x hΦ hb
  obtain ⟨hz, _, hT, hC⟩ := R.jointLaw_fourth ha n x hΦ hb
  let μ := R.jointLaw ha n x
  let ℱ := observed (Fin n → E) E (ProbabilityMeasure E)
  let M := initialMeasure (Fin n → E) E
  let V := fun ω ↦ ∫ y, Φ y ∂M ω
  let Z := F ∘ μ[V | ⨆ k, ℱ k]
  have hmap : L = μ.map Z := R.terminalFeature_map ha n x hΦ hi hF
  have hm : Measurable Z := hF.comp (stronglyMeasurable_condExp.mono (iSup_le ℱ.le)).measurable
  have hm' : MemLp μ[V | ⨆ k, ℱ k] 4 μ := hv.condExp (by norm_num)
  have hV : MemLp Z 4 μ :=
    (hm'.sub (memLp_const (∫ z, Φ z ∂q))).const_smul (Real.sqrt n)
  have hL : MemLp id 4 L := by
    rw [hmap]
    exact (memLp_map_measure_iff stronglyMeasurable_id.aestronglyMeasurable
      hm.aemeasurable).mpr hV
  have hZ : (∫ z, ‖z‖ ^ 4 ∂L) + R.featureLoss Φ n x ^ 2 ≤ C := by
    have hmeas : AEStronglyMeasurable (fun z : H ↦ ‖z‖ ^ 4) (μ.map Z) :=
      (continuous_norm.pow 4).aestronglyMeasurable
    rw [hmap, R.featureLoss_eq_joint ha hΦ n x,
      integral_map hm.aemeasurable hmeas]
    exact hz.trans hT
  exact ⟨hL, hZ, hC, fun _ hr ↦ (second_tail_of_fourth hL hr).trans
    (div_le_div_of_nonneg_right (le_sub_iff_add_le.mpr hZ) (sq_nonneg _))⟩

end CovarianceLoss.GaussianInterval.HarmonicRule

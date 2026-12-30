import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Analysis.SpecialFunctions.Log.Summable




















namespace CovarianceLoss.DriftConvergence

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal

section PullOut

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}



theorem lintegral_mul_condLExp (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)] {X w : Ω → ℝ≥0∞}
    (hX : Measurable X) (hw : Measurable[m] w) :
    ∫⁻ ω, w ω * μ⁻[X | m] ω ∂μ = ∫⁻ ω, w ω * X ω ∂μ := by
  have h1 : (μ.withDensity μ⁻[X | m]).trim hm = (μ.withDensity X).trim hm := by
    refine @Measure.ext _ m _ _ fun s hs => ?_
    rw [trim_measurableSet_eq hm hs, trim_measurableSet_eq hm hs, withDensity_apply _ (hm s hs),
      withDensity_apply _ (hm s hs), setLIntegral_condLExp hm μ X hs]
  have h2 (Y : Ω → ℝ≥0∞) (hY : Measurable Y) :
      ∫⁻ ω, w ω * Y ω ∂μ = ∫⁻ ω, w ω ∂((μ.withDensity Y).trim hm) := by
    rw [lintegral_trim hm hw, lintegral_withDensity_eq_lintegral_mul μ hY (hw.mono hm le_rfl)]
    exact lintegral_congr fun ω => mul_comm _ _
  rw [h2 _ (measurable_condLExp' m μ X), h2 X hX, h1]



theorem condLExp_le_of_setLIntegral_le (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)] {X Y : Ω → ℝ≥0∞}
    (hY : Measurable[m] Y)
    (h : ∀ s, MeasurableSet[m] s → ∫⁻ ω in s, X ω ∂μ ≤ ∫⁻ ω in s, Y ω ∂μ) :
    μ⁻[X | m] ≤ᵐ[μ] Y := by
  refine ae_le_of_ae_le_trim (hm := hm) ?_
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_condLExp m μ X) fun s hs _ => ?_
  rw [setLIntegral_condLExp_trim hm μ X hs, setLIntegral_trim hm hY hs]
  exact h s hs

 
theorem condLExp_ofReal [IsFiniteMeasure μ] (hm : m ≤ m₀) {f : Ω → ℝ} (hf : Integrable f μ)
    (h0 : 0 ≤ᵐ[μ] f) :
    μ⁻[fun ω => ENNReal.ofReal (f ω) | m] =ᵐ[μ] fun ω => ENNReal.ofReal (μ[f | m] ω) := by
  have _ := hm
  exact MeasureTheory.condLExp_ofReal m hf h0

end PullOut

section Growth

variable {Ω : Type*}

 
noncomputable def growth (β : ℕ → Ω → ℝ≥0) (n : ℕ) (ω : Ω) : ℝ≥0 := ∏ k ∈ range n, (1 + β k ω)

 
noncomputable def scaledSum (β x : ℕ → Ω → ℝ≥0) (n : ℕ) (ω : Ω) : ℝ≥0 :=
  ∑ k ∈ range n, x k ω / growth β (k + 1) ω

variable (β x : ℕ → Ω → ℝ≥0) (n : ℕ) (ω : Ω)

theorem growth_succ : growth β (n + 1) ω = growth β n ω * (1 + β n ω) := prod_range_succ _ _

theorem scaledSum_succ :
    scaledSum β x (n + 1) ω = scaledSum β x n ω + x n ω / growth β (n + 1) ω := sum_range_succ _ _

theorem one_le_growth : 1 ≤ growth β n ω := one_le_prod fun _ _ => le_add_of_nonneg_right zero_le

theorem growth_pos : 0 < growth β n ω := one_pos.trans_le (one_le_growth β n ω)

theorem growth_mono : Monotone fun n => growth β n ω := monotone_nat_of_le_succ fun n => by
  rw [growth_succ]
  exact le_mul_of_one_le_right' (le_add_of_nonneg_right zero_le)

theorem scaledSum_mono : Monotone fun n => scaledSum β x n ω := monotone_nat_of_le_succ fun n => by
  rw [scaledSum_succ]
  exact le_add_of_nonneg_right zero_le

variable {β x ω}

 
theorem exists_growth_le (hβ : Summable fun k => β k ω) : ∃ G : ℝ≥0, ∀ n, growth β n ω ≤ G := by
  refine ⟨Real.toNNReal (Real.exp (∑' k, (β k ω : ℝ))), fun n => ?_⟩
  rw [Real.le_toNNReal_iff_coe_le (Real.exp_pos _).le, growth, NNReal.coe_prod]
  simp only [NNReal.coe_add, NNReal.coe_one]
  refine (Real.prod_one_add_le_exp_sum _ fun k => (β k ω).coe_nonneg).trans (Real.exp_le_exp.2 ?_)
  exact (NNReal.summable_coe.2 hβ).sum_le_tsum _ fun k _ => (β k ω).coe_nonneg

theorem scaledSum_le_tsum (hx : Summable fun k => x k ω) (n : ℕ) :
    scaledSum β x n ω ≤ ∑' k, x k ω :=
  (sum_le_sum fun _ _ => div_le_self zero_le (one_le_growth β _ ω)).trans
    (hx.sum_le_tsum _ fun _ _ => zero_le)

end Growth

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {z β ξ ζ : ℕ → Ω → ℝ≥0}



structure IsAlmostSupermartingale (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (z β ξ ζ : ℕ → Ω → ℝ≥0) :
    Prop where
  measurable_z : ∀ n, Measurable[ℱ n] (z n)
  measurable_β : ∀ n, Measurable[ℱ n] (β n)
  measurable_ξ : ∀ n, Measurable[ℱ n] (ξ n)
  measurable_ζ : ∀ n, Measurable[ℱ n] (ζ n)
  condLExp_add_le : ∀ n, ∀ᵐ ω ∂μ, μ⁻[fun ω => (z (n + 1) ω : ℝ≥0∞) | ℱ n] ω + ζ n ω ≤
    ((1 + β n ω) * z n ω + ξ n ω : ℝ≥0)

 
def alive (z β ξ : ℕ → Ω → ℝ≥0) (M c : ℝ≥0) (n : ℕ) : Set Ω :=
  {ω | z 0 ω ≤ M ∧ scaledSum β ξ n ω ≤ c}

 
noncomputable def compensated (z β ξ ζ : ℕ → Ω → ℝ≥0) (M c : ℝ≥0) (n : ℕ) : Ω → ℝ≥0 :=
  (alive z β ξ M c n).indicator fun ω =>
    z n ω / growth β n ω + scaledSum β ζ n ω + (c - scaledSum β ξ n ω)

theorem alive_succ_subset (z β ξ : ℕ → Ω → ℝ≥0) (M c : ℝ≥0) (n : ℕ) :
    alive z β ξ M c (n + 1) ⊆ alive z β ξ M c n :=
  fun ω hω => ⟨hω.1, (scaledSum_mono β ξ ω n.le_succ).trans hω.2⟩

namespace IsAlmostSupermartingale

variable (h : IsAlmostSupermartingale μ ℱ z β ξ ζ)
include h

theorem measurable_growth {k n : ℕ} (hk : k ≤ n + 1) : Measurable[ℱ n] (growth β k) := by
  refine Finset.measurable_fun_prod _ fun i hi => measurable_const.add ?_
  exact (h.measurable_β i).mono (ℱ.mono (by have := mem_range.1 hi; omega)) le_rfl

theorem measurable_scaledSum {x : ℕ → Ω → ℝ≥0} (hx : ∀ n, Measurable[ℱ n] (x n)) {k n : ℕ}
    (hk : k ≤ n + 1) : Measurable[ℱ n] (scaledSum β x k) := by
  refine Finset.measurable_fun_sum _ fun i hi => ?_
  have hi' : i ≤ n := by have := mem_range.1 hi; omega
  exact ((hx i).mono (ℱ.mono hi') le_rfl).div (h.measurable_growth (by omega))

theorem measurableSet_alive (M c : ℝ≥0) {k n : ℕ} (hk : k ≤ n + 1) :
    MeasurableSet[ℱ n] (alive z β ξ M c k) :=
  (measurableSet_le ((h.measurable_z 0).mono (ℱ.mono (Nat.zero_le n)) le_rfl)
    measurable_const).inter
      (measurableSet_le (h.measurable_scaledSum h.measurable_ξ hk) measurable_const)

theorem measurable_compensated (M c : ℝ≥0) (n : ℕ) :
    Measurable[ℱ n] (compensated z β ξ ζ M c n) := by
  refine Measurable.indicator ?_ (h.measurableSet_alive M c n.le_succ)
  exact (((h.measurable_z n).div (h.measurable_growth n.le_succ)).add
    (h.measurable_scaledSum h.measurable_ζ n.le_succ)).add
      (measurable_const.sub (h.measurable_scaledSum h.measurable_ξ n.le_succ))

 
theorem setLIntegral_compensated_succ_le [IsFiniteMeasure μ] (M c : ℝ≥0) (n : ℕ) {A : Set Ω}
    (hA : MeasurableSet[ℱ n] A) :
    ∫⁻ ω in A, compensated z β ξ ζ M c (n + 1) ω ∂μ ≤
      ∫⁻ ω in A, compensated z β ξ ζ M c n ω ∂μ := by
  have hm := ℱ.le n
  set B := A ∩ alive z β ξ M c (n + 1) with hB
  have hBm : MeasurableSet[ℱ n] B := hA.inter (h.measurableSet_alive M c le_rfl)
  set w : Ω → ℝ≥0∞ := B.indicator fun ω => ((growth β (n + 1) ω)⁻¹ : ℝ≥0) with hw
  set r : Ω → ℝ≥0∞ := B.indicator fun ω => ((ζ n ω / growth β (n + 1) ω + scaledSum β ζ n ω +
    (c - scaledSum β ξ (n + 1) ω) : ℝ≥0) : ℝ≥0∞) with hr
  have hwm : Measurable[ℱ n] w :=
    Measurable.indicator (h.measurable_growth le_rfl).inv.coe_nnreal_ennreal hBm
  have hrm : Measurable r := by
    refine Measurable.mono (Measurable.indicator (Measurable.coe_nnreal_ennreal ?_) hBm) hm le_rfl
    exact (((h.measurable_ζ n).div (h.measurable_growth le_rfl)).add
      (h.measurable_scaledSum h.measurable_ζ n.le_succ)).add
        (measurable_const.sub (h.measurable_scaledSum h.measurable_ξ le_rfl))
  have hzm : Measurable fun ω => (z (n + 1) ω : ℝ≥0∞) :=
    ((h.measurable_z (n + 1)).mono (ℱ.le _) le_rfl).coe_nnreal_ennreal
  calc ∫⁻ ω in A, compensated z β ξ ζ M c (n + 1) ω ∂μ
      = ∫⁻ ω, (w ω * z (n + 1) ω + r ω) ∂μ := by
        rw [← lintegral_indicator (hm _ hA)]
        refine lintegral_congr fun ω => ?_
        by_cases h1 : ω ∈ A
        · by_cases h2 : ω ∈ alive z β ξ M c (n + 1)
          · have h3 : ω ∈ B := ⟨h1, h2⟩
            rw [Set.indicator_of_mem h1, compensated, Set.indicator_of_mem h2, hw, hr,
              Set.indicator_of_mem h3, Set.indicator_of_mem h3, scaledSum_succ β ζ]
            rw [← ENNReal.coe_mul, ← ENNReal.coe_add]
            congr 1
            rw [div_eq_inv_mul]
            ring
          · have h3 : ω ∉ B := fun h4 => h2 h4.2
            rw [Set.indicator_of_mem h1, compensated, Set.indicator_of_notMem h2, hw, hr,
              Set.indicator_of_notMem h3, Set.indicator_of_notMem h3]
            simp
        · have h3 : ω ∉ B := fun h4 => h1 h4.1
          rw [Set.indicator_of_notMem h1, hw, hr, Set.indicator_of_notMem h3,
            Set.indicator_of_notMem h3]
          simp
    _ = ∫⁻ ω, (w ω * μ⁻[fun ω => (z (n + 1) ω : ℝ≥0∞) | ℱ n] ω + r ω) ∂μ := by
        rw [lintegral_add_right _ hrm, lintegral_add_right _ hrm, lintegral_mul_condLExp hm hzm hwm]
    _ ≤ ∫⁻ ω in A, compensated z β ξ ζ M c n ω ∂μ := by
        rw [← lintegral_indicator (hm _ hA)]
        refine lintegral_mono_ae ?_
        filter_upwards [h.condLExp_add_le n] with ω h1
        by_cases h2 : ω ∈ B
        · obtain ⟨e, he⟩ : ∃ e : ℝ≥0, (e : ℝ≥0∞) = μ⁻[fun ω => (z (n + 1) ω : ℝ≥0∞) | ℱ n] ω :=
            ⟨_, ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top
              (le_self_add.trans h1))⟩
          rw [← he, ← ENNReal.coe_add, ENNReal.coe_le_coe] at h1
          rw [Set.indicator_of_mem h2.1, compensated,
            Set.indicator_of_mem (alive_succ_subset z β ξ M c n h2.2), hw, hr,
            Set.indicator_of_mem h2, Set.indicator_of_mem h2, ← he, ← ENNReal.coe_mul,
            ← ENNReal.coe_add, ENNReal.coe_le_coe]
          have hg := growth_pos β n ω
          have hb : (0 : ℝ≥0) < 1 + β n ω := add_pos_of_pos_of_nonneg one_pos zero_le
          have h3 : (e + ζ n ω) / growth β (n + 1) ω ≤
              z n ω / growth β n ω + ξ n ω / growth β (n + 1) ω := by
            refine (div_le_div_of_nonneg_right h1 zero_le).trans (le_of_eq ?_)
            rw [add_div, growth_succ, mul_comm (growth β n ω), mul_div_mul_left _ _ hb.ne']
          have h4 : ξ n ω / growth β (n + 1) ω + (c - scaledSum β ξ (n + 1) ω) =
              c - scaledSum β ξ n ω := by
            have h5 := h2.2.2
            rw [scaledSum_succ] at h5 ⊢
            rw [← tsub_tsub, add_tsub_cancel_of_le (le_tsub_of_add_le_left h5)]
          calc (growth β (n + 1) ω)⁻¹ * e + (ζ n ω / growth β (n + 1) ω + scaledSum β ζ n ω +
                (c - scaledSum β ξ (n + 1) ω))
              = (e + ζ n ω) / growth β (n + 1) ω + scaledSum β ζ n ω +
                (c - scaledSum β ξ (n + 1) ω) := by
                rw [add_div, div_eq_inv_mul e]
                ring
            _ ≤ z n ω / growth β n ω + ξ n ω / growth β (n + 1) ω + scaledSum β ζ n ω +
                (c - scaledSum β ξ (n + 1) ω) := by gcongr
            _ = z n ω / growth β n ω + scaledSum β ζ n ω +
                (ξ n ω / growth β (n + 1) ω + (c - scaledSum β ξ (n + 1) ω)) := by ring
            _ = _ := by rw [h4]
        · rw [hw, hr, Set.indicator_of_notMem h2, Set.indicator_of_notMem h2]
          simp

theorem lintegral_compensated_le [IsFiniteMeasure μ] (M c : ℝ≥0) (n : ℕ) :
    ∫⁻ ω, compensated z β ξ ζ M c n ω ∂μ ≤ (M + c : ℝ≥0) * μ Set.univ := by
  induction n with
  | zero =>
    rw [← lintegral_const]
    refine lintegral_mono fun ω => ENNReal.coe_le_coe.2 ?_
    by_cases h1 : ω ∈ alive z β ξ M c 0
    · rw [compensated, Set.indicator_of_mem h1]
      simp only [growth, scaledSum, range_zero, prod_empty, sum_empty, div_one, add_zero, tsub_zero]
      exact add_le_add_left h1.1 c
    · rw [compensated, Set.indicator_of_notMem h1]
      exact zero_le
  | succ n ih =>
    have h1 := h.setLIntegral_compensated_succ_le M c n MeasurableSet.univ
    rw [setLIntegral_univ, setLIntegral_univ] at h1
    exact h1.trans ih

theorem integrable_compensated [IsFiniteMeasure μ] (M c : ℝ≥0) (n : ℕ) :
    Integrable (fun ω => (compensated z β ξ ζ M c n ω : ℝ)) μ := by
  refine ⟨(((h.measurable_compensated M c n).mono (ℱ.le n) le_rfl).coe_nnreal_real
    ).aestronglyMeasurable, hasFiniteIntegral_iff_ofNNReal.2 ?_⟩
  exact (h.lintegral_compensated_le M c n).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top μ _))

 
theorem ae_exists_tendsto_compensated [IsFiniteMeasure μ] (M c : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∃ l : ℝ, Tendsto (fun n => (compensated z β ξ ζ M c n ω : ℝ)) atTop (𝓝 l) := by
  have hi := h.integrable_compensated M c
  have h1 : Submartingale (fun n ω => -(compensated z β ξ ζ M c n ω : ℝ)) ℱ μ := by
    refine submartingale_of_setIntegral_le_succ
      (fun n => (h.measurable_compensated M c n).coe_nnreal_real.neg.stronglyMeasurable)
      (fun n => (hi n).neg) fun n A hA => ?_
    rw [integral_neg, integral_neg, neg_le_neg_iff]
    have h2 := h.setLIntegral_compensated_succ_le M c n hA
    rw [lintegral_coe_eq_integral _ (hi (n + 1)).integrableOn,
      lintegral_coe_eq_integral _ (hi n).integrableOn] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun ω => NNReal.coe_nonneg _)).1 h2
  have h3 : ⨆ n, eLpNorm (fun ω => -(compensated z β ξ ζ M c n ω : ℝ)) 1 μ < ∞ := by
    refine lt_of_le_of_lt (iSup_le fun n => ?_)
      (ENNReal.mul_lt_top (ENNReal.coe_lt_top (r := M + c)) (measure_lt_top μ Set.univ))
    refine le_trans (le_of_eq ?_) (h.lintegral_compensated_le M c n)
    change eLpNorm (-fun ω => (compensated z β ξ ζ M c n ω : ℝ)) 1 μ = _
    rw [eLpNorm_neg, eLpNorm_one_eq_lintegral_eNorm (hi n).aestronglyMeasurable]
    exact lintegral_congr fun ω => NNReal.eNorm_eq _
  filter_upwards [h1.exists_ae_tendsto_of_bdd h3] with ω hω
  obtain ⟨l, hl⟩ := hω
  exact ⟨-l, hl.neg.congr fun n => neg_neg _⟩



theorem ae_tendsto [IsFiniteMeasure μ] : ∀ᵐ ω ∂μ, (Summable fun n => β n ω) →
    (Summable fun n => ξ n ω) →
      (∃ l, Tendsto (fun n => z n ω) atTop (𝓝 l)) ∧ Summable fun n => ζ n ω := by
  have h1 : ∀ᵐ ω ∂μ, ∀ M c : ℕ, ∃ l : ℝ,
      Tendsto (fun n => (compensated z β ξ ζ M c n ω : ℝ)) atTop (𝓝 l) :=
    ae_all_iff.2 fun M => ae_all_iff.2 fun c => h.ae_exists_tendsto_compensated M c
  filter_upwards [h1] with ω hω hβ hξ
  obtain ⟨M, hM⟩ := exists_nat_ge (z 0 ω)
  obtain ⟨c, hc⟩ := exists_nat_ge (∑' k, ξ k ω)
  obtain ⟨l, hl⟩ := hω M c
  obtain ⟨G, hG⟩ := exists_growth_le hβ
  have hle (n : ℕ) : scaledSum β ξ n ω ≤ c := (scaledSum_le_tsum hξ n).trans hc
  have hU (n : ℕ) : compensated z β ξ ζ M c n ω =
      z n ω / growth β n ω + scaledSum β ζ n ω + (c - scaledSum β ξ n ω) :=
    Set.indicator_of_mem (show ω ∈ alive z β ξ M c n from ⟨hM, hle n⟩) _
  obtain ⟨C, hC⟩ := hl.bddAbove_range
  have hS (n : ℕ) : scaledSum β ζ n ω ≤ C.toNNReal := by
    refine NNReal.le_toNNReal_of_coe_le ((NNReal.coe_le_coe.2 ?_).trans (hC ⟨n, rfl⟩))
    rw [hU]
    exact (le_add_of_nonneg_left zero_le).trans (le_add_of_nonneg_right zero_le)
  have hlim {f : ℕ → ℝ≥0} (hf : Monotone f) {b : ℝ≥0} (hb : ∀ n, f n ≤ b) :
      ∃ s, Tendsto f atTop (𝓝 s) :=
    ⟨_, tendsto_atTop_ciSup hf ⟨b, by rintro _ ⟨n, rfl⟩; exact hb n⟩⟩
  obtain ⟨g, hg⟩ := hlim (growth_mono β ω) hG
  obtain ⟨s, hs⟩ := hlim (scaledSum_mono β ζ ω) hS
  obtain ⟨x, hx⟩ := hlim (scaledSum_mono β ξ ω) hle
  refine ⟨?_, ?_⟩
  · have h2 : Tendsto (fun n => (z n ω : ℝ)) atTop (𝓝 (g * (l - s - (c - x)))) := by
      have h3 := (NNReal.tendsto_coe.2 hg).mul ((hl.sub (NNReal.tendsto_coe.2 hs)).sub
        ((tendsto_const_nhds (x := (c : ℝ))).sub (NNReal.tendsto_coe.2 hx)))
      refine h3.congr fun n => ?_
      have h4 : (growth β n ω : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (growth_pos β n ω).ne'
      rw [hU, NNReal.coe_add, NNReal.coe_add, NNReal.coe_sub (hle n), NNReal.coe_div,
        NNReal.coe_natCast]
      field_simp
      ring
    have h5 : 0 ≤ (g : ℝ) * (l - s - (c - x)) := ge_of_tendsto' h2 fun n => (z n ω).coe_nonneg
    exact ⟨⟨_, h5⟩, NNReal.tendsto_coe.1 h2⟩
  · refine NNReal.summable_of_sum_range_le (c := G * C.toNNReal) fun n => ?_
    refine le_trans ?_ (mul_le_mul_right (hS n) G)
    rw [scaledSum, mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [mul_div_assoc', le_div_iff₀ (growth_pos β _ ω), mul_comm]
    exact mul_le_mul_left (hG _) _

end IsAlmostSupermartingale



theorem ae_tendsto_of_condExp_le [IsFiniteMeasure μ] {z β ξ ζ : ℕ → Ω → ℝ}
    (hz : StronglyAdapted ℱ z) (hβ : StronglyAdapted ℱ β) (hξ : StronglyAdapted ℱ ξ)
    (hζ : StronglyAdapted ℱ ζ) (hz0 : ∀ n ω, 0 ≤ z n ω) (hβ0 : ∀ n ω, 0 ≤ β n ω)
    (hξ0 : ∀ n ω, 0 ≤ ξ n ω) (hζ0 : ∀ n ω, 0 ≤ ζ n ω) (hi : ∀ n, Integrable (z n) μ)
    (h : ∀ n, μ[z (n + 1) | ℱ n] ≤ᵐ[μ] fun ω => (1 + β n ω) * z n ω + ξ n ω - ζ n ω) :
    ∀ᵐ ω ∂μ, (Summable fun n => β n ω) → (Summable fun n => ξ n ω) →
      (∃ l, Tendsto (fun n => z n ω) atTop (𝓝 l)) ∧ Summable fun n => ζ n ω := by
  have h1 : IsAlmostSupermartingale μ ℱ (fun n ω => (z n ω).toNNReal)
      (fun n ω => (β n ω).toNNReal) (fun n ω => (ξ n ω).toNNReal) fun n ω => (ζ n ω).toNNReal :=
    { measurable_z := fun n => (hz n).measurable.real_toNNReal
      measurable_β := fun n => (hβ n).measurable.real_toNNReal
      measurable_ξ := fun n => (hξ n).measurable.real_toNNReal
      measurable_ζ := fun n => (hζ n).measurable.real_toNNReal
      condLExp_add_le := fun n => by
        have h2 := condLExp_ofReal (ℱ.le n) (hi (n + 1)) (ae_of_all μ (hz0 (n + 1)))
        filter_upwards [h2, h n, condExp_nonneg (m := ℱ n) (ae_of_all μ (hz0 (n + 1)))]
          with ω h3 h4 h5
        have h6 : μ⁻[fun ω => ((z (n + 1) ω).toNNReal : ℝ≥0∞) | ℱ n] ω =
          ENNReal.ofReal (μ[z (n + 1) | ℱ n] ω) := h3
        rw [h6, ENNReal.ofReal, ← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
        push_cast
        rw [Real.coe_toNNReal _ h5, Real.coe_toNNReal _ (hz0 n ω), Real.coe_toNNReal _ (hβ0 n ω),
          Real.coe_toNNReal _ (hξ0 n ω), Real.coe_toNNReal _ (hζ0 n ω)]
        linarith }
  filter_upwards [h1.ae_tendsto] with ω h2 h3 h4
  obtain ⟨⟨l, hl⟩, h5⟩ := h2 h3.toNNReal h4.toNNReal
  refine ⟨⟨l, (NNReal.tendsto_coe.2 hl).congr fun n => Real.coe_toNNReal _ (hz0 n ω)⟩, ?_⟩
  exact (NNReal.summable_coe.2 h5).congr fun n => Real.coe_toNNReal _ (hζ0 n ω)

end CovarianceLoss.DriftConvergence

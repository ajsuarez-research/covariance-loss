import CovarianceLoss.LocalizedSampling.MatrixLimit
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.MeasureTheory.Integral.Prod















namespace CovarianceLoss.LocalizedSampling

open MeasureTheory Filter Function Set
open scoped Topology RealInnerProductSpace

section Fubini

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {ν : Measure ℝ} [SFinite ν]
  {f : ℝ → Ω → ℝ} {b : ℝ → ℝ}

omit [SFinite P] in
 
theorem integral_norm_mul_le {g g' : Ω → ℝ} {c c' : ℝ} (hg : MemLp g 2 P) (hg' : MemLp g' 2 P)
    (h : √(∫ ω, g ω ^ 2 ∂P) ≤ c) (h' : √(∫ ω, g' ω ^ 2 ∂P) ≤ c') :
    ∫ ω, ‖g ω * g' ω‖ ∂P ≤ c * c' := by
  have h1 := integral_mul_norm_le_Lp_mul_Lq (μ := P) Real.HolderConjugate.two_two
    (f := g) (g := g') (by simpa using hg) (by simpa using hg')
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs] at h1
  simp only [Real.norm_eq_abs, abs_mul]
  exact h1.trans (mul_le_mul h h' (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans h))

omit [SFinite ν] in


theorem integrable_mul_prod (hf : StronglyMeasurable (uncurry f)) (hb : Integrable b ν)
    (h : ∀ᵐ s ∂ν, MemLp (f s) 2 P ∧ √(∫ ω, f s ω ^ 2 ∂P) ≤ b s) :
    Integrable (uncurry fun (z : ℝ × ℝ) ω => f z.1 ω * f z.2 ω) ((ν.prod ν).prod P) := by
  have hm : StronglyMeasurable (uncurry fun (z : ℝ × ℝ) ω => f z.1 ω * f z.2 ω) :=
    (hf.comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hf.comp_measurable ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have h1 : ∀ᵐ z ∂ν.prod ν, (MemLp (f z.1) 2 P ∧ √(∫ ω, f z.1 ω ^ 2 ∂P) ≤ b z.1) ∧
      MemLp (f z.2) 2 P ∧ √(∫ ω, f z.2 ω ^ 2 ∂P) ≤ b z.2 :=
    (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [h1] with z hz
    exact hz.1.1.integrable_mul hz.2.1
  · refine (hb.mul_prod hb).mono' hm.norm.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [h1] with z hz
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact integral_norm_mul_le hz.1.1 hz.2.1 hz.1.2 hz.2.2

 
theorem integral_sq_integral (hf : StronglyMeasurable (uncurry f)) (hb : Integrable b ν)
    (h : ∀ᵐ s ∂ν, MemLp (f s) 2 P ∧ √(∫ ω, f s ω ^ 2 ∂P) ≤ b s) :
    ∫ ω, (∫ s, f s ω ∂ν) ^ 2 ∂P = ∫ z, ∫ ω, f z.1 ω * f z.2 ω ∂P ∂ν.prod ν := by
  rw [integral_integral_swap (integrable_mul_prod hf hb h)]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [sq]
  exact (integral_prod_mul (fun s => f s ω) fun t => f t ω).symm

end Fubini

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ν : Measure ℝ} [SFinite ν] {κ : ℝ → H}

omit [InnerProductSpace ℝ H] [CompleteSpace H] [SFinite ν] in
 
theorem integrable_tail (hκ : StronglyMeasurable κ) (hb : Integrable (fun s => √s * ‖κ s‖) ν)
    {r : ℝ} (hr : 0 < r) : Integrable ((Ioi r).indicator κ) ν := by
  refine (hb.const_mul (√r)⁻¹).mono' (hκ.indicator measurableSet_Ioi).aestronglyMeasurable
    (.of_forall fun s => ?_)
  by_cases hs : s ∈ Ioi r
  · rw [indicator_of_mem hs, ← mul_assoc]
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    rw [inv_mul_eq_div, one_le_div (Real.sqrt_pos.2 hr)]
    exact Real.sqrt_le_sqrt (le_of_lt hs)
  · rw [indicator_of_notMem hs, norm_zero]
    positivity

omit [InnerProductSpace ℝ H] [CompleteSpace H] [SFinite ν] in
 
theorem integral_lt_lt {s t : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1) (c : ℝ) :
    ∫ r in Ioo (0 : ℝ) 1, (if r < s ∧ r < t then c else 0) = min s t * c := by
  have e : (fun r : ℝ => if r < s ∧ r < t then c else 0) =
      (Iio (min s t)).indicator fun _ => c := by
    funext r
    simp only [indicator, mem_Iio, lt_min_iff]
  have h0 : 0 < min s t := lt_min hs.1 ht.1
  have h1 : Ioo (0 : ℝ) 1 ∩ Iio (min s t) = Ioo 0 (min s t) := by
    ext r
    simp only [mem_inter_iff, mem_Ioo, mem_Iio]
    exact ⟨fun h => ⟨h.1.1, h.2⟩,
      fun h => ⟨⟨h.1, h.2.trans_le ((min_le_left _ _).trans hs.2)⟩, h.2⟩⟩
  rw [e, setIntegral_indicator measurableSet_Iio, h1, setIntegral_const, Real.volume_real_Ioo_of_le
    h0.le, sub_zero, smul_eq_mul]



theorem integral_min_inner (hκ : StronglyMeasurable κ) (hν : ∀ᵐ s ∂ν, s ∈ Ioc (0 : ℝ) 1)
    (hb : Integrable (fun s => √s * ‖κ s‖) ν) (Γ : H →L[ℝ] H) :
    ∫ z, min z.1 z.2 * ⟪κ z.1, Γ (κ z.2)⟫ ∂ν.prod ν =
      ∫ r in Ioo (0 : ℝ) 1, ⟪∫ s, (Ioi r).indicator κ s ∂ν, Γ (∫ s, (Ioi r).indicator κ s ∂ν)⟫ := by
  have hlt : MeasurableSet {z : ℝ × ℝ | z.2 < z.1} := measurableSet_lt measurable_snd measurable_fst
  have hφ : StronglyMeasurable (uncurry fun (s r : ℝ) => (Ioi r).indicator κ s) := by
    have e : (uncurry fun (s r : ℝ) => (Ioi r).indicator κ s) =
        {z : ℝ × ℝ | z.2 < z.1}.indicator fun z => κ z.1 := by
      funext z
      rfl
    rw [e]
    exact (hκ.comp_measurable measurable_fst).indicator hlt
  have hf : StronglyMeasurable (uncurry fun (s r : ℝ) => ‖(Ioi r).indicator κ s‖) := hφ.norm
  have hsec (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) :
      ∫ r in Ioo (0 : ℝ) 1, ‖(Ioi r).indicator κ s‖ ^ 2 = s * ‖κ s‖ ^ 2 := by
    have h := integral_lt_lt hs hs (‖κ s‖ ^ 2)
    rw [min_self] at h
    rw [← h]
    refine integral_congr_ae (.of_forall fun r => ?_)
    simp only [indicator, mem_Ioi, and_self]
    split_ifs
    · rfl
    · rw [norm_zero, zero_pow two_ne_zero]
  have hint3 := integrable_mul_prod (P := volume.restrict (Ioo (0 : ℝ) 1)) hf hb (by
    filter_upwards [hν] with s hs
    refine ⟨MemLp.of_bound (hf.comp_measurable measurable_prodMk_left).aestronglyMeasurable ‖κ s‖
      (.of_forall fun r => ?_), ?_⟩
    · rw [norm_norm]
      exact norm_indicator_le_norm_self _ _
    · rw [hsec s hs, Real.sqrt_mul hs.1.le, Real.sqrt_sq (norm_nonneg _)])
  have hint : Integrable (uncurry fun (z : ℝ × ℝ) (r : ℝ) =>
      ⟪(Ioi r).indicator κ z.1, Γ ((Ioi r).indicator κ z.2)⟫)
        ((ν.prod ν).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    refine (hint3.const_mul ‖Γ‖).mono' ?_ (.of_forall fun z => ?_)
    · have h1 : StronglyMeasurable fun z : (ℝ × ℝ) × ℝ => (Ioi z.2).indicator κ z.1.1 :=
        hφ.comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      have h2 : StronglyMeasurable fun z : (ℝ × ℝ) × ℝ => (Ioi z.2).indicator κ z.1.2 :=
        hφ.comp_measurable ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      exact (h1.inner (Γ.continuous.comp_stronglyMeasurable h2)).aestronglyMeasurable
    · change ‖⟪(Ioi z.2).indicator κ z.1.1, Γ ((Ioi z.2).indicator κ z.1.2)⟫‖ ≤
        ‖Γ‖ * (‖(Ioi z.2).indicator κ z.1.1‖ * ‖(Ioi z.2).indicator κ z.1.2‖)
      refine (abs_real_inner_le_norm _ _).trans ?_
      calc _ ≤ ‖(Ioi z.2).indicator κ z.1.1‖ * (‖Γ‖ * ‖(Ioi z.2).indicator κ z.1.2‖) :=
            mul_le_mul_of_nonneg_left (Γ.le_opNorm _) (norm_nonneg _)
        _ = _ := by ring
  have hswap := integral_integral_swap hint
  have hleft : ∫ z : ℝ × ℝ, (∫ r in Ioo (0 : ℝ) 1,
      ⟪(Ioi r).indicator κ z.1, Γ ((Ioi r).indicator κ z.2)⟫) ∂ν.prod ν =
        ∫ z, min z.1 z.2 * ⟪κ z.1, Γ (κ z.2)⟫ ∂ν.prod ν := by
    refine integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hν,
      Measure.quasiMeasurePreserving_snd.ae hν] with z h1 h2
    rw [← integral_lt_lt h1 h2]
    refine integral_congr_ae (.of_forall fun r => ?_)
    simp only [indicator, mem_Ioi]
    by_cases h3 : r < z.1 <;> by_cases h4 : r < z.2 <;> simp [h3, h4]
  rw [← hleft, hswap]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hi := integrable_tail hκ hb hr.1
  have hi2 : Integrable (fun z : ℝ × ℝ => ⟪(Ioi r).indicator κ z.1, Γ ((Ioi r).indicator κ z.2)⟫)
      (ν.prod ν) := by
    refine (hi.norm.mul_prod (hi.norm.const_mul ‖Γ‖)).mono' ?_ (.of_forall fun z => ?_)
    · have h1 : StronglyMeasurable fun z : ℝ × ℝ => (Ioi r).indicator κ z.1 :=
        (hκ.indicator measurableSet_Ioi).comp_measurable measurable_fst
      have h2 : StronglyMeasurable fun z : ℝ × ℝ => (Ioi r).indicator κ z.2 :=
        (hκ.indicator measurableSet_Ioi).comp_measurable measurable_snd
      exact (h1.inner (Γ.continuous.comp_stronglyMeasurable h2)).aestronglyMeasurable
    · exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (Γ.le_opNorm _) (norm_nonneg _))
  change ∫ z, ⟪(Ioi r).indicator κ z.1, Γ ((Ioi r).indicator κ z.2)⟫ ∂ν.prod ν = _
  rw [integral_prod _ hi2]
  have h1 (s : ℝ) : ∫ t, ⟪(Ioi r).indicator κ s, Γ ((Ioi r).indicator κ t)⟫ ∂ν =
      ⟪Γ (∫ t, (Ioi r).indicator κ t ∂ν), (Ioi r).indicator κ s⟫ := by
    rw [integral_inner (Γ.integrable_comp hi), Γ.integral_comp_comm hi, real_inner_comm]
  simp only [h1]
  rw [integral_inner hi, real_inner_comm]



structure BrownianMoments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Γ : H →L[ℝ] H)
    (W : ℝ → Ω → H) : Prop where
  measurable : StronglyMeasurable (uncurry W)
  memLp : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x, MemLp (fun ω => ⟪x, W s ω⟫) 2 P
  centred : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x, ∫ ω, ⟪x, W s ω⟫ ∂P = 0
  moment : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y,
    ∫ ω, ⟪x, W s ω⟫ * ⟪y, W t ω⟫ ∂P = min s t * ⟪x, Γ y⟫

namespace BrownianMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Γ : H →L[ℝ] H}
  {W : ℝ → Ω → H}

omit [CompleteSpace H] [IsProbabilityMeasure P] in
theorem sqrt_moment_le (hW : BrownianMoments P Γ W) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (x : H) :
    √(∫ ω, ⟪x, W s ω⟫ ^ 2 ∂P) ≤ √‖Γ‖ * (√s * ‖x‖) := by
  simp only [sq]
  rw [hW.moment s hs s hs, min_self]
  have h1 : ⟪x, Γ x⟫ ≤ ‖Γ‖ * ‖x‖ ^ 2 := by
    refine (real_inner_le_norm _ _).trans ?_
    calc ‖x‖ * ‖Γ x‖ ≤ ‖x‖ * (‖Γ‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (Γ.le_opNorm _) (norm_nonneg _)
      _ = _ := by ring
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h1 hs.1.le)).trans (le_of_eq ?_)
  rw [show s * (‖Γ‖ * ‖x‖ ^ 2) = ‖Γ‖ * (s * ‖x‖ ^ 2) by ring, Real.sqrt_mul (norm_nonneg _),
    Real.sqrt_mul hs.1.le, Real.sqrt_sq (norm_nonneg _)]

omit [CompleteSpace H] [IsProbabilityMeasure P] in
theorem stronglyMeasurable_weighted (hW : BrownianMoments P Γ W) (hκ : StronglyMeasurable κ) :
    StronglyMeasurable (uncurry fun s ω => ⟪κ s, W s ω⟫) :=
  (hκ.comp_measurable measurable_fst).inner hW.measurable

omit [CompleteSpace H] [SFinite ν] in
 
theorem integrable_weighted (hW : BrownianMoments P Γ W) (hκ : StronglyMeasurable κ)
    (hν : ∀ᵐ s ∂ν, s ∈ Ioc (0 : ℝ) 1) (hb : Integrable (fun s => √s * ‖κ s‖) ν) :
    Integrable (uncurry fun s ω => ⟪κ s, W s ω⟫) (ν.prod P) := by
  have hm := hW.stronglyMeasurable_weighted hκ
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [hν] with s hs
    exact (hW.memLp s hs (κ s)).integrable one_le_two
  · refine (hb.const_mul √‖Γ‖).mono' hm.norm.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [hν] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have h1 := integral_norm_mul_le (P := P) (hW.memLp s hs (κ s)) (memLp_const (1 : ℝ))
      (hW.sqrt_moment_le hs (κ s)) (c' := 1) (by simp)
    simpa using h1

 
theorem integral_sq (hW : BrownianMoments P Γ W) (hκ : StronglyMeasurable κ)
    (hν : ∀ᵐ s ∂ν, s ∈ Ioc (0 : ℝ) 1) (hb : Integrable (fun s => √s * ‖κ s‖) ν) :
    ∫ ω, (∫ s, ⟪κ s, W s ω⟫ ∂ν) ^ 2 ∂P =
      ∫ r in Ioo (0 : ℝ) 1, ⟪∫ s, (Ioi r).indicator κ s ∂ν, Γ (∫ s, (Ioi r).indicator κ s ∂ν)⟫ := by
  rw [integral_sq_integral (hW.stronglyMeasurable_weighted hκ) (hb.const_mul √‖Γ‖)
    (hν.mono fun s hs => ⟨hW.memLp s hs (κ s), hW.sqrt_moment_le hs (κ s)⟩),
    ← integral_min_inner hκ hν hb Γ]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hν,
    Measure.quasiMeasurePreserving_snd.ae hν] with z h1 h2
  exact hW.moment _ h1 _ h2 _ _

omit [CompleteSpace H] in
 
theorem integral_eq_zero (hW : BrownianMoments P Γ W) (hκ : StronglyMeasurable κ)
    (hν : ∀ᵐ s ∂ν, s ∈ Ioc (0 : ℝ) 1) (hb : Integrable (fun s => √s * ‖κ s‖) ν) :
    ∫ ω, ∫ s, ⟪κ s, W s ω⟫ ∂ν ∂P = 0 := by
  rw [← integral_integral_swap (hW.integrable_weighted hκ hν hb)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hν] with s hs
  exact hW.centred s hs (κ s)

end BrownianMoments

end CovarianceLoss.LocalizedSampling

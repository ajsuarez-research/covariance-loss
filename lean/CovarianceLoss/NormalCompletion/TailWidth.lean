import CovarianceLoss.NormalCompletion.Completion
import CovarianceLoss.GaussianInterval.CallWidth












namespace CovarianceLoss.NormalCompletion

open MeasureTheory ProbabilityTheory Filter Set
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology unitInterval

section Tail

 
noncomputable def tailSq (z x : ℝ) : ℝ := max (x ^ 2 - z ^ 2) 0

theorem tailSq_nonneg (z x : ℝ) : 0 ≤ tailSq z x := le_max_right _ _

theorem continuous_tailSq (z : ℝ) : Continuous (tailSq z) := by
  unfold tailSq
  fun_prop

theorem tailSq_le_sq (z x : ℝ) : tailSq z x ≤ x ^ 2 :=
  max_le (by linarith [sq_nonneg z]) (sq_nonneg x)

theorem ofReal_tailSq (z x : ℝ) : ENNReal.ofReal (tailSq z x) = ENNReal.ofReal (x ^ 2 - z ^ 2) := by
  rw [tailSq, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]

theorem integrable_tailSq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} (z : ℝ)
    (h : MemLp X 2 μ) : Integrable (fun ω => tailSq z (X ω)) μ :=
  h.integrable_sq.mono ((continuous_tailSq z).comp_aestronglyMeasurable h.aestronglyMeasurable)
    (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (tailSq_nonneg _ _), Real.norm_of_nonneg (sq_nonneg _)]
      exact tailSq_le_sq _ _)

theorem memLp_shift (x s : ℝ) : MemLp (fun y : ℝ => x + s * y) 2 (gaussianReal 0 1) :=
  (memLp_const x).add ((memLp_id_gaussianReal 2).const_mul s)





theorem tailSq_lt_integral (z x : ℝ) {s : ℝ} (hs : 0 < s) :
    tailSq z x < ∫ y, tailSq z (x + s * y) ∂(gaussianReal 0 1) := by
  have hi := integrable_tailSq z (memLp_shift x s)
  rcases le_or_gt (x ^ 2) (z ^ 2) with hx | hx
  · rw [show tailSq z x = 0 from max_eq_right (by linarith)]
    rw [integral_pos_iff_support_of_nonneg (fun y => tailSq_nonneg _ _) hi]
    have hU : IsOpen {y : ℝ | z ^ 2 < (x + s * y) ^ 2} := isOpen_lt (by fun_prop) (by fun_prop)
    have hne : {y : ℝ | z ^ 2 < (x + s * y) ^ 2}.Nonempty := by
      refine ⟨(|z| + 1 - x) / s, ?_⟩
      rw [mem_ofPred_eq, mul_div_cancel₀ _ hs.ne', add_sub_cancel, ← sq_abs z]
      exact pow_lt_pow_left₀ (by linarith) (abs_nonneg z) two_ne_zero
    refine lt_of_lt_of_le (pos_iff_ne_zero.2 fun h0 => ?_) (measure_mono (fun y hy => ?_) :
      gaussianReal 0 1 {y : ℝ | z ^ 2 < (x + s * y) ^ 2} ≤ _)
    · exact (hU.measure_pos volume hne).ne' (gaussianReal_absolutelyContinuous' 0 one_ne_zero h0)
    · have hy' : z ^ 2 < (x + s * y) ^ 2 := hy
      exact (lt_max_of_lt_left (sub_pos.2 hy')).ne'
  · have h1 : ∫ y, (x ^ 2 - z ^ 2 + (2 * x * s * y + s ^ 2 * y ^ 2)) ∂(gaussianReal 0 1) =
        x ^ 2 - z ^ 2 + s ^ 2 := by
      have h2 : Integrable (fun y : ℝ => 2 * x * s * y) (gaussianReal 0 1) :=
        ((memLp_id_gaussianReal 2).integrable (by norm_num)).const_mul _
      have h3 : Integrable (fun y : ℝ => s ^ 2 * y ^ 2) (gaussianReal 0 1) :=
        (memLp_id_gaussianReal 2).integrable_sq.const_mul _
      have h4 := integral_add (integrable_const (μ := gaussianReal 0 1) (x ^ 2 - z ^ 2)) (h2.add h3)
      have h5 := integral_add h2 h3
      rw [integral_const_mul, integral_normal_id, integral_const_mul, integral_normal_sq] at h5
      refine h4.trans ?_
      rw [show ∫ a, ((fun y : ℝ => 2 * x * s * y) + fun y : ℝ => s ^ 2 * y ^ 2) a
        ∂(gaussianReal 0 1) = _ from h5]
      simp
    have h2 : ∫ y, (x ^ 2 - z ^ 2 + (2 * x * s * y + s ^ 2 * y ^ 2)) ∂(gaussianReal 0 1) ≤
        ∫ y, tailSq z (x + s * y) ∂(gaussianReal 0 1) := by
      refine integral_mono ?_ hi fun y => ?_
      · exact (integrable_const _).add
          ((((memLp_id_gaussianReal 2).integrable (by norm_num)).const_mul _).add
            ((memLp_id_gaussianReal 2).integrable_sq.const_mul _))
      · refine le_trans (le_of_eq ?_) (le_max_left _ _)
        ring
    rw [show tailSq z x = x ^ 2 - z ^ 2 from max_eq_left (by linarith)]
    linarith [pow_pos hs 2]

theorem tailSq_le_integral (z x : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    tailSq z x ≤ ∫ y, tailSq z (x + s * y) ∂(gaussianReal 0 1) := by
  rcases hs.eq_or_lt with rfl | hs
  · simp
  · exact (tailSq_lt_integral z x hs).le

variable {ρ : ProbabilityMeasure (ℝ × I)}

 
noncomputable def noiseMean (z : ℝ) (p : ℝ × I) : ℝ :=
  ∫ y, tailSq z (complete (p, y)) ∂(gaussianReal 0 1)

theorem noiseMean_eq (z : ℝ) (p : ℝ × I) : noiseMean z p =
    ∫ y, tailSq z (p.1 + √(1 - (p.2 : ℝ)) * y) ∂(gaussianReal 0 1) := by
  simp only [noiseMean, complete]

theorem integrable_noiseMean (h : ρ ∈ completions) (z : ℝ) :
    Integrable (noiseMean z) (ρ : Measure (ℝ × I)) :=
  (integrable_tailSq z (memLp_complete h)).integral_prod_left

 
theorem tailSq_le_noiseMean (z : ℝ) (p : ℝ × I) : tailSq z p.1 ≤ noiseMean z p := by
  rw [noiseMean_eq]
  exact tailSq_le_integral z p.1 (Real.sqrt_nonneg _)

 
theorem tailSq_lt_noiseMean (z : ℝ) {p : ℝ × I} (hp : (p.2 : ℝ) < 1) :
    tailSq z p.1 < noiseMean z p := by
  rw [noiseMean_eq]
  exact tailSq_lt_integral z p.1 (Real.sqrt_pos.2 (sub_pos.2 hp))

 
theorem integral_noiseMean (h : ρ ∈ completions) (z : ℝ) :
    ∫ p, noiseMean z p ∂(ρ : Measure (ℝ × I)) = ∫ x, tailSq z x ∂(gaussianReal 0 1) := by
  have h1 := integral_map (μ := (ρ : Measure (ℝ × I)).prod (gaussianReal 0 1)) (φ := complete)
    continuous_complete.measurable.aemeasurable (f := tailSq z)
    (continuous_tailSq z).aestronglyMeasurable
  rw [map_complete h] at h1
  rw [h1]
  exact (integral_prod _ (integrable_tailSq z (memLp_complete h))).symm

 
theorem integral_tailSq_le (h : ρ ∈ completions) (z : ℝ) :
    ∫ p, tailSq z p.1 ∂(ρ : Measure (ℝ × I)) ≤ ∫ x, tailSq z x ∂(gaussianReal 0 1) := by
  rw [← integral_noiseMean h z]
  exact integral_mono (integrable_tailSq z (memLp_fst h)) (integrable_noiseMean h z)
    (tailSq_le_noiseMean z)

 
theorem ae_eq_one_of_integral_eq (h : ρ ∈ completions) {z : ℝ}
    (heq : ∫ p, tailSq z p.1 ∂(ρ : Measure (ℝ × I)) = ∫ x, tailSq z x ∂(gaussianReal 0 1)) :
    ∀ᵐ p ∂(ρ : Measure (ℝ × I)), p.2 = 1 := by
  rw [← integral_noiseMean h z] at heq
  have h1 := (integral_eq_iff_of_ae_le (integrable_tailSq z (memLp_fst h))
    (integrable_noiseMean h z) (ae_of_all _ (tailSq_le_noiseMean z))).1 heq
  filter_upwards [h1] with p hp
  by_contra hne
  exact (tailSq_lt_noiseMean z (lt_of_le_of_ne p.2.2.2 fun h3 => hne (Subtype.ext h3))).ne hp

 
theorem map_fst_eq_stdNormal (h : ρ ∈ completions)
    (h1 : ∀ᵐ p ∂(ρ : Measure (ℝ × I)), p.2 = 1) : ρ.map Prod.fst = stdNormal := by
  refine Subtype.ext ?_
  change (ρ : Measure (ℝ × I)).map Prod.fst = gaussianReal 0 1
  rw [← map_complete h]
  have h2 : complete =ᵐ[(ρ : Measure (ℝ × I)).prod (gaussianReal 0 1)] fun q => q.1.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1] with q hq
    rw [complete, hq]
    simp
  rw [Measure.map_congr h2, show (fun q : (ℝ × I) × ℝ => q.1.1) = Prod.fst ∘ Prod.fst from rfl,
    ← Measure.map_map measurable_fst measurable_fst]
  simp

end Tail

section Width

variable {u₀ : ℝ}

 
noncomputable def tailLevels (u₀ : ℝ) : Set ℝ := Ioo 0 ((1 - u₀) / 2) ∪ Ioo ((1 + u₀) / 2) 1

theorem measurableSet_tailLevels (u₀ : ℝ) : MeasurableSet (tailLevels u₀) :=
  measurableSet_Ioo.union measurableSet_Ioo

theorem tailLevels_subset (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1) : tailLevels u₀ ⊆ Ioo 0 1 :=
  union_subset (Ioo_subset_Ioo_right (by linarith [hu₀.1]))
    (Ioo_subset_Ioo_left (by linarith [hu₀.1]))

 
theorem volume_tailLevels (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1) :
    volume (tailLevels u₀) = ENNReal.ofReal (1 - u₀) := by
  rw [tailLevels, measure_union _ measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_add (by linarith [hu₀.2]) (by linarith [hu₀.2])]
  · congr 1
    ring
  · rw [disjoint_left]
    exact fun p h1 h2 => absurd h1.2 (not_lt.2 (by linarith [h2.1, hu₀.1]))

 
theorem lintegral_pairing_tail (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u in Ioo u₀ 1, (F ((1 + u) / 2) + F ((1 - u) / 2)) = 2 * ∫⁻ p in tailLevels u₀, F p := by
  have h1 := lintegral_pairing (F := (tailLevels u₀).indicator F)
    (hF.indicator (measurableSet_tailLevels u₀))
  have h2 : ∫⁻ p in Ioo (0 : ℝ) 1, (tailLevels u₀).indicator F p = ∫⁻ p in tailLevels u₀, F p := by
    rw [lintegral_indicator (measurableSet_tailLevels u₀),
      Measure.restrict_restrict (measurableSet_tailLevels u₀),
      inter_eq_left.2 (tailLevels_subset hu₀)]
  rw [h2] at h1
  rw [← h1, ← Ioc_union_Ioo_eq_Ioo hu₀.1.le hu₀.2, lintegral_union measurableSet_Ioo
    (disjoint_left.2 fun u (h1 : u ∈ Ioc 0 u₀) (h2 : u ∈ Ioo u₀ 1) => absurd h1.2 (not_le.2 h2.1))]
  have h3 : ∫⁻ u in Ioc 0 u₀, ((tailLevels u₀).indicator F ((1 + u) / 2) +
      (tailLevels u₀).indicator F ((1 - u) / 2)) = 0 := by
    rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioc fun u hu => ?_, lintegral_zero]
    have h4 : (1 + u) / 2 ∉ tailLevels u₀ := by
      rintro (h5 | h5)
      · linarith [h5.2, hu.1, hu₀.1]
      · linarith [h5.1, hu.2]
    have h6 : (1 - u) / 2 ∉ tailLevels u₀ := by
      rintro (h5 | h5)
      · linarith [h5.2, hu.2]
      · linarith [h5.1, hu.1, hu₀.1]
    rw [indicator_of_notMem h4, indicator_of_notMem h6, add_zero]
  rw [h3, zero_add]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  have h4 : (1 + u) / 2 ∈ tailLevels u₀ := Or.inr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h5 : (1 - u) / 2 ∈ tailLevels u₀ := Or.inl ⟨by linarith [hu.2], by linarith [hu.1]⟩
  simp only [indicator_of_mem h4, indicator_of_mem h5]

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

 
theorem lintegral_sq_lawHalfWidth_le_tail (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ u in Ioo u₀ 1, ENNReal.ofReal (lawHalfWidth ν u ^ 2) ≤
      ∫⁻ p in tailLevels u₀, ENNReal.ofReal (lawQuantile ν p ^ 2) := by
  have hF : Measurable fun p => ENNReal.ofReal (lawQuantile ν p ^ 2) :=
    ((measurable_lawQuantile_right ν).pow_const 2).ennreal_ofReal
  refine (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 ?_
  rw [← lintegral_pairing_tail hu₀ hF, ← lintegral_const_mul _
    ((measurable_lawHalfWidth_right ν).pow_const 2).ennreal_ofReal]
  refine lintegral_mono fun u => ?_
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [lawHalfWidth]
  nlinarith [sq_nonneg (lawQuantile ν ((1 + u) / 2) + lawQuantile ν ((1 - u) / 2))]



theorem lintegral_tail_sq_le (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1) (z : ℝ) :
    ∫⁻ p in tailLevels u₀, ENNReal.ofReal (lawQuantile ν p ^ 2) ≤
      ENNReal.ofReal ((1 - u₀) * z ^ 2) + ∫⁻ x, ENNReal.ofReal (tailSq z x) ∂ν := by
  have hF : Measurable fun x : ℝ => ENNReal.ofReal (tailSq z x) :=
    (continuous_tailSq z).measurable.ennreal_ofReal
  calc ∫⁻ p in tailLevels u₀, ENNReal.ofReal (lawQuantile ν p ^ 2)
      ≤ ∫⁻ p in tailLevels u₀, (ENNReal.ofReal (z ^ 2) +
          ENNReal.ofReal (tailSq z (lawQuantile ν p))) := by
        refine lintegral_mono fun p => ?_
        rw [← ENNReal.ofReal_add (sq_nonneg z) (tailSq_nonneg _ _)]
        refine ENNReal.ofReal_le_ofReal ?_
        linarith [le_max_left (lawQuantile ν p ^ 2 - z ^ 2) 0,
          show tailSq z (lawQuantile ν p) = max (lawQuantile ν p ^ 2 - z ^ 2) 0 from rfl]
    _ = ENNReal.ofReal ((1 - u₀) * z ^ 2) +
          ∫⁻ p in tailLevels u₀, ENNReal.ofReal (tailSq z (lawQuantile ν p)) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, volume_tailLevels hu₀,
          mul_comm, ENNReal.ofReal_mul (by linarith [hu₀.2])]
    _ ≤ ENNReal.ofReal ((1 - u₀) * z ^ 2) + ∫⁻ x, ENNReal.ofReal (tailSq z x) ∂ν := by
        rw [← lintegral_comp_lawQuantile ν hF]
        exact add_le_add le_rfl (lintegral_mono_set (tailLevels_subset hu₀))

 
theorem lintegral_sq_centralQuantile_tail (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ u in Ioo u₀ 1, ENNReal.ofReal (centralQuantile u ^ 2) =
      ENNReal.ofReal ((1 - u₀) * centralQuantile u₀ ^ 2) +
        ∫⁻ x, ENNReal.ofReal (tailSq (centralQuantile u₀) x) ∂(gaussianReal 0 1) := by
  set z := centralQuantile u₀ with hz
  have hz0 : 0 < z := centralQuantile_pos hu₀
  have hF : Measurable fun x : ℝ => ENNReal.ofReal (tailSq z x) :=
    (continuous_tailSq z).measurable.ennreal_ofReal
  have hlow : ∀ u ∈ Ioo (0 : ℝ) 1, normalQuantile ((1 - u) / 2) = -centralQuantile u :=
    fun u hu => by
    rw [centralQuantile, ← normalQuantile_one_sub (by linarith [hu.1]) (by linarith [hu.2])]
    congr 1
    ring
  have hG : Measurable fun u => ENNReal.ofReal (tailSq z (centralQuantile u)) :=
    hF.comp measurable_centralQuantile
  have h1 : 2 * ∫⁻ x, ENNReal.ofReal (tailSq z x) ∂(gaussianReal 0 1) =
      2 * ∫⁻ u in Ioo u₀ 1, ENNReal.ofReal (tailSq z (centralQuantile u)) := by
    rw [← lintegral_endpoints (gaussianReal 0 1) hF, lawQuantile_gaussianReal,
      ← Ioc_union_Ioo_eq_Ioo hu₀.1.le hu₀.2, lintegral_union measurableSet_Ioo
        (disjoint_left.2 fun u (h1 : u ∈ Ioc 0 u₀) (h2 : u ∈ Ioo u₀ 1) =>
          absurd h1.2 (not_le.2 h2.1)),
      ← lintegral_const_mul _ hG]
    have h2 : ∫⁻ u in Ioc 0 u₀, (ENNReal.ofReal (tailSq z (normalQuantile ((1 + u) / 2))) +
        ENNReal.ofReal (tailSq z (normalQuantile ((1 - u) / 2)))) = 0 := by
      rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioc fun u hu => ?_,
        lintegral_zero]
      have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans_lt hu₀.2⟩
      have h3 : tailSq z (centralQuantile u) = 0 := by
        refine max_eq_right (sub_nonpos.2 ?_)
        exact pow_le_pow_left₀ (centralQuantile_pos hu').le
          (centralQuantile_strictMonoOn.monotoneOn hu' hu₀ hu.2) 2
      have h4 : tailSq z (-centralQuantile u) = 0 := by rwa [tailSq, neg_sq]
      rw [hlow u hu', h4, show normalQuantile ((1 + u) / 2) = centralQuantile u from rfl, h3,
        ENNReal.ofReal_zero, add_zero]
    rw [h2, zero_add]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have h4 : tailSq z (-centralQuantile u) = tailSq z (centralQuantile u) := by
      rw [tailSq, neg_sq, tailSq]
    change ENNReal.ofReal (tailSq z (normalQuantile ((1 + u) / 2))) +
      ENNReal.ofReal (tailSq z (normalQuantile ((1 - u) / 2))) =
        2 * ENNReal.ofReal (tailSq z (centralQuantile u))
    rw [hlow u ⟨hu₀.1.trans hu.1, hu.2⟩, h4,
      show normalQuantile ((1 + u) / 2) = centralQuantile u from rfl, two_mul]
  rw [(ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 h1,
    show ENNReal.ofReal ((1 - u₀) * z ^ 2) = ∫⁻ _ in Ioo u₀ 1, ENNReal.ofReal (z ^ 2) by
      rw [setLIntegral_const, Real.volume_Ioo, ENNReal.ofReal_mul (by linarith [hu₀.2]), mul_comm],
    ← lintegral_add_left measurable_const]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  have h2 : z ^ 2 ≤ centralQuantile u ^ 2 := pow_le_pow_left₀ hz0.le
    (centralQuantile_strictMonoOn.monotoneOn hu₀ ⟨hu₀.1.trans hu.1, hu.2⟩ hu.1.le) 2
  change ENNReal.ofReal (centralQuantile u ^ 2) =
    ENNReal.ofReal (z ^ 2) + ENNReal.ofReal (tailSq z (centralQuantile u))
  rw [← ENNReal.ofReal_add (sq_nonneg z) (tailSq_nonneg _ _),
    show tailSq z (centralQuantile u) = centralQuantile u ^ 2 - z ^ 2 from
      max_eq_left (by linarith), add_sub_cancel]

end Width

section Class

variable {u₀ : ℝ} {ν : ProbabilityMeasure ℝ}

theorem lintegral_tailSq_map_fst {ρ : ProbabilityMeasure (ℝ × I)} (h : ρ ∈ completions) (z : ℝ) :
    ∫⁻ x, ENNReal.ofReal (tailSq z x) ∂((ρ.map Prod.fst : ProbabilityMeasure ℝ) : Measure ℝ) =
      ENNReal.ofReal (∫ p, tailSq z p.1 ∂(ρ : Measure (ℝ × I))) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_tailSq z (memLp_fst h))
    (ae_of_all _ fun p => tailSq_nonneg _ _)]
  exact lintegral_map (continuous_tailSq z).measurable.ennreal_ofReal measurable_fst

theorem lintegral_tailSq_normal (z : ℝ) :
    ∫⁻ x, ENNReal.ofReal (tailSq z x) ∂(gaussianReal 0 1) =
      ENNReal.ofReal (∫ x, tailSq z x ∂(gaussianReal 0 1)) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_tailSq z (memLp_id_gaussianReal 2))
    (ae_of_all _ fun _ => tailSq_nonneg _ _)).symm

 
theorem lintegral_sq_lawHalfWidth_le_normal (hν : ν ∈ completable) (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ u in Ioo u₀ 1, ENNReal.ofReal (lawHalfWidth (ν : Measure ℝ) u ^ 2) ≤
      ∫⁻ u in Ioo u₀ 1, ENNReal.ofReal (centralQuantile u ^ 2) := by
  refine (lintegral_sq_lawHalfWidth_le_tail _ hu₀).trans
    ((lintegral_tail_sq_le _ hu₀ (centralQuantile u₀)).trans ?_)
  rw [lintegral_sq_centralQuantile_tail hu₀]
  refine add_le_add le_rfl ?_
  obtain ⟨ρ, hρ, rfl⟩ := hν
  rw [lintegral_tailSq_map_fst hρ, lintegral_tailSq_normal]
  exact ENNReal.ofReal_le_ofReal (integral_tailSq_le hρ _)

 
theorem eq_stdNormal_of_lintegral_eq (hν : ν ∈ completable) (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1)
    (heq : ∫⁻ u in Ioo u₀ 1, ENNReal.ofReal (lawHalfWidth (ν : Measure ℝ) u ^ 2) =
      ∫⁻ u in Ioo u₀ 1, ENNReal.ofReal (centralQuantile u ^ 2)) : ν = stdNormal := by
  have h1 := (lintegral_sq_lawHalfWidth_le_tail (ν : Measure ℝ) hu₀).trans
    (lintegral_tail_sq_le _ hu₀ (centralQuantile u₀))
  rw [heq, lintegral_sq_centralQuantile_tail hu₀] at h1
  have h2 := (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 h1
  obtain ⟨ρ, hρ, rfl⟩ := hν
  rw [lintegral_tailSq_map_fst hρ, lintegral_tailSq_normal,
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun p => tailSq_nonneg _ _)] at h2
  exact map_fst_eq_stdNormal hρ
    (ae_eq_one_of_integral_eq hρ ((integral_tailSq_le hρ _).antisymm h2))

end Class

end CovarianceLoss.NormalCompletion

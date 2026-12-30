import CovarianceLoss.GaussianInterval.CallHeat
import CovarianceLoss.GaussianInterval.RandomLaw
import CovarianceLoss.GaussianInterval.LengthUniqueness










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

 
noncomputable def callMass (ν : Measure ℝ) (z : ℝ) : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (y - z) ∂ν

 
noncomputable def putMass (ν : Measure ℝ) (z : ℝ) : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (-y - z) ∂ν

theorem callMass_gaussianReal (z : ℝ) :
    callMass (gaussianReal 0 1) z = ENNReal.ofReal (callHeat 1 (-z)) :=
  lintegral_call_gaussianReal z

private theorem measurable_call (z : ℝ) : Measurable fun y : ℝ => ENNReal.ofReal (y - z) := by
  fun_prop

private theorem measurable_put (z : ℝ) : Measurable fun y : ℝ => ENNReal.ofReal (-y - z) := by
  fun_prop

 
theorem lintegral_endpoints (ν : Measure ℝ) [IsProbabilityMeasure ν] {F : ℝ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ u in Ioo (0 : ℝ) 1, (F (lawQuantile ν ((1 + u) / 2)) + F (lawQuantile ν ((1 - u) / 2))) =
      2 * ∫⁻ y, F y ∂ν := by
  rw [← lintegral_comp_lawQuantile ν hF]
  exact lintegral_pairing (F := fun p => F (lawQuantile ν p))
    (hF.comp (measurable_lawQuantile_right ν))

theorem centralQuantile_strictMonoOn : StrictMonoOn centralQuantile (Ioo 0 1) := by
  intro u hu v hv huv
  rw [← strictMono_stdCDF.lt_iff_lt]
  linarith [two_mul_stdCDF_centralQuantile hu, two_mul_stdCDF_centralQuantile hv]

variable {u₀ : ℝ}

 
theorem lintegral_centralQuantile_sub (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ u in Ioo u₀ 1, ENNReal.ofReal (centralQuantile u - centralQuantile u₀) =
      2 * callMass (gaussianReal 0 1) (centralQuantile u₀) := by
  have hz := centralQuantile_pos hu₀
  have h1 := lintegral_endpoints (gaussianReal 0 1) (measurable_call (centralQuantile u₀))
  rw [callMass, ← h1, lawQuantile_gaussianReal, ← Ioc_union_Ioo_eq_Ioo hu₀.1.le hu₀.2,
    lintegral_union measurableSet_Ioo (disjoint_left.2 fun u (h1 : u ∈ Ioc 0 u₀)
      (h2 : u ∈ Ioo u₀ 1) => absurd h1.2 (not_le.2 h2.1))]
  have hlow : ∀ u ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (normalQuantile ((1 - u) / 2) - centralQuantile u₀) = 0 := fun u hu => by
    have h2 : normalQuantile ((1 - u) / 2) = -centralQuantile u := by
      rw [centralQuantile, ← normalQuantile_one_sub (by linarith [hu.1]) (by linarith [hu.2])]
      congr 1
      ring
    rw [h2, ENNReal.ofReal_eq_zero]
    linarith [centralQuantile_pos hu]
  have h2 : ∫⁻ u in Ioc 0 u₀, (ENNReal.ofReal (normalQuantile ((1 + u) / 2) - centralQuantile u₀) +
      ENNReal.ofReal (normalQuantile ((1 - u) / 2) - centralQuantile u₀)) = 0 := by
    rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioc fun u hu => ?_, lintegral_zero]
    have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans_lt hu₀.2⟩
    rw [hlow u hu', add_zero, ENNReal.ofReal_eq_zero, sub_nonpos]
    exact centralQuantile_strictMonoOn.monotoneOn hu' hu₀ hu.2
  rw [h2, zero_add]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  rw [hlow u ⟨hu₀.1.trans hu.1, hu.2⟩, add_zero]
  rfl

theorem callMass_gaussianReal_ne_top (z : ℝ) : callMass (gaussianReal 0 1) z ≠ ∞ := by
  rw [callMass_gaussianReal]
  exact ENNReal.ofReal_ne_top

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]



theorem lintegral_lawHalfWidth_le (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1)
    (h1 : callMass ν (centralQuantile u₀) ≤ callMass (gaussianReal 0 1) (centralQuantile u₀))
    (h2 : putMass ν (centralQuantile u₀) ≤ callMass (gaussianReal 0 1) (centralQuantile u₀)) :
    ∫⁻ u in Ioo u₀ 1, ENNReal.ofReal (lawHalfWidth ν u) ≤
      ∫⁻ u in Ioo u₀ 1, ENNReal.ofReal (centralQuantile u) := by
  set z := centralQuantile u₀ with hz
  have hz0 : 0 < z := centralQuantile_pos hu₀
  set k := callMass (gaussianReal 0 1) z with hk
  have hup : Measurable fun u : ℝ => ENNReal.ofReal (lawQuantile ν ((1 + u) / 2) - z) :=
    (measurable_call z).comp ((measurable_lawQuantile_right ν).comp (by fun_prop))
  have hlo : Measurable fun u : ℝ => ENNReal.ofReal (-lawQuantile ν ((1 - u) / 2) - z) :=
    (measurable_put z).comp ((measurable_lawQuantile_right ν).comp (by fun_prop))
  have h3 : ∫⁻ u in Ioo u₀ 1, ENNReal.ofReal (lawQuantile ν ((1 + u) / 2) - z) ≤ 2 * k := by
    refine (lintegral_mono_set (Ioo_subset_Ioo_left hu₀.1.le)).trans (le_trans ?_
      ((lintegral_endpoints ν (measurable_call z)).le.trans (mul_le_mul_right h1 2)))
    exact lintegral_mono fun u => le_self_add
  have h4 : ∫⁻ u in Ioo u₀ 1, ENNReal.ofReal (-lawQuantile ν ((1 - u) / 2) - z) ≤ 2 * k := by
    refine (lintegral_mono_set (Ioo_subset_Ioo_left hu₀.1.le)).trans (le_trans ?_
      ((lintegral_endpoints ν (measurable_put z)).le.trans (mul_le_mul_right h2 2)))
    exact lintegral_mono fun u => le_add_self
  have h5 : 2 * ∫⁻ u in Ioo u₀ 1, ENNReal.ofReal (lawHalfWidth ν u) ≤
      ∫⁻ u in Ioo u₀ 1, (2 * ENNReal.ofReal z +
        (ENNReal.ofReal (lawQuantile ν ((1 + u) / 2) - z) +
          ENNReal.ofReal (-lawQuantile ν ((1 - u) / 2) - z))) := by
    rw [← lintegral_const_mul _ (measurable_lawHalfWidth_right ν).ennreal_ofReal]
    refine lintegral_mono fun u => ?_
    have h6 : ENNReal.ofReal (2 * lawHalfWidth ν u) ≤ ENNReal.ofReal (2 * z +
        (max (lawQuantile ν ((1 + u) / 2) - z) 0 + max (-lawQuantile ν ((1 - u) / 2) - z) 0)) := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [lawHalfWidth]
      linarith [le_max_left (lawQuantile ν ((1 + u) / 2) - z) 0,
        le_max_left (-lawQuantile ν ((1 - u) / 2) - z) 0]
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _), ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_ofNat] at h6
    simpa only [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le] using h6
  have h6 : 2 * ∫⁻ u in Ioo u₀ 1, ENNReal.ofReal (centralQuantile u) =
      2 * ENNReal.ofReal z * volume (Ioo u₀ 1) + (2 * k + 2 * k) := by
    have h7 : ∫⁻ u in Ioo u₀ 1, ENNReal.ofReal (centralQuantile u) =
        ∫⁻ u in Ioo u₀ 1, (ENNReal.ofReal z + ENNReal.ofReal (centralQuantile u - z)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      have h8 : z ≤ centralQuantile u :=
        centralQuantile_strictMonoOn.monotoneOn hu₀ ⟨hu₀.1.trans hu.1, hu.2⟩ hu.1.le
      change ENNReal.ofReal (centralQuantile u) =
        ENNReal.ofReal z + ENNReal.ofReal (centralQuantile u - z)
      rw [← ENNReal.ofReal_add hz0.le (sub_nonneg.2 h8), add_sub_cancel]
    rw [h7, lintegral_add_left measurable_const, lintegral_centralQuantile_sub hu₀,
      lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    ring
  rw [lintegral_add_left measurable_const, lintegral_add_left hup, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, univ_inter] at h5
  have h7 := h5.trans ((add_le_add le_rfl (add_le_add h3 h4)).trans h6.ge)
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h7

 
theorem eq_zero_and_callMass_eq (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1)
    (h1 : callMass ν (centralQuantile u₀) ≤ callMass (gaussianReal 0 1) (centralQuantile u₀))
    (h2 : putMass ν (centralQuantile u₀) ≤ callMass (gaussianReal 0 1) (centralQuantile u₀)) {t : ℝ}
    (h : ∀ᵐ u ∂(volume.restrict (Ioo u₀ 1)),
      lawMidpoint ν u = t ∧ lawHalfWidth ν u = centralQuantile u) :
    t = 0 ∧ callMass ν (centralQuantile u₀) = callMass (gaussianReal 0 1) (centralQuantile u₀) := by
  set z := centralQuantile u₀ with hz
  set k := callMass (gaussianReal 0 1) z with hk
  have hk0 : 2 * k ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top (callMass_gaussianReal_ne_top z)
  have hvol : volume (Ioo u₀ 1) ≠ 0 := by
    rw [Real.volume_Ioo, Ne, ENNReal.ofReal_eq_zero, not_le]
    linarith [hu₀.2]
  have hz1 : ∀ u ∈ Ioo u₀ 1, z ≤ centralQuantile u := fun u hu =>
    centralQuantile_strictMonoOn.monotoneOn hu₀ ⟨hu₀.1.trans hu.1, hu.2⟩ hu.1.le
  have hup : ∫⁻ u in Ioo u₀ 1, ENNReal.ofReal (t + centralQuantile u - z) ≤ 2 * callMass ν z := by
    refine le_trans ?_ (lintegral_endpoints ν (measurable_call z)).le
    refine le_trans ?_ (lintegral_mono_set (Ioo_subset_Ioo_left hu₀.1.le))
    refine lintegral_mono_ae ?_
    filter_upwards [h] with u hu
    rw [← lawMidpoint_add_lawHalfWidth ν u, hu.1, hu.2]
    exact le_self_add
  have hlo : ∫⁻ u in Ioo u₀ 1, ENNReal.ofReal (-t + centralQuantile u - z) ≤ 2 * putMass ν z := by
    refine le_trans ?_ (lintegral_endpoints ν (measurable_put z)).le
    refine le_trans ?_ (lintegral_mono_set (Ioo_subset_Ioo_left hu₀.1.le))
    refine lintegral_mono_ae ?_
    filter_upwards [h] with u hu
    rw [← lawMidpoint_sub_lawHalfWidth ν u, hu.1, hu.2]
    refine le_trans (le_of_eq ?_) le_add_self
    congr 1
    ring
  have hpos : ∀ a : ℝ, ∫⁻ u in Ioo u₀ 1, ENNReal.ofReal (a + centralQuantile u - z) ≤ 2 * k →
      a ≤ 0 := fun a ha => by
    by_contra hcon
    have ha0 : 0 < a := not_le.1 hcon
    have h3 : ∫⁻ u in Ioo u₀ 1, ENNReal.ofReal (a + centralQuantile u - z) =
        ENNReal.ofReal a * volume (Ioo u₀ 1) + 2 * k := by
      rw [← lintegral_centralQuantile_sub hu₀, ← univ_inter (Ioo u₀ 1),
        ← Measure.restrict_apply MeasurableSet.univ, ← lintegral_const, univ_inter,
        ← lintegral_add_left measurable_const]
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      change ENNReal.ofReal (a + centralQuantile u - z) =
        ENNReal.ofReal a + ENNReal.ofReal (centralQuantile u - z)
      rw [← ENNReal.ofReal_add ha0.le (sub_nonneg.2 (hz1 u hu))]
      congr 1
      ring
    rw [h3] at ha
    have h4 : ENNReal.ofReal a * volume (Ioo u₀ 1) ≤ 0 :=
      ENNReal.le_of_add_le_add_right hk0 (by rwa [zero_add])
    have h5 := nonpos_iff_eq_zero.1 h4
    rcases mul_eq_zero.1 h5 with h6 | h6
    · exact absurd (ENNReal.ofReal_eq_zero.1 h6) (not_le.2 ha0)
    · exact hvol h6
  have ht1 := hpos t (hup.trans (mul_le_mul_right h1 2))
  have ht2 := hpos (-t) (hlo.trans (mul_le_mul_right h2 2))
  have ht : t = 0 := le_antisymm ht1 (by linarith)
  refine ⟨ht, le_antisymm h1 ?_⟩
  rw [ht] at hup
  simp only [zero_add] at hup
  rw [lintegral_centralQuantile_sub hu₀] at hup
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 hup

end CovarianceLoss.GaussianInterval

import CovarianceLoss.GaussianInterval.CallWidth
import CovarianceLoss.GaussianInterval.SubsequentialLimit











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

section Ball

variable {K : ℝ≥0}

 
theorem continuous_integral_ball {g : ℝ → ℝ} (hg : Continuous g) {c : ℝ}
    (hc : ∀ y, |g y| ≤ |y| + c) :
    Continuous fun ν : fourthMomentBall K =>
      ∫ y, g y ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ) := by
  have hpt : ∀ y : ℝ, g y ^ 4 ≤ 8 * (y ^ 4 + c ^ 4) := fun y => by
    have h1 : g y ^ 4 ≤ (|y| + c) ^ 4 := by
      rw [← Even.pow_abs (by decide : Even 4) (g y)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hc y) 4
    have h2 : (|y| + c) ^ 4 ≤ 8 * (|y| ^ 4 + c ^ 4) := by
      nlinarith [sq_nonneg (|y| - c), sq_nonneg (|y| ^ 2 - c ^ 2), sq_nonneg (|y| + c),
        mul_nonneg (sq_nonneg (|y| - c)) (sq_nonneg (|y| + c)), sq_nonneg (|y| ^ 2 + c ^ 2),
        mul_nonneg (sq_nonneg (|y| - c)) (sq_nonneg |y|), mul_nonneg (sq_nonneg (|y| - c))
          (sq_nonneg c)]
    rw [Even.pow_abs (by decide : Even 4) y] at h2
    exact h1.trans h2
  have hmem : ∀ ν : fourthMomentBall K, (ν : ProbabilityMeasure ℝ).map g ∈
      fourthMomentBall (8 * (K + (c ^ 4).toNNReal)) := fun ν => by
    change ∫⁻ y, ENNReal.ofReal (y ^ 4) ∂(((ν : ProbabilityMeasure ℝ) : Measure ℝ).map g) ≤ _
    rw [lintegral_map (by fun_prop) hg.measurable]
    calc ∫⁻ y, ENNReal.ofReal (g y ^ 4) ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ)
        ≤ ∫⁻ y, 8 * (ENNReal.ofReal (y ^ 4) + ENNReal.ofReal (c ^ 4))
            ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ) := by
          refine lintegral_mono fun y => ?_
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (hpt y)
      _ ≤ 8 * (K + ENNReal.ofReal (c ^ 4)) := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop),
            lintegral_const, measure_univ, mul_one]
          exact mul_le_mul_right (add_le_add ν.2 le_rfl) _
      _ = _ := by
          push_cast
          rfl
  have hmap : Continuous fun ν : fourthMomentBall K =>
      (⟨(ν : ProbabilityMeasure ℝ).map g, hmem ν⟩ :
        fourthMomentBall (8 * (K + (c ^ 4).toNNReal))) :=
    ((ProbabilityMeasure.continuous_map hg).comp continuous_subtypeVal).subtype_mk _
  refine (continuous_mean_ball.comp hmap).congr fun ν => ?_
  change ∫ y, y ∂(((ν : ProbabilityMeasure ℝ) : Measure ℝ).map g) = _
  rw [integral_map hg.aemeasurable (by fun_prop)]

theorem callMass_eq_integral (ν : fourthMomentBall K) (z : ℝ) :
    callMass ((ν : ProbabilityMeasure ℝ) : Measure ℝ) z =
      ENNReal.ofReal (∫ y, max (y - z) 0 ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ)) := by
  have hi : Integrable (fun y : ℝ => max (y - z) 0) ((ν : ProbabilityMeasure ℝ) : Measure ℝ) :=
    ((integrable_id_of_mem_ball ν).sub (integrable_const z)).pos_part
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => le_max_right _ _), callMass]
  exact lintegral_congr fun y => by
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]

theorem putMass_eq_integral (ν : fourthMomentBall K) (z : ℝ) :
    putMass ((ν : ProbabilityMeasure ℝ) : Measure ℝ) z =
      ENNReal.ofReal (∫ y, max (-y - z) 0 ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ)) := by
  have hi : Integrable (fun y : ℝ => max (-y - z) 0) ((ν : ProbabilityMeasure ℝ) : Measure ℝ) :=
    ((integrable_id_of_mem_ball ν).neg.sub (integrable_const z)).pos_part
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => le_max_right _ _), putMass]
  exact lintegral_congr fun y => by
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]

private theorem abs_max_le (a z : ℝ) : |max (a - z) 0| ≤ |a| + |z| := by
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans (abs_sub a z)) (by positivity)

theorem continuous_callMass (z : ℝ) : Continuous fun ν : fourthMomentBall K =>
    callMass ((ν : ProbabilityMeasure ℝ) : Measure ℝ) z := by
  simp_rw [callMass_eq_integral]
  exact ENNReal.continuous_ofReal.comp
    (continuous_integral_ball (by fun_prop) (c := |z|) fun y => abs_max_le y z)

theorem continuous_putMass (z : ℝ) : Continuous fun ν : fourthMomentBall K =>
    putMass ((ν : ProbabilityMeasure ℝ) : Measure ℝ) z := by
  simp_rw [putMass_eq_integral]
  refine ENNReal.continuous_ofReal.comp
    (continuous_integral_ball (by fun_prop) (c := |z|) fun y => ?_)
  simpa only [abs_neg] using abs_max_le (-y) z

end Ball

section RandomLaw

variable {Ω : Type*} [MeasurableSpace Ω] {R₀ : Measure Ω} [IsProbabilityMeasure R₀] {T Y : Ω → ℝ}
  {μ : Ω → ProbabilityMeasure ℝ}




theorem random_law_of_high_levels {u₀ : ℝ} (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1) (hT : Measurable T)
    (hY : Measurable Y) (hμ : Measurable μ) (hlaw : R₀.map T = gaussianReal 0 1)
    (hcov : ∀ h, ∀ᵐ u ∂(volume.restrict (Ioo u₀ 1)), ENNReal.ofReal u ≤ shiftLaw R₀ T h
      {ω | |Y ω + lawMidpoint (μ ω : Measure ℝ) u - h| ≤ lawHalfWidth (μ ω : Measure ℝ) u})
    (hcall : ∀ᵐ ω ∂R₀, callMass (μ ω : Measure ℝ) (centralQuantile u₀) ≤
      callMass (gaussianReal 0 1) (centralQuantile u₀))
    (hput : ∀ᵐ ω ∂R₀, putMass (μ ω : Measure ℝ) (centralQuantile u₀) ≤
      callMass (gaussianReal 0 1) (centralQuantile u₀)) :
    ∀ᵐ ω ∂R₀, Y ω = T ω ∧ callMass (μ ω : Measure ℝ) (centralQuantile u₀) =
      callMass (gaussianReal 0 1) (centralQuantile u₀) := by
  have hpair : Measurable fun x : Ω × ℝ => (μ x.1, x.2) :=
    (hμ.comp measurable_fst).prodMk measurable_snd
  have hmid : Measurable fun x : Ω × ℝ => lawMidpoint (μ x.1 : Measure ℝ) x.2 :=
    Measurable.comp (g := fun x : ProbabilityMeasure ℝ × ℝ => lawMidpoint (x.1 : Measure ℝ) x.2)
      (f := fun x : Ω × ℝ => (μ x.1, x.2)) measurable_lawMidpoint hpair
  have hwid : Measurable fun x : Ω × ℝ => lawHalfWidth (μ x.1 : Measure ℝ) x.2 :=
    Measurable.comp (g := fun x : ProbabilityMeasure ℝ × ℝ => lawHalfWidth (x.1 : Measure ℝ) x.2)
      (f := fun x : Ω × ℝ => (μ x.1, x.2)) measurable_lawHalfWidth hpair
  have habs : ∀ ω, ∀ u ∈ Ioo u₀ 1, |lawHalfWidth (μ ω : Measure ℝ) u| =
      lawHalfWidth (μ ω : Measure ℝ) u := fun ω u hu =>
    abs_of_nonneg (lawHalfWidth_nonneg _ ⟨hu₀.1.trans hu.1, hu.2⟩)
  have hmain := interval_uniqueness_of_high_levels (R₀ := R₀) (T := T)
    (C := fun ω u => Y ω + lawMidpoint (μ ω : Measure ℝ) u)
    (r := fun ω u => |lawHalfWidth (μ ω : Measure ℝ) u|) hT hlaw
    ((hY.comp measurable_fst).add hmid) (continuous_abs.measurable.comp hwid)
    (fun _ _ => abs_nonneg _) hu₀.1.le hu₀.2
    (fun h => by
      filter_upwards [hcov h] with u hu
      refine hu.trans (measure_mono fun ω hω => ?_)
      have hω' : |Y ω + lawMidpoint (μ ω : Measure ℝ) u - h| ≤
        lawHalfWidth (μ ω : Measure ℝ) u := hω
      exact hω'.trans (le_abs_self _))
    (by
      filter_upwards [hcall, hput] with ω h1 h2
      have h3 : ∫⁻ u in Ioo u₀ 1, ENNReal.ofReal |lawHalfWidth (μ ω : Measure ℝ) u| =
          ∫⁻ u in Ioo u₀ 1, ENNReal.ofReal (lawHalfWidth (μ ω : Measure ℝ) u) :=
        setLIntegral_congr_fun measurableSet_Ioo fun u hu => by simp only [habs ω u hu]
      rw [h3]
      exact lintegral_lawHalfWidth_le hu₀ h1 h2)
  filter_upwards [hmain, hcall, hput] with ω h1 h2 h3
  have h4 := eq_zero_and_callMass_eq hu₀ h2 h3 (t := T ω - Y ω) (by
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with u hu1 hu2
    rw [habs ω u hu2] at hu1
    exact ⟨by linarith [hu1.1], hu1.2⟩)
  exact ⟨by linarith [h4.1], h4.2⟩

end RandomLaw

section Limit

variable {K : ℝ≥0} {𝒳 : ℕ → Type*} [∀ k, MeasurableSpace (𝒳 k)] {P : ∀ k, Measure (𝒳 k)}
  [∀ k, IsProbabilityMeasure (P k)] {T Y : ∀ k, 𝒳 k → ℝ} {μ : ∀ k, 𝒳 k → fourthMomentBall K}
  {L : ℝ → ∀ k, 𝒳 k → ℝ} {ρ : ProbabilityMeasure (ℝ × ℝ × fourthMomentBall K)}



theorem ae_le_of_tendsto_measure (hT : ∀ k, Measurable (T k)) (hY : ∀ k, Measurable (Y k))
    (hμ : ∀ k, Measurable (μ k))
    (hlim : Tendsto (fun k => ((P k).map fun x => (T k x, Y k x, μ k x)).toProbabilityMeasure)
      atTop (𝓝 ρ)) {F : fourthMomentBall K → ℝ≥0∞} (hF : Continuous F) {c : ℝ≥0∞}
    (h : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun k => P k {x | c + ε ≤ F (μ k x)}) atTop (𝓝 0)) :
    ∀ᵐ z ∂(ρ : Measure (ℝ × ℝ × fourthMomentBall K)), F z.2.2 ≤ c := by
  have hX : ∀ k, Measurable fun x => (T k x, Y k x, μ k x) := fun k =>
    (hT k).prodMk ((hY k).prodMk (hμ k))
  have hcont : Continuous fun z : ℝ × ℝ × fourthMomentBall K => F z.2.2 :=
    hF.comp (continuous_snd.comp continuous_snd)
  have hnull : ∀ n : ℕ, (ρ : Measure (ℝ × ℝ × fourthMomentBall K))
      {z | c + ((n : ℝ≥0∞) + 1)⁻¹ < F z.2.2} = 0 := fun n => by
    have hε : (0 : ℝ≥0∞) < ((n : ℝ≥0∞) + 1)⁻¹ :=
      ENNReal.inv_pos.2 (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
    have hopen : IsOpen {z : ℝ × ℝ × fourthMomentBall K | c + ((n : ℝ≥0∞) + 1)⁻¹ < F z.2.2} :=
      isOpen_lt continuous_const hcont
    have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hopen
    refine le_antisymm (h1.trans ?_) zero_le
    rw [← (h _ hε).liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
    rw [Measure.coe_toProbabilityMeasure, Measure.map_apply (hX k) hopen.measurableSet]
    refine measure_mono fun x hx => ?_
    have hx' : c + ((n : ℝ≥0∞) + 1)⁻¹ < F (μ k x) := hx
    exact hx'.le
  filter_upwards [ae_all_iff.2 fun n => measure_eq_zero_iff_ae_notMem.1 (hnull n)] with z hz
  by_contra hcon
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (tsub_pos_of_lt (not_le.1 hcon)).ne'
  refine hz n ?_
  have h1 : ((n : ℝ≥0∞) + 1)⁻¹ < F z.2.2 - c := (ENNReal.inv_le_inv.2 le_self_add).trans_lt hn
  rw [add_comm]
  exact lt_tsub_iff_right.1 h1



theorem shift_coverage_at (hT : ∀ k, Measurable (T k)) (hY : ∀ k, Measurable (Y k))
    (hμ : ∀ k, Measurable (μ k)) (hL : ∀ h k, Measurable (L h k))
    (hlim : Tendsto (fun k => ((P k).map fun x => (T k x, Y k x, μ k x)).toProbabilityMeasure)
      atTop (𝓝 ρ))
    (hTlaw : (ρ : Measure (ℝ × ℝ × fourthMomentBall K)).map Prod.fst = gaussianReal 0 1)
    (hmass : ∀ h, ∀ᶠ k in atTop, ∫⁻ x, ENNReal.ofReal (L h k x) ∂(P k) ≤ 1)
    (hLAN : ∀ h ε : ℝ, 0 < ε →
      Tendsto (fun k => P k {x | L h k x + ε ≤ Real.exp (h * T k x - h ^ 2 / 2)}) atTop (𝓝 0))
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hcont : ∀ᵐ z ∂(ρ : Measure (ℝ × ℝ × fourthMomentBall K)),
      ContinuousAt (lawQuantile ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ)) ((1 + u) / 2) ∧
        ContinuousAt (lawQuantile ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ)) ((1 - u) / 2))
    (h : ℝ) (hcov : ENNReal.ofReal u ≤
      liminf (fun k => ∫⁻ x in {x | |Y k x + lawMidpoint ((μ k x : ProbabilityMeasure ℝ) :
        Measure ℝ) u - h| ≤ lawHalfWidth ((μ k x : ProbabilityMeasure ℝ) : Measure ℝ) u},
        ENNReal.ofReal (L h k x) ∂(P k)) atTop) :
    ENNReal.ofReal u ≤
      shiftLaw (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) Prod.fst h (coverEvent K h u) := by
  have hX : ∀ k, Measurable fun x => (T k x, Y k x, μ k x) := fun k =>
    (hT k).prodMk ((hY k).prodMk (hμ k))
  have hw : Continuous fun z : ℝ × ℝ × fourthMomentBall K =>
      Real.exp (h * z.1 - h ^ 2 / 2) := by fun_prop
  have hw1 : ∫⁻ z, ENNReal.ofReal (Real.exp (h * z.1 - h ^ 2 / 2))
      ∂(ρ : Measure (ℝ × ℝ × fourthMomentBall K)) = 1 := by
    have hp := isProbabilityMeasure_shiftLaw measurable_fst hTlaw h
    have := hp.measure_univ
    rwa [shiftLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  have hup := limsup_lintegral_tilt_le (F := closure (coverEvent K h u)) hX hlim hw
    (fun z => (Real.exp_pos _).le) hw1 (hL h) (hmass h) (hLAN h) isClosed_closure
  have hclos : closure (coverEvent K h u) =ᵐ[(ρ : Measure (ℝ × ℝ × fourthMomentBall K))]
      coverEvent K h u := by
    filter_upwards [hcont] with z hz
    exact ⟨fun hc => mem_coverEvent_of_mem_closure hu hc hz.1 hz.2, fun hc => subset_closure hc⟩
  have hac : shiftLaw (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) Prod.fst h ≪
      (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) := withDensity_absolutelyContinuous _ _
  calc ENNReal.ofReal u
      ≤ liminf (fun k => ∫⁻ x in {x | |Y k x + lawMidpoint ((μ k x : ProbabilityMeasure ℝ) :
          Measure ℝ) u - h| ≤ lawHalfWidth ((μ k x : ProbabilityMeasure ℝ) : Measure ℝ) u},
          ENNReal.ofReal (L h k x) ∂(P k)) atTop := hcov
    _ ≤ limsup (fun k => ∫⁻ x in {x | |Y k x + lawMidpoint ((μ k x : ProbabilityMeasure ℝ) :
          Measure ℝ) u - h| ≤ lawHalfWidth ((μ k x : ProbabilityMeasure ℝ) : Measure ℝ) u},
          ENNReal.ofReal (L h k x) ∂(P k)) atTop := liminf_le_limsup
    _ ≤ limsup (fun k => ∫⁻ x in (fun x => (T k x, Y k x, μ k x)) ⁻¹'
          closure (coverEvent K h u), ENNReal.ofReal (L h k x) ∂(P k)) atTop := by
        refine limsup_le_limsup (Eventually.of_forall fun k => ?_)
        exact lintegral_mono_set fun x hx => subset_closure (s := coverEvent K h u) hx
    _ ≤ ∫⁻ z in closure (coverEvent K h u), ENNReal.ofReal (Real.exp (h * z.1 - h ^ 2 / 2))
          ∂(ρ : Measure (ℝ × ℝ × fourthMomentBall K)) := hup
    _ = shiftLaw (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) Prod.fst h
          (closure (coverEvent K h u)) := by
        rw [shiftLaw, withDensity_apply _ isClosed_closure.measurableSet]
    _ = shiftLaw (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) Prod.fst h (coverEvent K h u) :=
        measure_congr (hac.ae_le hclos)



theorem high_level_limit {u₀ : ℝ} (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1) (hT : ∀ k, Measurable (T k))
    (hY : ∀ k, Measurable (Y k)) (hμ : ∀ k, Measurable (μ k)) (hL : ∀ h k, Measurable (L h k))
    (hlim : Tendsto (fun k => ((P k).map fun x => (T k x, Y k x, μ k x)).toProbabilityMeasure)
      atTop (𝓝 ρ))
    (hCLT : Tendsto (fun k => ((P k).map (T k)).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 1).toProbabilityMeasure))
    (hmass : ∀ h, ∀ᶠ k in atTop, ∫⁻ x, ENNReal.ofReal (L h k x) ∂(P k) ≤ 1)
    (hLAN : ∀ h ε : ℝ, 0 < ε →
      Tendsto (fun k => P k {x | L h k x + ε ≤ Real.exp (h * T k x - h ^ 2 / 2)}) atTop (𝓝 0))
    (hcov : ∀ h, ∀ u ∈ Ioo u₀ 1, ENNReal.ofReal u ≤
      liminf (fun k => ∫⁻ x in {x | |Y k x + lawMidpoint ((μ k x : ProbabilityMeasure ℝ) :
        Measure ℝ) u - h| ≤ lawHalfWidth ((μ k x : ProbabilityMeasure ℝ) : Measure ℝ) u},
        ENNReal.ofReal (L h k x) ∂(P k)) atTop)
    (hcall : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun k => P k {x |
      callMass (gaussianReal 0 1) (centralQuantile u₀) + ε ≤
        callMass ((μ k x : ProbabilityMeasure ℝ) : Measure ℝ) (centralQuantile u₀)}) atTop (𝓝 0))
    (hput : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun k => P k {x |
      callMass (gaussianReal 0 1) (centralQuantile u₀) + ε ≤
        putMass ((μ k x : ProbabilityMeasure ℝ) : Measure ℝ) (centralQuantile u₀)}) atTop (𝓝 0)) :
    ∀ᵐ z ∂(ρ : Measure (ℝ × ℝ × fourthMomentBall K)), z.2.1 = z.1 ∧
      callMass ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ) (centralQuantile u₀) =
        callMass (gaussianReal 0 1) (centralQuantile u₀) := by
  have hTlaw := map_fst_limit hT hY hμ hlim hCLT
  have hμlim : Measurable fun z : ℝ × ℝ × fourthMomentBall K =>
      (z.2.2 : ProbabilityMeasure ℝ) :=
    measurable_subtypeVal.comp (measurable_snd.comp measurable_snd)
  refine random_law_of_high_levels hu₀ measurable_fst (measurable_fst.comp measurable_snd) hμlim
    hTlaw (fun h => ?_)
    (ae_le_of_tendsto_measure hT hY hμ hlim (continuous_callMass (centralQuantile u₀)) hcall)
    (ae_le_of_tendsto_measure hT hY hμ hlim (continuous_putMass (centralQuantile u₀)) hput)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hu₀.1.le)
    (ae_ae_continuousAt_lawQuantile (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) hμlim),
    ae_restrict_mem measurableSet_Ioo] with u hu1 hu2
  exact shift_coverage_at hT hY hμ hL hlim hTlaw hmass hLAN ⟨hu₀.1.trans hu2.1, hu2.2⟩ hu1 h
    (hcov h u hu2)

 
theorem isTightMeasureSet_of_high_level_cover {u₀ : ℝ} (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1)
    (hY : ∀ n, Measurable (Y n)) (hcov : ∀ u ∈ Ioo u₀ 1, ENNReal.ofReal u ≤
      liminf (fun n => P n {x | |Y n x + lawMidpoint ((μ n x : ProbabilityMeasure ℝ) :
        Measure ℝ) u - 0| ≤ lawHalfWidth ((μ n x : ProbabilityMeasure ℝ) : Measure ℝ) u}) atTop) :
    IsTightMeasureSet (range fun n => (P n).map (Y n)) := by
  refine isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt
    (ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_)
  obtain ⟨δ, hδ0, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 - u₀ ∧ ENNReal.ofReal δ ≤ ε := by
    have h0 : 0 < (1 - u₀) / 2 := by linarith [hu₀.2]
    rcases eq_or_ne ε ∞ with rfl | hne
    · exact ⟨(1 - u₀) / 2, h0, by linarith, le_top⟩
    · have h1 : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hne
      refine ⟨min ((1 - u₀) / 2) ε.toReal, lt_min h0 h1,
        (min_le_left _ _).trans_lt (by linarith), ?_⟩
      exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (ENNReal.ofReal_toReal hne).le
  have hδ2 : δ < 1 := by linarith [hu₀.1]
  have hC0 : (0 : ℝ) < 1 + K := by positivity
  set M : ℝ := √(2 * (1 + K) / δ) with hM
  have hM0 : 0 < M := Real.sqrt_pos.mpr (by positivity)
  have hCM : (1 + K : ℝ) / M ^ 2 = δ / 2 := by
    rw [hM, Real.sq_sqrt (by positivity)]
    field_simp
  filter_upwards [eventually_ge_atTop M] with r hr
  have hsm : ∀ n x, ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂((μ n x : ProbabilityMeasure ℝ) : Measure ℝ) ≤
      ENNReal.ofReal (1 + K) := fun n x => by
    refine (lintegral_sq_le_of_mem_ball (μ n x)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add zero_le_one K.coe_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]
  have hle : ∀ n, (P n).map (Y n) {y | r < ‖y‖} ≤
      1 - P n {x | |Y n x + lawMidpoint ((μ n x : ProbabilityMeasure ℝ) :
        Measure ℝ) (1 - δ) - 0| ≤
          lawHalfWidth ((μ n x : ProbabilityMeasure ℝ) : Measure ℝ) (1 - δ)} := fun n => by
    have hm : MeasurableSet {y : ℝ | r < ‖y‖} := measurableSet_lt measurable_const measurable_norm
    rw [Measure.map_apply (hY n) hm]
    refine ENNReal.le_sub_of_add_le_left (measure_ne_top _ _) ?_
    rw [← measure_union (disjoint_left.2 fun x hx hx' => ?_) (hY n hm)]
    · exact prob_le_one
    · have hx1 : r < |Y n x| := hx'
      have hq1 := abs_lawQuantile_le (p := (1 + (1 - δ)) / 2) hC0.le (hsm n x) hM0
        ⟨by linarith, by linarith⟩ (by rw [hCM]; linarith) (by rw [hCM]; linarith)
      have hq2 := abs_lawQuantile_le (p := (1 - (1 - δ)) / 2) hC0.le (hsm n x) hM0
        ⟨by linarith, by linarith⟩ (by rw [hCM]; linarith) (by rw [hCM]; linarith)
      linarith [abs_le_of_cover_zero hq1 hq2 hx]
  calc limsup (fun n => (P n).map (Y n) {y | r < ‖y‖}) atTop
      ≤ limsup (fun n => 1 - P n {x | |Y n x + lawMidpoint ((μ n x : ProbabilityMeasure ℝ) :
        Measure ℝ) (1 - δ) - 0| ≤
          lawHalfWidth ((μ n x : ProbabilityMeasure ℝ) : Measure ℝ) (1 - δ)}) atTop :=
        limsup_le_limsup (Eventually.of_forall hle)
    _ = 1 - liminf (fun n => P n {x | |Y n x + lawMidpoint ((μ n x : ProbabilityMeasure ℝ) :
        Measure ℝ) (1 - δ) - 0| ≤
          lawHalfWidth ((μ n x : ProbabilityMeasure ℝ) : Measure ℝ) (1 - δ)}) atTop :=
        ENNReal.limsup_const_sub _ _ ENNReal.one_ne_top
    _ ≤ 1 - ENNReal.ofReal (1 - δ) :=
        tsub_le_tsub_left (hcov _ ⟨by linarith, by linarith⟩) 1
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
        congr 1
        ring
    _ ≤ ε := hδε



theorem tendsto_measure_of_high_levels {u₀ : ℝ} (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1)
    (hT : ∀ k, Measurable (T k)) (hY : ∀ k, Measurable (Y k)) (hμ : ∀ k, Measurable (μ k))
    (hL : ∀ h k, Measurable (L h k)) (hL0 : ∀ k x, L 0 k x = 1)
    (hCLT : Tendsto (fun k => ((P k).map (T k)).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 1).toProbabilityMeasure))
    (hmass : ∀ h, ∀ᶠ k in atTop, ∫⁻ x, ENNReal.ofReal (L h k x) ∂(P k) ≤ 1)
    (hLAN : ∀ h ε : ℝ, 0 < ε →
      Tendsto (fun k => P k {x | L h k x + ε ≤ Real.exp (h * T k x - h ^ 2 / 2)}) atTop (𝓝 0))
    (hcov : ∀ h, ∀ u ∈ Ioo u₀ 1, ENNReal.ofReal u ≤
      liminf (fun k => ∫⁻ x in {x | |Y k x + lawMidpoint ((μ k x : ProbabilityMeasure ℝ) :
        Measure ℝ) u - h| ≤ lawHalfWidth ((μ k x : ProbabilityMeasure ℝ) : Measure ℝ) u},
        ENNReal.ofReal (L h k x) ∂(P k)) atTop)
    (hcall : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun k => P k {x |
      callMass (gaussianReal 0 1) (centralQuantile u₀) + ε ≤
        callMass ((μ k x : ProbabilityMeasure ℝ) : Measure ℝ) (centralQuantile u₀)}) atTop (𝓝 0))
    (hput : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun k => P k {x |
      callMass (gaussianReal 0 1) (centralQuantile u₀) + ε ≤
        putMass ((μ k x : ProbabilityMeasure ℝ) : Measure ℝ) (centralQuantile u₀)}) atTop (𝓝 0))
    {F : Set (ℝ × ℝ × fourthMomentBall K)} (hF : IsClosed F)
    (hFn : ∀ z ∈ F, ¬(z.2.1 = z.1 ∧
      callMass ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ) (centralQuantile u₀) =
        callMass (gaussianReal 0 1) (centralQuantile u₀))) :
    Tendsto (fun k => P k {x | (T k x, Y k x, μ k x) ∈ F}) atTop (𝓝 0) := by
  have hX : ∀ k, Measurable fun x => (T k x, Y k x, μ k x) := fun k =>
    (hT k).prodMk ((hY k).prodMk (hμ k))
  have hYt : IsTightMeasureSet (range fun k => (P k).map (Y k)) := by
    refine isTightMeasureSet_of_high_level_cover (μ := μ) hu₀ hY fun u hu => ?_
    have h := hcov 0 u hu
    simpa only [hL0, ENNReal.ofReal_one, setLIntegral_one] using h
  have hTt : IsTightMeasureSet (range fun k => (P k).map (T k)) := by
    have hc2 : IsCompact (closure (range fun k => ((P k).map (T k)).toProbabilityMeasure)) :=
      hCLT.isCompact_insert_range.closure_of_subset (subset_insert _ _)
    refine (isTightMeasureSet_of_isCompact_closure hc2).subset ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨((P k).map (T k)).toProbabilityMeasure, ⟨k, rfl⟩, rfl⟩
  have htight : IsTightMeasureSet
      {((m : ProbabilityMeasure (ℝ × ℝ × fourthMomentBall K)) :
        Measure (ℝ × ℝ × fourthMomentBall K)) |
        m ∈ range fun k => ((P k).map fun x => (T k x, Y k x, μ k x)).toProbabilityMeasure} := by
    refine IsTightMeasureSet.prodMk ?_ (IsTightMeasureSet.prodMk ?_ ?_)
    · refine hTt.subset ?_
      rintro _ ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, rfl⟩
      exact ⟨k, (Measure.map_map measurable_fst (hX k)).symm⟩
    · refine hYt.subset ?_
      rintro _ ⟨_, ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      refine ⟨k, ?_⟩
      simp only [Measure.coe_toProbabilityMeasure, Measure.snd, Measure.fst]
      rw [Measure.map_map measurable_snd (hX k), Measure.map_map measurable_fst
        (measurable_snd.comp (hX k))]
      rfl
    · exact IsTightMeasureSet.of_compactSpace
  have hcomp := isCompact_closure_of_isTightMeasureSet htight
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ρ, -, φ, hφ, hρ⟩ := hcomp.tendsto_subseq
    (x := fun k => ((P (ns k)).map fun x => (T (ns k) x, Y (ns k) x, μ (ns k) x)
      ).toProbabilityMeasure) fun k => subset_closure ⟨ns k, rfl⟩
  have hsub : Tendsto (fun k => ns (φ k)) atTop atTop := hns.comp hφ.tendsto_atTop
  refine ⟨φ, ?_⟩
  have hid := high_level_limit (P := fun k => P (ns (φ k))) (T := fun k => T (ns (φ k)))
    (Y := fun k => Y (ns (φ k))) (μ := fun k => μ (ns (φ k))) (L := fun h k => L h (ns (φ k))) hu₀
    (fun k => hT _) (fun k => hY _) (fun k => hμ _) (fun h k => hL h _) hρ (hCLT.comp hsub)
    (fun h => hsub.eventually (hmass h)) (fun h ε hε => (hLAN h ε hε).comp hsub)
    (fun h u hu => (hcov h u hu).trans (hsub.liminf_le_liminf_comp))
    (fun ε hε => (hcall ε hε).comp hsub) (fun ε hε => (hput ε hε).comp hsub)
  have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hρ hF
  have hzero : (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) F = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hid] with z hz hz'
    exact hFn z hz' hz
  rw [hzero] at hlimsup
  refine tendsto_of_le_liminf_of_limsup_le zero_le (le_trans (le_of_eq ?_) hlimsup)
  refine congrArg (fun f : ℕ → ℝ≥0∞ => limsup f atTop) (funext fun k => ?_)
  exact (Measure.map_apply (hX _) hF.measurableSet).symm

end Limit

end CovarianceLoss.GaussianInterval

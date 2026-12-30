import CovarianceLoss.Dirichlet.GammaTwoCell

namespace CovarianceLoss.Dirichlet

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

noncomputable def gammaMeasure0 (a r : ℝ) : Measure ℝ :=
  if a = 0 then Measure.dirac 0 else gammaMeasure a r

noncomputable def betaMeasure0 (a b : ℝ) : Measure ℝ :=
  if a = 0 then Measure.dirac 0 else if b = 0 then Measure.dirac 1 else betaMeasure a b

noncomputable def gammaIndependentMeasure0 (a b : ℝ) : Measure GammaPlane :=
  Measure.pi ![gammaMeasure0 a 1, gammaMeasure0 b 1]

noncomputable def gammaBetaIndependentMeasure0 (a b : ℝ) : Measure GammaPlane :=
  Measure.pi ![gammaMeasure0 (a + b) 1, betaMeasure0 a b]

lemma measurable_gamma_left (c : ℝ) : Measurable (fun y : ℝ => (![c, y] : GammaPlane)) := by
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact measurable_const
  · exact measurable_id

lemma measurable_gamma_right (c : ℝ) : Measurable (fun x : ℝ => (![x, c] : GammaPlane)) := by
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact measurable_id
  · exact measurable_const

lemma pi_dirac_left (c : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Measure.pi ![Measure.dirac c, ν] = ν.map (fun y => (![c, y] : GammaPlane)) := by
  let e := MeasurableEquiv.finTwoArrow (α := ℝ)
  apply MeasurableEquiv.map_measurableEquiv_injective e
  have hlaw : Measure.map e (Measure.pi ![Measure.dirac c, ν]) = (Measure.dirac c).prod ν :=
    (measurePreserving_finTwoArrow_vec (Measure.dirac c) ν).map_eq
  rw [hlaw, Measure.map_map e.measurable (measurable_gamma_left c)]
  exact Measure.dirac_prod c

lemma pi_dirac_right (c : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Measure.pi ![ν, Measure.dirac c] = ν.map (fun x => (![x, c] : GammaPlane)) := by
  let e := MeasurableEquiv.finTwoArrow (α := ℝ)
  apply MeasurableEquiv.map_measurableEquiv_injective e
  have hlaw : Measure.map e (Measure.pi ![ν, Measure.dirac c]) = ν.prod (Measure.dirac c) :=
    (measurePreserving_finTwoArrow_vec ν (Measure.dirac c)).map_eq
  rw [hlaw, Measure.map_map e.measurable (measurable_gamma_right c)]
  exact Measure.prod_dirac c

lemma map_gammaSumRatio_zero_left (b : ℝ) (hb : 0 < b) :
    (gammaIndependentMeasure0 0 b).map gammaSumRatio = gammaBetaIndependentMeasure0 0 b := by
  let _ := isProbabilityMeasure_gammaMeasure hb zero_lt_one
  have hs : gammaIndependentMeasure0 0 b = Measure.pi ![Measure.dirac 0, gammaMeasure b 1] := by
    simp [gammaIndependentMeasure0, gammaMeasure0, hb.ne']
  have ht : gammaBetaIndependentMeasure0 0 b = Measure.pi ![gammaMeasure b 1, Measure.dirac 0] := by
    simp [gammaBetaIndependentMeasure0, gammaMeasure0, betaMeasure0, hb.ne']
  rw [hs, pi_dirac_left, ht, pi_dirac_right,
    Measure.map_map measurable_gammaSumRatio (measurable_gamma_left 0)]
  apply Measure.map_congr
  filter_upwards with y
  funext i
  fin_cases i <;> simp [gammaSumRatio]

lemma map_gammaSumRatio_zero_right (a : ℝ) (ha : 0 < a) :
    (gammaIndependentMeasure0 a 0).map gammaSumRatio = gammaBetaIndependentMeasure0 a 0 := by
  let _ := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  have hs : gammaIndependentMeasure0 a 0 = Measure.pi ![gammaMeasure a 1, Measure.dirac 0] := by
    simp [gammaIndependentMeasure0, gammaMeasure0, ha.ne']
  have ht : gammaBetaIndependentMeasure0 a 0 = Measure.pi ![gammaMeasure a 1, Measure.dirac 1] := by
    simp [gammaBetaIndependentMeasure0, gammaMeasure0, betaMeasure0, ha.ne']
  rw [hs, pi_dirac_right, ht, pi_dirac_right,
    Measure.map_map measurable_gammaSumRatio (measurable_gamma_right 0)]
  apply Measure.map_congr
  have hpos : ∀ᵐ x ∂gammaMeasure a 1, 0 < x :=
    (measure_eq_zero_iff_ae_notMem.mp (gammaMeasure_Iic_eq_zero' ha zero_lt_one)).mono
      fun x hx => not_le.mp hx
  filter_upwards [hpos] with x hx
  funext i
  fin_cases i <;> simp [gammaSumRatio, hx.ne']

lemma map_gammaSumRatio0 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    (gammaIndependentMeasure0 a b).map gammaSumRatio = gammaBetaIndependentMeasure0 a b := by
  rcases ha.eq_or_lt with ha0 | ha
  · have ha0' : a = 0 := ha0.symm
    subst a
    have hbpos : 0 < b := by linarith
    exact map_gammaSumRatio_zero_left b hbpos
  · rcases hb.eq_or_lt with hb0 | hb
    · have hb0' : b = 0 := hb0.symm
      subst b
      exact map_gammaSumRatio_zero_right a ha
    · simp [gammaIndependentMeasure0, gammaBetaIndependentMeasure0, gammaMeasure0, betaMeasure0,
        ha.ne', hb.ne', (add_pos ha hb).ne']
      exact map_gammaSumRatio a b ha hb

end CovarianceLoss.Dirichlet

import CovarianceLoss.GaussianInterval.DirichletMoments










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set
open CovarianceLoss.Dirichlet
open scoped ENNReal

 
theorem measurePreserving_prod_rearrange {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (μ : Measure A) (ν : Measure B) (ρ : Measure C)
    (τ : Measure D) [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite τ] :
    MeasurePreserving (fun p : (A × B) × C × D => ((p.1.1, p.2.1), p.1.2, p.2.2))
      ((μ.prod ν).prod (ρ.prod τ)) ((μ.prod ρ).prod (ν.prod τ)) := by
  have h1 := (measurePreserving_prodAssoc ρ ν τ).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id τ)).comp
      (measurePreserving_prodAssoc ν ρ τ).symm)
  exact (measurePreserving_prodAssoc μ ρ (ν.prod τ)).symm.comp
    (((MeasurePreserving.id μ).prod h1).comp (measurePreserving_prodAssoc μ ν (ρ.prod τ)))

 
theorem map_add_gammaMeasure0 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((gammaMeasure0 a 1).prod (gammaMeasure0 b 1)).map (fun p => p.1 + p.2) =
      gammaMeasure0 (a + b) 1 := by
  have := isProbabilityMeasure_gammaMeasure0 ha one_pos
  have := isProbabilityMeasure_gammaMeasure0 hb one_pos
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by linarith, by linarith⟩
    have h0 : gammaMeasure0 0 1 = Measure.dirac 0 := by rw [gammaMeasure0, ite_eq_left rfl]
    have h1 : Measurable fun p : ℝ × ℝ => p.1 + p.2 := by fun_prop
    rw [add_zero, h0, Measure.dirac_prod_dirac, Measure.map_dirac' h1, add_zero]
  · have := isProbabilityMeasure_betaMeasure0 ha hb h
    have h1 := congrArg (Measure.map Prod.fst) (map_gammaPairSumRatio0 ha hb h)
    rw [Measure.map_map measurable_fst measurable_gammaPairSumRatio, Measure.map_fst_prod,
      measure_univ, one_smul] at h1
    exact h1

variable {J : Type*} [Fintype J] {α β : J → ℝ}

 
theorem map_add_gammaVectorMeasure (hα : ∀ j, 0 ≤ α j) (hβ : ∀ j, 0 ≤ β j) :
    ((gammaVectorMeasure α).prod (gammaVectorMeasure β)).map (fun p => p.1 + p.2) =
      gammaVectorMeasure (α + β) := by
  have (j : J) := isProbabilityMeasure_gammaMeasure0 (hα j) one_pos
  have (j : J) := isProbabilityMeasure_gammaMeasure0 (hβ j) one_pos
  have h1 := measurePreserving_arrowProdEquivProdArrow ℝ ℝ J (fun j => gammaMeasure0 (α j) 1)
    fun j => gammaMeasure0 (β j) 1
  have h2 : (fun p : (J → ℝ) × (J → ℝ) => p.1 + p.2) ∘
      MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ J = fun x j => (x j).1 + (x j).2 := rfl
  have h3 (j : J) : AEMeasurable (fun p : ℝ × ℝ => p.1 + p.2)
      ((gammaMeasure0 (α j) 1).prod (gammaMeasure0 (β j) 1)) := by fun_prop
  rw [gammaVectorMeasure, gammaVectorMeasure, ← h1.map_eq,
    Measure.map_map (by fun_prop) h1.measurable, h2, Measure.pi_map_pi h3, gammaVectorMeasure]
  exact congrArg Measure.pi (funext fun j => map_add_gammaMeasure0 (hα j) (hβ j))

 
theorem gammaNormalized_add {x y : J → ℝ} (hx : 0 < gammaTotal x) (hy : 0 < gammaTotal y) :
    gammaNormalized (x + y) =
      (gammaTotal x / (gammaTotal x + gammaTotal y)) • gammaNormalized x +
        (1 - gammaTotal x / (gammaTotal x + gammaTotal y)) • gammaNormalized y := by
  have h1 : gammaTotal (x + y) = gammaTotal x + gammaTotal y := Finset.sum_add_distrib
  have h2 : gammaTotal x + gammaTotal y ≠ 0 := (add_pos hx hy).ne'
  funext j
  simp only [gammaNormalized, h1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring



theorem gammaNormalizedLaw_add (hα : ∀ j, 0 ≤ α j) (hβ : ∀ j, 0 ≤ β j) (hs : 0 < ∑ j, α j)
    (hr : 0 < ∑ j, β j) :
    ((betaMeasure (∑ j, α j) (∑ j, β j)).prod
      ((gammaNormalizedLaw α).prod (gammaNormalizedLaw β))).map
        (fun p => p.1 • p.2.1 + (1 - p.1) • p.2.2) = gammaNormalizedLaw (α + β) := by
  set s := ∑ j, α j with hsdef
  set r := ∑ j, β j with hrdef
  have := isProbabilityMeasure_gammaVectorMeasure hα
  have := isProbabilityMeasure_gammaVectorMeasure hβ
  have := isProbabilityMeasure_gammaNormalizedLaw hα
  have := isProbabilityMeasure_gammaNormalizedLaw hβ
  have := isProbabilityMeasure_gammaMeasure0 hs.le one_pos
  have := isProbabilityMeasure_gammaMeasure0 hr.le one_pos
  have := isProbabilityMeasure_gammaMeasure0 (add_pos hs hr).le one_pos
  have := isProbabilityMeasureBeta hs hr
  set G : ℝ × (J → ℝ) × (J → ℝ) → J → ℝ := fun p => p.1 • p.2.1 + (1 - p.1) • p.2.2 with hG
  have hGm : Measurable G := by fun_prop
  set F : (ℝ × (J → ℝ)) × ℝ × (J → ℝ) → J → ℝ :=
    fun p => G (p.1.1 / (p.1.1 + p.2.1), p.1.2, p.2.2) with hF
  have hFm : Measurable F := by fun_prop
  have h1 : gammaNormalizedLaw (α + β) =
      ((gammaVectorMeasure α).prod (gammaVectorMeasure β)).map
        (F ∘ Prod.map gammaJoint gammaJoint) := by
    rw [gammaNormalizedLaw, ← map_add_gammaVectorMeasure hα hβ,
      Measure.map_map measurable_gammaNormalized (by fun_prop)]
    refine Measure.map_congr ?_
    have h2 : ∀ᵐ p ∂((gammaVectorMeasure α).prod (gammaVectorMeasure β)), 0 < gammaTotal p.1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_gammaTotal_pos hα hs)
    have h3 : ∀ᵐ p ∂((gammaVectorMeasure α).prod (gammaVectorMeasure β)), 0 < gammaTotal p.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_gammaTotal_pos hβ hr)
    filter_upwards [h2, h3] with p hx hy
    exact gammaNormalized_add hx hy
  have h4 : ((gammaVectorMeasure α).prod (gammaVectorMeasure β)).map
      (Prod.map gammaJoint gammaJoint) =
        ((gammaMeasure0 s 1).prod (gammaNormalizedLaw α)).prod
          ((gammaMeasure0 r 1).prod (gammaNormalizedLaw β)) := by
    have h5 := Measure.map_prod_map (gammaVectorMeasure α) (gammaVectorMeasure β)
      measurable_gammaJoint measurable_gammaJoint
    rw [gammaAggregation hα, gammaAggregation hβ] at h5
    exact h5.symm
  have h6 := measurePreserving_prod_rearrange (gammaMeasure0 s 1) (gammaNormalizedLaw α)
    (gammaMeasure0 r 1) (gammaNormalizedLaw β)
  have h7 : F = (fun p : (ℝ × ℝ) × (J → ℝ) × (J → ℝ) => G ((gammaPairSumRatio p.1).2, p.2)) ∘
      fun p : (ℝ × (J → ℝ)) × ℝ × (J → ℝ) => ((p.1.1, p.2.1), p.1.2, p.2.2) := rfl
  have h8 : Measurable fun p : (ℝ × ℝ) × (J → ℝ) × (J → ℝ) => G ((gammaPairSumRatio p.1).2, p.2) :=
    hGm.comp ((measurable_gammaPairSumRatio.snd.comp measurable_fst).prodMk measurable_snd)
  have h9 : ((gammaMeasure0 s 1).prod (gammaMeasure0 r 1)).map (fun p => (gammaPairSumRatio p).2) =
      betaMeasure s r := by
    have h10 := congrArg (Measure.map Prod.snd) (map_gammaPairSumRatio0 hs.le hr.le (add_pos hs hr))
    have h11 : betaMeasure0 s r = betaMeasure s r := by
      rw [betaMeasure0, ite_eq_right hs.ne', ite_eq_right hr.ne']
    rw [h11, Measure.map_map measurable_snd measurable_gammaPairSumRatio, Measure.map_snd_prod,
      measure_univ, one_smul] at h10
    exact h10
  have h12 := Measure.map_prod_map ((gammaMeasure0 s 1).prod (gammaMeasure0 r 1))
    ((gammaNormalizedLaw α).prod (gammaNormalizedLaw β)) measurable_gammaPairSumRatio.snd
    measurable_id
  rw [Measure.map_id, h9] at h12
  rw [h1, ← Measure.map_map hFm (measurable_gammaJoint.prodMap measurable_gammaJoint), h4, h7,
    ← Measure.map_map h8 h6.measurable, h6.map_eq, h12,
    Measure.map_map hGm (measurable_gammaPairSumRatio.snd.prodMap measurable_id)]
  rfl

end CovarianceLoss.GaussianInterval

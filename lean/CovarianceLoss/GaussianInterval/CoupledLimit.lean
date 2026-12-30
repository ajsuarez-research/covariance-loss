import CovarianceLoss.GaussianInterval.SkorokhodWeak










namespace CovarianceLoss.GaussianInterval

open MeasureTheory Set Filter unitInterval

open scoped ENNReal NNReal Topology

section Coupling

variable {E : Type*} [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]



theorem abs_integral_sub_le_of_coupling {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {P : Measure Ω'} {π : Measure (Ω × Ω')} [IsProbabilityMeasure π]
    (h1 : MeasurePreserving Prod.fst π μ) (h2 : MeasurePreserving Prod.snd π P) {M : Ω → E}
    {Z : Ω' → E} (hM : AEMeasurable M μ) (hZ : AEMeasurable Z P) {F : E → ℝ} {L : ℝ≥0}
    (hL : LipschitzWith L F) {C : ℝ} (hC : ∀ x y, dist (F x) (F y) ≤ C) {ε η : ℝ} (hε : 0 ≤ ε)
    (hη : 0 ≤ η)
    (h : π {z | ENNReal.ofReal ε < edist (M z.1) (Z z.2)} ≤ ENNReal.ofReal η) :
    |∫ ω, F (M ω) ∂μ - ∫ ω, F (Z ω) ∂P| ≤ L * ε + C * η := by
  set S := {z : Ω × Ω' | ENNReal.ofReal ε < edist (M z.1) (Z z.2)} with hS
  set A := toMeasurable π S with hA
  have hAm : MeasurableSet A := measurableSet_toMeasurable _ _
  have hAη : π.real A ≤ η := by
    rw [measureReal_def, hA, measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hη h
  obtain ⟨z₀⟩ : Nonempty (Ω × Ω') := π.nonempty_of_neZero
  have hC0 : 0 ≤ C := dist_nonneg.trans (hC (M z₀.1) (M z₀.1))
  have hFb (x : E) : ‖F x‖ ≤ ‖F (M z₀.1)‖ + C := by
    have h3 := hC x (M z₀.1)
    rw [dist_eq_norm] at h3
    linarith [norm_le_norm_add_norm_sub' (F x) (F (M z₀.1))]
  have hM1 : AEMeasurable (fun z : Ω × Ω' => M z.1) π :=
    hM.comp_quasiMeasurePreserving h1.quasiMeasurePreserving
  have hZ1 : AEMeasurable (fun z : Ω × Ω' => Z z.2) π :=
    hZ.comp_quasiMeasurePreserving h2.quasiMeasurePreserving
  have hi {G : Ω × Ω' → E} (hG : AEMeasurable G π) : Integrable (fun z => F (G z)) π :=
    Integrable.of_bound (hL.continuous.measurable.comp_aemeasurable hG).aestronglyMeasurable _
      (ae_of_all _ fun z => hFb _)
  have hpt (z : Ω × Ω') : |F (M z.1) - F (Z z.2)| ≤ L * ε + A.indicator (fun _ => C) z := by
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz]
      have h3 : 0 ≤ L * ε := by positivity
      have h4 := hC (M z.1) (Z z.2)
      rw [Real.dist_eq] at h4
      linarith
    · rw [indicator_of_notMem hz, add_zero]
      have h3 : z ∉ S := fun h4 => hz (subset_toMeasurable _ _ h4)
      have h4 : edist (M z.1) (Z z.2) ≤ ENNReal.ofReal ε := not_lt.1 h3
      have h5 := (hL (M z.1) (Z z.2)).trans (mul_le_mul_right h4 (L : ℝ≥0∞))
      rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul L.coe_nonneg] at h5
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h5
  have e1 : ∫ ω, F (M ω) ∂μ = ∫ z, F (M z.1) ∂π := by
    rw [← h1.map_eq, integral_map h1.measurable.aemeasurable]
    rw [h1.map_eq]
    exact (hL.continuous.measurable.comp_aemeasurable hM).aestronglyMeasurable
  have e2 : ∫ ω, F (Z ω) ∂P = ∫ z, F (Z z.2) ∂π := by
    rw [← h2.map_eq, integral_map h2.measurable.aemeasurable]
    rw [h2.map_eq]
    exact (hL.continuous.measurable.comp_aemeasurable hZ).aestronglyMeasurable
  rw [e1, e2, ← integral_sub (hi hM1) (hi hZ1)]
  have hi2 : Integrable (fun z => L * ε + A.indicator (fun _ => C) z) π :=
    (integrable_const _).add ((integrable_const C).indicator hAm)
  calc |∫ z, (F (M z.1) - F (Z z.2)) ∂π|
      ≤ ∫ z, |F (M z.1) - F (Z z.2)| ∂π := abs_integral_le_integral_abs
    _ ≤ ∫ z, (L * ε + A.indicator (fun _ => C) z) ∂π :=
        integral_mono (((hi hM1).sub (hi hZ1)).abs) hi2 hpt
    _ = L * ε + C * π.real A := by
        rw [integral_add (integrable_const _) ((integrable_const C).indicator hAm), integral_const,
          probReal_univ, one_smul, integral_indicator hAm, setIntegral_const, smul_eq_mul,
          mul_comm C]
    _ ≤ L * ε + C * η := by gcongr

variable {Ω : ℕ → Type*} {m : ∀ j, MeasurableSpace (Ω j)} {μ : ∀ j, Measure (Ω j)}
  [∀ j, IsProbabilityMeasure (μ j)] {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'}
  [IsProbabilityMeasure P] {M : ∀ j, Ω j → E} {Z : Ω' → E}




theorem tendstoInDistribution_of_coupling (hM : ∀ j, AEMeasurable (M j) (μ j))
    (hZ : AEMeasurable Z P) {π : ∀ j, Measure (Ω j × Ω')}
    (h1 : ∀ j, MeasurePreserving Prod.fst (π j) (μ j))
    (h2 : ∀ j, MeasurePreserving Prod.snd (π j) P)
    (h : ∀ ε, 0 < ε → Tendsto
      (fun j => π j {z | ENNReal.ofReal ε < edist (M j z.1) (Z z.2)}) atTop (𝓝 0)) :
    TendstoInDistribution M atTop Z μ P := by
  refine ⟨hM, hZ, ?_⟩
  refine tendsto_iff_forall_lipschitz_integral_tendsto.2 fun F ⟨C, hC⟩ ⟨L, hL⟩ => ?_
  have hFm : Measurable F := hL.continuous.measurable
  have e1 (j : ℕ) : ∫ x, F x ∂((μ j).map (M j)) = ∫ ω, F (M j ω) ∂(μ j) :=
    integral_map (hM j) hFm.aestronglyMeasurable
  have e2 : ∫ x, F x ∂(P.map Z) = ∫ ω, F (Z ω) ∂P :=
    integral_map hZ hFm.aestronglyMeasurable
  have hC0 : 0 ≤ C := by
    obtain ⟨ω⟩ : Nonempty Ω' := P.nonempty_of_neZero
    exact dist_nonneg.trans (hC (Z ω) (Z ω))
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  have hε : 0 < δ / (4 * (L + 1)) := by positivity
  have hη : 0 < δ / (4 * (C + 1)) := by positivity
  have h6 : L * (δ / (4 * (L + 1))) ≤ δ / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [L.coe_nonneg]
  have h7 : C * (δ / (4 * (C + 1))) ≤ δ / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  filter_upwards [(h _ hε).eventually (eventually_le_nhds (ENNReal.ofReal_pos.2 hη))] with j hj
  have : IsProbabilityMeasure (π j) := (h1 j).hasLaw.isProbabilityMeasure
  have h8 := abs_integral_sub_le_of_coupling (h1 j) (h2 j) (hM j) hZ hL hC hε.le hη.le hj
  simp only [Measure.toProbabilityMeasure, ProbabilityMeasure.coe_mk] at *
  rw [e1, e2, Real.dist_eq]
  linarith

end Coupling

end CovarianceLoss.GaussianInterval

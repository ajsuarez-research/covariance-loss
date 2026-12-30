import CovarianceLoss.CellCoupling
import CovarianceLoss.DistributionLimit.UniformCoupling
import CovarianceLoss.UniformLoss.PathCoupling


















namespace CovarianceLoss.UniformPredictive

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.UniformLoss CovarianceLoss.GaussianInterval CovarianceLoss.DistributionLimit
open scoped ENNReal Topology unitInterval

section Modulus

variable {Ω U : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  [PseudoMetricSpace U] [CompactSpace U] {Y : U → Ω → ℝ}

 
theorem exists_modulus (hY : ∀ u, Measurable (Y u)) (hYc : ∀ ω, Continuous fun u => Y u ω) {δ : ℝ}
    (hδ : 0 < δ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ P {ω | ∃ u v, dist u v ≤ η ∧ δ < |Y u ω - Y v ω|} ≤ ε := by
  obtain ⟨s, hs, hsd⟩ := TopologicalSpace.exists_countable_dense U
  let B : ℕ → Set Ω := fun K => ⋃ u ∈ s, ⋃ v ∈ s, ⋃ (_ : dist u v < 2 / (K + 1)),
    {ω | δ < |Y u ω - Y v ω|}
  have hB (K : ℕ) : MeasurableSet (B K) :=
    .biUnion hs fun u _ => .biUnion hs fun v _ => .iUnion fun _ =>
      measurableSet_lt measurable_const (continuous_abs.measurable.comp ((hY u).sub (hY v)))
  have hpos (K : ℕ) : (0 : ℝ) < K + 1 := by positivity
  have hBa : Antitone B := by
    intro K L hKL ω hω
    simp only [B, Set.mem_iUnion] at hω ⊢
    obtain ⟨u, hu, v, hv, huv, h⟩ := hω
    refine ⟨u, hu, v, hv, huv.trans_le ?_, h⟩
    exact div_le_div_of_nonneg_left zero_le_two (hpos K) (by exact_mod_cast Nat.succ_le_succ hKL)
  have hBi : ⋂ K, B K = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
    obtain ⟨η, hη, h1⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous (hYc ω)) δ hδ
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / η)
    have h2 := Set.mem_iInter.1 hω K
    simp only [B, Set.mem_iUnion] at h2
    obtain ⟨u, -, v, -, huv, h⟩ := h2
    have h3 : 2 / ((K : ℝ) + 1) < η := by
      rw [div_lt_iff₀ (hpos K)]
      rw [div_lt_iff₀ hη] at hK
      nlinarith
    have h4 := h1 (huv.trans h3)
    rw [Real.dist_eq] at h4
    exact lt_asymm h h4
  have hBt := tendsto_measure_iInter_atTop (μ := P) (fun K => (hB K).nullMeasurableSet) hBa
    ⟨0, measure_ne_top P _⟩
  rw [hBi, measure_empty] at hBt
  obtain ⟨K, hK⟩ := (hBt.eventually_le_const hε).exists
  refine ⟨1 / (K + 1), by positivity, (measure_mono ?_).trans hK⟩
  rintro ω ⟨u, v, huv, h⟩
  have hU : IsOpen {p : U × U | dist p.1 p.2 < 2 / ((K : ℝ) + 1) ∧ δ < |Y p.1 ω - Y p.2 ω|} :=
    (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).inter
      (isOpen_lt continuous_const
        (((hYc ω).comp continuous_fst).sub ((hYc ω).comp continuous_snd)).abs)
  obtain ⟨p, ⟨hp1, hp2⟩, h1, h2⟩ := (hsd.prod hsd).exists_mem_open hU
    ⟨(u, v), huv.trans_lt (div_lt_div_of_pos_right one_lt_two (hpos K)), h⟩
  simp only [B, Set.mem_iUnion]
  exact ⟨p.1, hp1, p.2, hp2, h1, h2⟩

end Modulus

section Limit

variable {Ω T ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : I → Ω → ℝ} {A : ℕ → Type*} [∀ n, MeasurableSpace (A n)] [∀ n, StandardBorelSpace (A n)]
  [∀ n, Nonempty (A n)] {μ : ∀ n, Measure (A n)} [∀ n, IsProbabilityMeasure (μ n)]
  {X : ∀ n, T → A n → ℝ} {F : T → I} {r : ι → T}

 
theorem eventually_pathsWithin (hY : ∀ u, Measurable (Y u)) (hYc : ∀ ω, Continuous fun u => Y u ω)
    (hX : ∀ n t, Measurable (X n t))
    (hnet : ∀ η : ℝ, 0 < η → ∃ (k : ℕ) (τ : Fin k → ι), ∀ t, ∃ i, |(F t : ℝ) - F (r (τ i))| ≤ η)
    (hosc : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop,
      μ n {a | ∃ s t, |(F s : ℝ) - F t| ≤ η ∧ ε < |X n s a - X n t a|} ≤ ENNReal.ofReal ε)
    (hlim : ∀ (k : ℕ) (τ : Fin k → ι), Tendsto (fun n =>
      ((μ n).map fun a => WithLp.toLp 2 fun i => X n (r (τ i)) a).toProbabilityMeasure) atTop
        (𝓝 (P.map fun ω => WithLp.toLp 2 fun i => Y (F (r (τ i))) ω).toProbabilityMeasure))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, PathsWithin P (fun ω t => Y (F t) ω) (μ n) (fun a t => X n t a) ε := by
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨η₁, hη₁, h1⟩ := exists_modulus (P := P) hY hYc hε4 (ENNReal.ofReal_pos.2 hε4)
  obtain ⟨η₂, hη₂, h2⟩ := hosc (ε / 4) hε4
  obtain ⟨k, τ, hτ⟩ := hnet (min η₁ η₂) (lt_min hη₁ hη₂)
  let V : ∀ n, A n → EuclideanSpace ℝ (Fin k) := fun n a => WithLp.toLp 2 fun i => X n (r (τ i)) a
  let G : Ω → EuclideanSpace ℝ (Fin k) := fun ω => WithLp.toLp 2 fun i => Y (F (r (τ i))) ω
  have hV (n : ℕ) : Measurable (V n) :=
    (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i => hX n _)
  have hG : Measurable G := (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i => hY _)
  obtain ⟨γ, hγ, hγ1, hγ2, hγ3⟩ := HilbertCoupling.exists_concentrated_couplings (hlim k τ) hε4
  filter_upwards [h2, hγ3.eventually_le_const (ENNReal.ofReal_pos.2 hε4)] with n h3 h4
  have := hγ n
  let C : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) := {z | ε / 4 < dist z.1 z.2}
  have hC : MeasurableSet C :=
    measurableSet_lt measurable_const (measurable_fst.dist measurable_snd)
  have hγC : (γ n).map Prod.swap C ≤ ENNReal.ofReal (ε / 4) := by
    rw [Measure.map_apply measurable_swap hC]
    refine (measure_mono fun z hz => ?_).trans h4
    change ε / 4 < dist z.1 z.2
    rw [dist_comm]
    exact hz
  have : IsProbabilityMeasure ((γ n).map Prod.swap) := inferInstance
  obtain ⟨π, hπ, hπ1, hπ2, hπ3⟩ := exists_lifted_coupling P (μ n) hG (hV n) ((γ n).map Prod.swap)
    (Measure.fst_map_swap.trans (hγ2 n)) (Measure.snd_map_swap.trans (hγ1 n))
  refine ⟨π, hπ, hπ1, hπ2, ?_⟩
  let A₁ : Set Ω := {ω | ∃ u v, dist u v ≤ η₁ ∧ ε / 4 < |Y u ω - Y v ω|}
  let A₂ : Set (A n) := {a | ∃ s t, |(F s : ℝ) - F t| ≤ η₂ ∧ ε / 4 < |X n s a - X n t a|}
  let g : Ω × A n → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) := fun z => (G z.1, V n z.2)
  have hg : Measurable g := (hG.comp measurable_fst).prodMk ((hV n).comp measurable_snd)
  have hsub : {z : Ω × A n | ∃ t, ε < |X n t z.2 - Y (F t) z.1|} ⊆
      Prod.fst ⁻¹' A₁ ∪ Prod.snd ⁻¹' A₂ ∪ g ⁻¹' C := by
    rintro z ⟨t, ht⟩
    by_contra hz
    simp only [Set.mem_union, not_or] at hz
    obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
    obtain ⟨i, hi⟩ := hτ t
    have h5 : |Y (F t) z.1 - Y (F (r (τ i))) z.1| ≤ ε / 4 :=
      not_lt.1 fun h => hz1 ⟨F t, F (r (τ i)), hi.trans (min_le_left _ _), h⟩
    have h6 : |X n t z.2 - X n (r (τ i)) z.2| ≤ ε / 4 :=
      not_lt.1 fun h => hz2 ⟨t, r (τ i), hi.trans (min_le_right _ _), h⟩
    have h7 : |Y (F (r (τ i))) z.1 - X n (r (τ i)) z.2| ≤ ε / 4 := by
      have h8 : dist (G z.1) (V n z.2) ≤ ε / 4 := not_lt.1 hz3
      rw [dist_eq_norm] at h8
      exact (PiLp.norm_apply_le (G z.1 - V n z.2) i).trans h8
    rw [abs_le] at h5 h6 h7
    refine absurd ht (not_lt.2 (abs_le.2 ⟨?_, ?_⟩))
    · linarith [h5.1, h5.2, h6.1, h6.2, h7.1, h7.2]
    · linarith [h5.1, h5.2, h6.1, h6.2, h7.1, h7.2]
  calc π _ ≤ π (Prod.fst ⁻¹' A₁ ∪ Prod.snd ⁻¹' A₂ ∪ g ⁻¹' C) := measure_mono hsub
    _ ≤ π (Prod.fst ⁻¹' A₁) + π (Prod.snd ⁻¹' A₂) + π (g ⁻¹' C) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) := by
        refine add_le_add (add_le_add ((measure_preimage_fst_le hπ1 A₁).trans h1)
          ((measure_preimage_snd_le hπ2 A₂).trans h3)) ?_
        refine (Measure.le_map_apply hg.aemeasurable C).trans ?_
        rw [hπ3]
        exact hγC
    _ ≤ ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)

end Limit

end CovarianceLoss.UniformPredictive

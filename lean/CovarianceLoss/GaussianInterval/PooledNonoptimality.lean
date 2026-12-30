import CovarianceLoss.GaussianInterval.PooledMoments

























namespace CovarianceLoss.GaussianInterval.HarmonicRule

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.TransportRegion CovarianceLoss.PrintedSteps
open scoped ENNReal NNReal RealInnerProductSpace

universe u

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

section Arithmetic

variable {V V₀ B A S e t E₁ D δ g : ℝ}

theorem gain_arith (hB : 0 < B) (hV₀ : 0 < V₀) (hV : V₀ / 2 ≤ V) (hA : 0 ≤ A) (ht : 0 ≤ t)
    (htS : t ≤ S) (hS : S ≤ V₀ / (32 * B) * A) (hE : V + t ≤ 2 * B * E₁) (he : e ≤ A) :
    V + t + S - 1 / 2 * (E₁ * A) ≤ V - V₀ / (16 * B) * e := by
  have h1 : V₀ / (4 * B) ≤ E₁ := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h2 : V₀ / (4 * B) * A ≤ E₁ * A := mul_le_mul_of_nonneg_right h1 hA
  have h3 : V₀ / (16 * B) * e ≤ V₀ / (16 * B) * A :=
    mul_le_mul_of_nonneg_left he (by positivity)
  have h4 : V₀ / (4 * B) * A = 8 * (V₀ / (32 * B) * A) := by ring
  have h5 : V₀ / (16 * B) * A = 2 * (V₀ / (32 * B) * A) := by ring
  linarith

theorem stretch_arith_spread (hδ : 0 ≤ δ) (hV : V₀ / 2 ≤ V) (hD : V + t ≤ D)
    (hδD : δ * D ≤ V₀ / 4) (hS : t + 3 * V ≤ S) :
    (1 + δ) * V + δ * (1 + δ) * (V + t) - δ * S ≤ V - δ * (V₀ / 4) := by
  have h1 := mul_le_mul_of_nonneg_left hS hδ
  have h2 := mul_le_mul_of_nonneg_left hV hδ
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hδ) hδ
  have h4 := mul_le_mul_of_nonneg_left hδD hδ
  linarith

theorem stretch_arith_gain (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hV : 0 ≤ V) (ht : 0 ≤ t) (hS : 0 ≤ S)
    (hg : 0 ≤ g) (hD : V + t ≤ D) :
    (1 + δ) * (V - g) + δ * (1 + δ) * (V + t) - δ * S ≤ V - g + 3 * δ * D := by
  have h1 := mul_nonneg hδ hS
  have h2 := mul_nonneg hδ hg
  have h3 : δ * (1 + δ) * (V + t) ≤ δ * 2 * D :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hδ) hD (by positivity) (by positivity)
  have h4 : δ * V ≤ δ * D := mul_le_mul_of_nonneg_left (by linarith) hδ
  linarith

end Arithmetic

variable {E : Type u} [Fintype E] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (f : E → ℝ)

section Facts

variable (T : HarmonicRule E a) (ha : 0 < a) {n k : ℕ} (x : Fin n → E)

 
theorem displacement_facts {B : ℝ} (hB : ∀ y, ‖f y‖ ≤ B) (ha : 0 < a) {q : Measure E}
    [IsProbabilityMeasure q] (hT : T.opinion n x = q) :
    (∫ z, featureVariance (T.opinion (n + k) z) f ∂(historyLaw T n k x)) /
        (4 * (a + (n + k : ℕ) + 1)) ≤ featureVariance q f / (4 * (a + (n + k : ℕ) + 1)) ∧
      featureVariance q f / (4 * (a + (n + k : ℕ) + 1)) -
          B / 2 * ∫ z, ‖∫ y, f y ∂(T.opinion (n + k) z) - ∫ y, f y ∂q‖ ∂(historyLaw T n k x) ≤
        (∫ z, featureVariance (T.opinion (n + k) z) f ∂(historyLaw T n k x)) /
          (4 * (a + (n + k : ℕ) + 1)) ∧
      0 ≤ ∫ z, ‖∫ y, f y ∂(T.opinion (n + k) z) - ∫ y, f y ∂q‖ ^ 2 ∂(historyLaw T n k x) ∧
      ∫ z, ‖∫ y, f y ∂(T.opinion (n + k) z) - ∫ y, f y ∂q‖ ^ 2 ∂(historyLaw T n k x) ≤
        2 * B * ∫ z, ‖∫ y, f y ∂(T.opinion (n + k) z) - ∫ y, f y ∂q‖ ∂(historyLaw T n k x) ∧
      0 ≤ ∫ z, ‖∫ y, f y ∂(T.opinion (n + k) z) - ∫ y, f y ∂q‖ ∂(historyLaw T n k x) := by
  have h1 := T.pooledValue_eq f ha (n := n) (k := k) x
  rw [hT] at h1
  rw [h1]
  have hb' (p : Measure E) [IsProbabilityMeasure p] : ‖∫ y, f y ∂p‖ ≤ B := by
    simpa using norm_integral_le_of_norm_le_const (ae_of_all p hB)
  have h2 : ∫ z, ‖∫ y, f y ∂(T.opinion (n + k) z) - ∫ y, f y ∂q‖ ^ 2 ∂(historyLaw T n k x) ≤
      2 * B * ∫ z, ‖∫ y, f y ∂(T.opinion (n + k) z) - ∫ y, f y ∂q‖ ∂(historyLaw T n k x) := by
    rw [← integral_const_mul]
    refine integral_mono Integrable.of_finite Integrable.of_finite fun z => ?_
    simp only [sq]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    linarith [norm_sub_le (∫ y, f y ∂(T.opinion (n + k) z)) (∫ y, f y ∂q),
      hb' (T.opinion (n + k) z), hb' q]
  set t := ∫ z, ‖∫ y, f y ∂(T.opinion (n + k) z) - ∫ y, f y ∂q‖ ^ 2 ∂(historyLaw T n k x)
  set e := ∫ z, ‖∫ y, f y ∂(T.opinion (n + k) z) - ∫ y, f y ∂q‖ ∂(historyLaw T n k x)
  have ht : 0 ≤ t := integral_nonneg fun z => by positivity
  have h3 : t / (4 * (a + (n + k : ℕ) + 1)) ≤ t / 4 := by
    refine div_le_div_of_nonneg_left ht (by norm_num) ?_
    have : (0 : ℝ) ≤ a + (n + k : ℕ) := by positivity
    linarith
  refine ⟨sub_le_self _ (by positivity), ?_, ht, h2, integral_nonneg fun z => norm_nonneg _⟩
  linarith

end Facts

section Gain

 
theorem exists_transport_gain (ha : 0 < a) {n k : ℕ} (hN : 1 ≤ n + k) (x : Fin n → E)
    (q : Measure E) [IsProbabilityMeasure q] (hq : 0 < featureVariance q f) :
    ∃ c > 0, ∃ e₁ > 0, ∀ T : HarmonicRule E a, T.opinion n x = q →
      ∫ z, ‖∫ y, f y ∂(T.opinion (n + k) z) - ∫ y, f y ∂q‖ ∂(historyLaw T n k x) ≤ e₁ →
      ∫ v, (v - ∫ y, f y ∂q) ^ 2 ∂(terminalFeatureLaw f T n x : Measure ℝ) ≤
        ∫ z, ‖∫ y, f y ∂(T.opinion (n + k) z) - ∫ y, f y ∂q‖ ^ 2 ∂(historyLaw T n k x) +
          3 * ((∫ z, featureVariance (T.opinion (n + k) z) f ∂(historyLaw T n k x)) /
            (4 * (a + (n + k : ℕ) + 1))) →
      quadraticTransportSq (pooledMidpointLaw T ha f n k x : Measure ℝ)
          (terminalFeatureLaw f T n x : Measure ℝ) ≤
        ENNReal.ofReal ((∫ z, featureVariance (T.opinion (n + k) z) f ∂(historyLaw T n k x)) /
            (4 * (a + (n + k : ℕ) + 1)) -
          c * ∫ z, ‖∫ y, f y ∂(T.opinion (n + k) z) - ∫ y, f y ∂q‖ ∂(historyLaw T n k x)) := by
  obtain ⟨B₀, hB₀⟩ := exists_norm_le_of_fintype f
  obtain ⟨B, hB1, hB⟩ : ∃ B, 1 ≤ B ∧ ∀ y, ‖f y‖ ≤ B :=
    ⟨max B₀ 1, le_max_right _ _, fun y => (hB₀ y).trans (le_max_left _ _)⟩
  have hBpos : 0 < B := by linarith
  have hf : StronglyMeasurable f := .of_discrete
  set m := ∫ y, f y ∂q with hm
  set V₀ := featureVariance q f / (4 * (a + (n + k : ℕ) + 1)) with hV₀
  have hV₀pos : 0 < V₀ := by positivity
  obtain ⟨δ, hδ, hU⟩ := exists_second_moment_le ha f x q
    (by positivity : 0 < V₀ / (32 * B))
  obtain ⟨cC, hcC, hC⟩ := exists_small_terminal_move f ha hN x q hq hδ
  have hc : 0 < V₀ / (16 * B) := by positivity
  refine ⟨V₀ / (16 * B), hc, min (cC / (2 * B)) (min (V₀ / B) (cC / (B / 2 + V₀ / (16 * B)))),
    by positivity, fun T hT he hS => ?_⟩
  obtain ⟨hV1, hV2, ht0, ht1, he0⟩ := T.displacement_facts f (k := k) x hB ha hT
  have hA1 := T.pow_displacement_le f ha (k := k) x m 1
  have hA2 := T.pow_displacement_le f ha (k := k) x m 2
  simp only [pow_one] at hA1
  have hlaw {g : ℝ → ℝ} (hg : Measurable g) : ∫ v, g v ∂(terminalFeatureLaw f T n x : Measure ℝ) =
      ∫ y, g (T.terminalFeature f n x y) ∂(continuation (T.future n) x) :=
    integral_map (T.stronglyMeasurable_terminalFeature hf n x).measurable.aemeasurable
      hg.aestronglyMeasurable
  have hS' : ∫ v, (v - m) ^ 2 ∂(terminalFeatureLaw f T n x : Measure ℝ) =
      ∫ y, ‖T.terminalFeature f n x y - m‖ ^ 2 ∂(continuation (T.future n) x) := by
    rw [hlaw (by fun_prop)]
    simp only [Real.norm_eq_abs, sq_abs]
  have hA' : ∫ v, |v - m| ∂(terminalFeatureLaw f T n x : Measure ℝ) =
      ∫ y, ‖T.terminalFeature f n x y - m‖ ∂(continuation (T.future n) x) :=
    hlaw (g := fun v => |v - m|) (by fun_prop)
  have hM := T.memLp_pooledMidpointLaw f ha (n := n) (k := k) x
  have hMb := ae_norm_le_pooledMidpointLaw f ha T hB n k x
  have hMm := T.integral_id_pooledMidpointLaw f ha (n := n) (k := k) x
  have hMv := T.integral_sq_pooledMidpointLaw f ha (n := n) (k := k) x m
  have hL : MemLp id 2 (terminalFeatureLaw f T n x : Measure ℝ) :=
    MemLp.of_bound measurable_id.aestronglyMeasurable B
      (ae_norm_le_terminalFeatureLaw f ha T hB n x)
  have hLm : ∫ v, v ∂(terminalFeatureLaw f T n x : Measure ℝ) = m := by
    rw [hlaw measurable_id', TraceClass.integral_terminalFeature T ha n x hf MemLp.of_discrete, hT]
  rw [hT] at hMm
  rw [hS'] at hS
  set V := (∫ z, featureVariance (T.opinion (n + k) z) f ∂(historyLaw T n k x)) /
    (4 * (a + (n + k : ℕ) + 1))
  set t := ∫ z, ‖∫ y, f y ∂(T.opinion (n + k) z) - m‖ ^ 2 ∂(historyLaw T n k x)
  set e := ∫ z, ‖∫ y, f y ∂(T.opinion (n + k) z) - m‖ ∂(historyLaw T n k x)
  set A := ∫ y, ‖T.terminalFeature f n x y - m‖ ∂(continuation (T.future n) x)
  set S := ∫ y, ‖T.terminalFeature f n x y - m‖ ^ 2 ∂(continuation (T.future n) x)
  have he1 : e * (2 * B) ≤ cC := (le_div_iff₀ (by positivity)).1 (he.trans (min_le_left _ _))
  have he2 : e * B ≤ V₀ := (le_div_iff₀ hBpos).1
    (he.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have he3 : e * (B / 2 + V₀ / (16 * B)) ≤ cC := (le_div_iff₀ (by positivity)).1
    (he.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have he4 : e ≤ cC := by nlinarith
  by_cases hA : A ≤ δ
  · refine (quadraticTransportSq_le_of_common_mean _ _ hM hL hMm hLm).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [hMv, hS', hA']
    refine gain_arith hBpos hV₀pos (by linarith) (integral_nonneg fun y => norm_nonneg _) ht0 hA2
      (hU T hT hA) ?_ hA1
    rw [← hMv, ← integral_const_mul]
    have h1 : Integrable (fun u => u - m) (pooledMidpointLaw T ha f n k x : Measure ℝ) :=
      (hM.sub (memLp_const m)).integrable one_le_two
    refine integral_mono_ae (hM.sub (memLp_const m)).integrable_sq (h1.abs.const_mul _) ?_
    filter_upwards [hMb] with u hu
    have h2 : ‖m‖ ≤ B := by simpa using norm_integral_le_of_norm_le_const (ae_of_all q hB)
    have h3 : |u - m| ≤ 2 * B := by
      have := norm_sub_le u m
      rw [Real.norm_eq_abs] at this
      linarith
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
  · by_contra hlt
    refine hA (hC T hT he4 (by linarith) (le_trans (ENNReal.ofReal_le_ofReal ?_)
      (not_le.1 hlt).le))
    linarith

end Gain

section Stretch



theorem exists_uniform_stretch (ha : 0 < a) {n k : ℕ} (hN : 1 ≤ n + k) (x : Fin n → E)
    (q : Measure E) [IsProbabilityMeasure q] (hq : 0 < featureVariance q f) :
    ∃ c > 0, ∃ κ > 0, ∃ e₁ > 0, ∀ T : HarmonicRule E a, T.opinion n x = q →
      ∫ z, ‖∫ y, f y ∂(T.opinion (n + k) z) - ∫ y, f y ∂q‖ ∂(historyLaw T n k x) ≤ e₁ →
      0 ≤ (∫ z, featureVariance (T.opinion (n + k) z) f ∂(historyLaw T n k x)) /
            (4 * (a + (n + k : ℕ) + 1)) -
          c * ∫ z, ‖∫ y, f y ∂(T.opinion (n + k) z) - ∫ y, f y ∂q‖ ∂(historyLaw T n k x) ∧
      quadraticTransportSq ((pooledMidpointLaw T ha f n k x : Measure ℝ).map fun u =>
          ∫ y, f y ∂q + (1 + κ * ∫ z, ‖∫ y, f y ∂(T.opinion (n + k) z) - ∫ y, f y ∂q‖
            ∂(historyLaw T n k x)) • (u - ∫ y, f y ∂q))
          (terminalFeatureLaw f T n x : Measure ℝ) ≤
        ENNReal.ofReal ((∫ z, featureVariance (T.opinion (n + k) z) f ∂(historyLaw T n k x)) /
            (4 * (a + (n + k : ℕ) + 1)) -
          c * ∫ z, ‖∫ y, f y ∂(T.opinion (n + k) z) - ∫ y, f y ∂q‖ ∂(historyLaw T n k x)) := by
  obtain ⟨B₀, hB₀⟩ := exists_norm_le_of_fintype f
  obtain ⟨B, hB1, hB⟩ : ∃ B, 1 ≤ B ∧ ∀ y, ‖f y‖ ≤ B :=
    ⟨max B₀ 1, le_max_right _ _, fun y => (hB₀ y).trans (le_max_left _ _)⟩
  have hBpos : 0 < B := by linarith
  obtain ⟨c₀, hc₀, e₁, he₁, hgain⟩ := exists_transport_gain f ha hN x q hq
  set m := ∫ y, f y ∂q with hm
  set V₀ := featureVariance q f / (4 * (a + (n + k : ℕ) + 1)) with hV₀
  have hV₀pos : 0 < V₀ := by positivity
  set D := V₀ + 2 * B with hD
  have hDpos : 0 < D := by positivity
  set κ := c₀ / (6 * D) with hκ
  have hκpos : 0 < κ := by positivity
  refine ⟨min (c₀ / 2) (κ * (V₀ / 4)), by positivity, κ, hκpos,
    min e₁ (min 1 (min (V₀ / B) (min (V₀ / (2 * c₀)) κ⁻¹))), by positivity, fun T hT he => ?_⟩
  obtain ⟨hV1, hV2, ht0, ht1, he0⟩ := T.displacement_facts f (k := k) x hB ha hT
  have hM := T.memLp_pooledMidpointLaw f ha (n := n) (k := k) x
  have hMv := T.integral_sq_pooledMidpointLaw f ha (n := n) (k := k) x m
  have hL : MemLp id 2 (terminalFeatureLaw f T n x : Measure ℝ) :=
    MemLp.of_bound measurable_id.aestronglyMeasurable B
      (ae_norm_le_terminalFeatureLaw f ha T hB n x)
  have hW := T.pooled_transport_le ha (n := n) (k := k) x (.of_discrete : StronglyMeasurable f)
    MemLp.of_discrete (R' := T) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hgainT := hgain T hT (he.trans (min_le_left _ _))
  have hS0 : 0 ≤ ∫ v, (v - m) ^ 2 ∂(terminalFeatureLaw f T n x : Measure ℝ) :=
    integral_nonneg fun v => sq_nonneg _
  set V := (∫ z, featureVariance (T.opinion (n + k) z) f ∂(historyLaw T n k x)) /
    (4 * (a + (n + k : ℕ) + 1))
  set t := ∫ z, ‖∫ y, f y ∂(T.opinion (n + k) z) - m‖ ^ 2 ∂(historyLaw T n k x)
  set e := ∫ z, ‖∫ y, f y ∂(T.opinion (n + k) z) - m‖ ∂(historyLaw T n k x)
  set S := ∫ v, (v - m) ^ 2 ∂(terminalFeatureLaw f T n x : Measure ℝ)
  have he1 : e ≤ 1 := he.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he2 : e * B ≤ V₀ := (le_div_iff₀ hBpos).1
    (he.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have he3 : e * (2 * c₀) ≤ V₀ := (le_div_iff₀ (by positivity)).1
    (he.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))))
  have he4 : κ * e ≤ 1 := by
    have h1 : e ≤ κ⁻¹ := he.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
    calc κ * e ≤ κ * κ⁻¹ := mul_le_mul_of_nonneg_left h1 hκpos.le
      _ = 1 := mul_inv_cancel₀ hκpos.ne'
  have hVhalf : V₀ / 2 ≤ V := by linarith
  have htD : V + t ≤ D := by nlinarith
  have hκD : κ * e * D = c₀ * e / 6 := by
    rw [hκ]
    field_simp
  have hcg : min (c₀ / 2) (κ * (V₀ / 4)) * e ≤ c₀ / 2 * e :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) he0
  have hcs : min (c₀ / 2) (κ * (V₀ / 4)) * e ≤ κ * (V₀ / 4) * e :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) he0
  have hδ : 0 ≤ κ * e := by positivity
  have hc₀e : 0 ≤ c₀ * e := by positivity
  refine ⟨by linarith, ?_⟩
  rcases le_total (t + 3 * V) S with hS | hS
  · refine (transport_stretch_le hM hL m hδ (by linarith) hW).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hMv]
    have h1 := stretch_arith_spread hδ hVhalf htD (by linarith) hS
    linarith
  · refine (transport_stretch_le hM hL m hδ (w := V - c₀ * e) (by linarith)
      (hgainT hS)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hMv]
    have h1 := stretch_arith_gain hδ he4 (by linarith) ht0 hS0 hc₀e htD
    linarith

end Stretch

section Main





theorem exists_better_pooled_law (ha : 0 < a) {n k : ℕ} (hN : 1 ≤ n + k) (x : Fin n → E)
    (q : Measure E) [IsProbabilityMeasure q] (hq : 0 < featureVariance q f) :
    ∃ c > 0, ∃ e₀ > 0, ∀ R : HarmonicRule E a, R.opinion n x = q →
      ∫ z, ‖∫ y, f y ∂(R.opinion (n + k) z) - ∫ y, f y ∂q‖ ∂(historyLaw R n k x) ≤ e₀ →
      ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
        (⨆ R' ∈ continuationRules R (n + k),
          quadraticTransportSq ν ((continuation (R'.future n) x).map (R'.terminalFeature f n x))) +
          ENNReal.ofReal (c * ∫ z, ‖∫ y, f y ∂(R.opinion (n + k) z) - ∫ y, f y ∂q‖
            ∂(historyLaw R n k x)) ≤
        ⨆ R' ∈ continuationRules R (n + k),
          quadraticTransportSq (midpointKernel R ha (n + k) f ∘ₘ historyLaw R n k x)
            ((continuation (R'.future n) x).map (R'.terminalFeature f n x)) := by
  obtain ⟨c, hc, κ, hκ, e₁, he₁, hst⟩ := exists_uniform_stretch f ha hN x q hq
  obtain ⟨C, hC, hsq⟩ := exists_sq_displacement_le f ha k x q
  refine ⟨c / 2, by positivity, min e₁ (c / C), by positivity, fun R hR he => ?_⟩
  have hf : StronglyMeasurable f := .of_discrete
  have hR0 := (hst R hR (he.trans (min_le_left _ _))).1
  have hsqR := hsq R hR (∫ y, f y ∂q)
  have hlow := R.value_sub_le_transport_copying f ha (n := n) (k := k) x (by omega)
  rw [hR] at hlow
  have hstR (R' : HarmonicRule E a) (h : R' ∈ continuationRules R (n + k)) := by
    have h1 := hst R' (by rw [h.1 n (Nat.le_add_right n k), hR])
    have h2 : (pooledMidpointLaw R' ha f n k x : Measure ℝ) =
        (pooledMidpointLaw R ha f n k x : Measure ℝ) := by
      change midpointKernel R' ha (n + k) f ∘ₘ historyLaw R' n k x =
        midpointKernel R ha (n + k) f ∘ₘ historyLaw R n k x
      rw [historyLaw_congr R x h, R.midpointKernel_congr ha hf h]
    rw [h2, h.1 (n + k) le_rfl, historyLaw_congr R x h] at h1
    exact (h1 (he.trans (min_le_left _ _))).2
  have he0 : 0 ≤ ∫ z, ‖∫ y, f y ∂(R.opinion (n + k) z) - ∫ y, f y ∂q‖ ∂(historyLaw R n k x) :=
    integral_nonneg fun z => norm_nonneg _
  set m := ∫ y, f y ∂q
  set V := (∫ z, featureVariance (R.opinion (n + k) z) f ∂(historyLaw R n k x)) /
    (4 * (a + (n + k : ℕ) + 1))
  set t := ∫ z, ‖∫ y, f y ∂(R.opinion (n + k) z) - m‖ ^ 2 ∂(historyLaw R n k x)
  set e := ∫ z, ‖∫ y, f y ∂(R.opinion (n + k) z) - m‖ ∂(historyLaw R n k x)
  have h4 : e * C ≤ c := (le_div_iff₀ hC).1 (he.trans (min_le_right _ _))
  have h5 : t ≤ c * e := by
    refine hsqR.trans ?_
    calc C * e ^ 2 = e * C * e := by ring
      _ ≤ c * e := mul_le_mul_of_nonneg_right h4 he0
  have hmeas : Measurable fun u : ℝ => m + (1 + κ * e) • (u - m) := by fun_prop
  refine ⟨(pooledMidpointLaw R ha f n k x : Measure ℝ).map fun u => m + (1 + κ * e) • (u - m),
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance, ?_⟩
  have h6 : ENNReal.ofReal (V - c * e) + ENNReal.ofReal (c / 2 * e) ≤
      ENNReal.ofReal (V - t / 2) := by
    rw [← ENNReal.ofReal_add hR0 (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine (add_le_add (iSup₂_le hstR) le_rfl).trans (h6.trans (hlow.trans ?_))
  exact le_iSup₂_of_le (f := fun R' (_ : R' ∈ continuationRules R (n + k)) =>
    quadraticTransportSq (midpointKernel R ha (n + k) f ∘ₘ historyLaw R n k x)
      ((continuation (R'.future n) x).map (R'.terminalFeature f n x))) _
    (splice_mem_continuationRules R (n + k) ha.le le_rfl zero_le_one) le_rfl

 
theorem exists_pooled_minimax_lt (ha : 0 < a) {n k : ℕ} (hN : 1 ≤ n + k) (x : Fin n → E)
    (q : Measure E) [IsProbabilityMeasure q] (hq : 0 < featureVariance q f) :
    ∃ e₀ > 0, ∀ R : HarmonicRule E a, R.opinion n x = q →
      0 < ∫ z, ‖∫ y, f y ∂(R.opinion (n + k) z) - ∫ y, f y ∂q‖ ∂(historyLaw R n k x) →
      ∫ z, ‖∫ y, f y ∂(R.opinion (n + k) z) - ∫ y, f y ∂q‖ ∂(historyLaw R n k x) ≤ e₀ →
      ⨅ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν), ⨆ R' ∈ continuationRules R (n + k),
          quadraticTransportSq ν ((continuation (R'.future n) x).map (R'.terminalFeature f n x)) <
        ⨆ R' ∈ continuationRules R (n + k),
          quadraticTransportSq (midpointKernel R ha (n + k) f ∘ₘ historyLaw R n k x)
            ((continuation (R'.future n) x).map (R'.terminalFeature f n x)) := by
  obtain ⟨c, hc, e₀, he₀, h⟩ := exists_better_pooled_law f ha hN x q hq
  refine ⟨e₀, he₀, fun R hR h0 he => ?_⟩
  obtain ⟨ν, hν, h1⟩ := h R hR he
  have h2 : ⨆ R' ∈ continuationRules R (n + k),
      quadraticTransportSq (midpointKernel R ha (n + k) f ∘ₘ historyLaw R n k x)
        ((continuation (R'.future n) x).map (R'.terminalFeature f n x)) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup₂_le fun R' hR' =>
      R.pooled_transport_le ha x (.of_discrete : StronglyMeasurable f) MemLp.of_discrete hR')
  refine (iInf₂_le ν hν).trans_lt (lt_of_lt_of_le (ENNReal.lt_add_right ?_ ?_) h1)
  · exact ne_top_of_le_ne_top h2 (le_self_add.trans h1)
  · exact (ENNReal.ofReal_pos.2 (mul_pos hc h0)).ne'

end Main

end CovarianceLoss.GaussianInterval.HarmonicRule

import CovarianceLoss.Intervention.FourthCumulant
import CovarianceLoss.Intervention.StickBerryEsseen













namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.GaussianInterval
open CovarianceLoss.Dirichlet
open scoped ENNReal Topology

variable {E : Type*} [MeasurableSpace E]



noncomputable def gammaRandomLaw (r : ℝ) (hr : 0 < r) (q : Measure E) [IsProbabilityMeasure q] :
    Measure (ℝ × ProbabilityMeasure E) :=
  (gammaMeasure0 r 1).prod (stickLaw r hr q)

 
noncomputable def scaledMeasure (p : ℝ × ProbabilityMeasure E) : Measure E :=
  ENNReal.ofReal p.1 • (p.2 : Measure E)

instance (p : ℝ × ProbabilityMeasure E) : IsFiniteMeasure (scaledMeasure p) := by
  rw [scaledMeasure]
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

theorem scaledMeasure_apply (p : ℝ × ProbabilityMeasure E) (A : Set E) :
    scaledMeasure p A = ENNReal.ofReal p.1 * (p.2 : Measure E) A := rfl

theorem measurable_scaledMeasure : Measurable (scaledMeasure (E := E)) :=
  Measure.measurable_of_measurable_coe _ fun A hA => by
    simp only [scaledMeasure_apply]
    exact measurable_fst.ennreal_ofReal.mul
      ((Measure.measurable_coe hA).comp (measurable_subtypeVal.comp measurable_snd))

theorem integral_scaledMeasure {p : ℝ × ProbabilityMeasure E} (hp : 0 ≤ p.1) (h : E → ℝ) :
    ∫ y, h y ∂(scaledMeasure p) = p.1 * ∫ y, h y ∂(p.2 : Measure E) := by
  rw [scaledMeasure, integral_smul_measure, ENNReal.toReal_ofReal hp, smul_eq_mul]

 
noncomputable def gammaIntegral (h : E → ℝ) (p : ℝ × ProbabilityMeasure E) : ℝ :=
  p.1 * ∫ y, h y ∂(p.2 : Measure E)

theorem gammaIntegral_eq {p : ℝ × ProbabilityMeasure E} (hp : 0 ≤ p.1) (h : E → ℝ) :
    gammaIntegral h p = ∫ y, h y ∂(scaledMeasure p) :=
  (integral_scaledMeasure hp h).symm

theorem measurable_gammaIntegral {h : E → ℝ} (hh : Measurable h) : Measurable (gammaIntegral h) :=
  measurable_fst.mul ((measurable_integral_probabilityMeasure hh).comp measurable_snd)

variable {r : ℝ} (hr : 0 < r) (q : Measure E) [IsProbabilityMeasure q]

theorem isProbabilityMeasure_gammaRandomLaw : IsProbabilityMeasure (gammaRandomLaw r hr q) := by
  have := isProbabilityMeasure_gammaMeasure0 hr.le one_pos
  rw [gammaRandomLaw]
  infer_instance

 
theorem ae_fst_pos_gammaRandomLaw : ∀ᵐ p ∂(gammaRandomLaw r hr q), 0 < p.1 := by
  have := isProbabilityMeasure_gammaMeasure0 hr.le one_pos
  have h1 : ∀ᵐ t ∂(gammaMeasure0 r 1), 0 < t := by
    rw [gammaMeasure0, ite_eq_right hr.ne']
    exact (measure_eq_zero_iff_ae_notMem.mp (gammaMeasure_Iic_eq_zero' hr zero_lt_one)).mono
      fun t ht => not_le.mp ht
  exact Measure.quasiMeasurePreserving_fst.ae h1

section Partition

variable {J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] {c : E → J}

omit [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem gammaTotal_smul_gammaNormalized {x : J → ℝ} (hx : 0 < gammaTotal x) :
    gammaTotal x • gammaNormalized x = x := by
  funext j
  rw [Pi.smul_apply, gammaNormalized, smul_eq_mul, mul_div_cancel₀ _ hx.ne']



theorem map_cells_gammaRandomLaw (hc : Measurable c) :
    (gammaRandomLaw r hr q).map (fun p => p.1 • cellVector c p.2) =
      gammaVectorMeasure fun j => r * q.real (c ⁻¹' {j}) := by
  set α : J → ℝ := fun j => r * q.real (c ⁻¹' {j}) with hαdef
  have hα (j : J) : 0 ≤ α j := mul_nonneg hr.le measureReal_nonneg
  have hsum : gammaTotal α = r := sum_scaled_weight hc q r
  have hpos : 0 < ∑ j, α j := by
    change 0 < gammaTotal α
    rwa [hsum]
  have := isProbabilityMeasure_gammaMeasure0 hr.le one_pos
  have := isProbabilityMeasure_gammaNormalizedLaw hα
  have hm : Measurable fun p : ℝ × (J → ℝ) => p.1 • p.2 := by fun_prop
  have h1 := gammaAggregation hα
  unfold FiniteGammaAggregation at h1
  rw [hsum, ← map_cellVector_stickLaw hr q hc] at h1
  have h2 : (gammaRandomLaw r hr q).map (Prod.map id (cellVector c)) =
      (gammaMeasure0 r 1).prod ((stickLaw r hr q).map (cellVector c)) := by
    rw [gammaRandomLaw, ← Measure.map_prod_map _ _ measurable_id (measurable_cellVector hc),
      Measure.map_id]
  have h3 : (fun p : ℝ × ProbabilityMeasure E => p.1 • cellVector c p.2) =
      (fun p : ℝ × (J → ℝ) => p.1 • p.2) ∘ Prod.map id (cellVector c) := rfl
  rw [h3, ← Measure.map_map hm (measurable_id.prodMap (measurable_cellVector hc)), h2, ← h1,
    Measure.map_map hm measurable_gammaJoint]
  conv_rhs => rw [← Measure.map_id (μ := gammaVectorMeasure α)]
  refine Measure.map_congr ?_
  filter_upwards [ae_gammaTotal_pos hα hpos] with x hx
  exact gammaTotal_smul_gammaNormalized hx

 
theorem map_masses_gammaRandomLaw (hc : Measurable c) :
    (gammaRandomLaw r hr q).map (fun p j => (scaledMeasure p).real (c ⁻¹' {j})) =
      gammaVectorMeasure fun j => r * q.real (c ⁻¹' {j}) := by
  rw [← map_cells_gammaRandomLaw hr q hc]
  refine Measure.map_congr ?_
  filter_upwards [ae_fst_pos_gammaRandomLaw hr q] with p hp
  funext j
  rw [Pi.smul_apply, smul_eq_mul, Measure.real, scaledMeasure_apply, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp.le]
  rfl



theorem gammaIntegral_sub_eq_gammaSum (hc : Measurable c) (g : J → ℝ)
    (p : ℝ × ProbabilityMeasure E) :
    gammaIntegral (fun y => g (c y)) p - r * ∫ y, g (c y) ∂q =
      gammaSum g (fun j => r * q.real (c ⁻¹' {j})) (p.1 • cellVector c p.2) := by
  rw [gammaIntegral, integral_comp_cell (p.2 : Measure E) hc g, integral_comp_cell q hc g, gammaSum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  change p.1 * ((p.2 : Measure E).real (c ⁻¹' {j}) * g j) - _ =
    g j * (p.1 * (p.2 : Measure E).real (c ⁻¹' {j}) - _)
  ring

 
theorem moments_gammaRandomLaw_of_finite (hc : Measurable c) (g : J → ℝ) :
    ∫ p, (gammaIntegral (fun y => g (c y)) p - r * ∫ y, g (c y) ∂q) ^ 1
        ∂(gammaRandomLaw r hr q) = 0 ∧
      ∫ p, (gammaIntegral (fun y => g (c y)) p - r * ∫ y, g (c y) ∂q) ^ 2
        ∂(gammaRandomLaw r hr q) = r * ∫ y, g (c y) ^ 2 ∂q ∧
      ∫ p, (gammaIntegral (fun y => g (c y)) p - r * ∫ y, g (c y) ∂q) ^ 4
        ∂(gammaRandomLaw r hr q) =
          6 * r * ∫ y, g (c y) ^ 4 ∂q + 3 * (r * ∫ y, g (c y) ^ 2 ∂q) ^ 2 := by
  set α : J → ℝ := fun j => r * q.real (c ⁻¹' {j}) with hαdef
  have hα (j : J) : 0 ≤ α j := mul_nonneg hr.le measureReal_nonneg
  have := isProbabilityMeasure_gammaVectorMeasure hα
  have hm : Measurable fun p : ℝ × ProbabilityMeasure E => p.1 • cellVector c p.2 :=
    measurable_fst.smul ((measurable_cellVector hc).comp measurable_snd)
  have h1 (k : ℕ) : ∫ p, (gammaIntegral (fun y => g (c y)) p - r * ∫ y, g (c y) ∂q) ^ k
      ∂(gammaRandomLaw r hr q) = ∫ x, gammaSum g α x ^ k ∂(gammaVectorMeasure α) := by
    rw [hαdef, ← map_cells_gammaRandomLaw hr q hc, integral_map hm.aemeasurable
      ((measurable_gammaSum _ _).pow_const k).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun p => by
      change _ ^ k = _ ^ k
      rw [gammaIntegral_sub_eq_gammaSum q hc g p])
  have h2 (k : ℕ) : ∑ j, g j ^ k * α j = r * ∫ y, g (c y) ^ k ∂q := by
    rw [integral_comp_cell q hc fun j => g j ^ k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [hαdef]
      ring
  have h3 : ∫ x, gammaSum g α x ^ 2 ∂(gammaVectorMeasure α) = r * ∫ y, g (c y) ^ 2 ∂q := by
    rw [← h2, ← variance_gammaSum hα g, variance_of_integral_eq_zero
      (measurable_gammaSum _ _).aemeasurable (integral_gammaSum hα g)]
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]
    simpa only [pow_one] using integral_gammaSum hα g
  · rw [h1, h3]
  · have h4 := integral_sub_mean_pow_four (gammaSum g α) (gammaVectorMeasure α)
    rw [integral_gammaSum hα g, fourthCumulant_gammaSum hα g, variance_gammaSum hα g, h2, h2] at h4
    simp only [sub_zero] at h4
    rw [h1, h4]
    ring

end Partition

section Bounded

variable {h : E → ℝ} {C : ℝ}

theorem memLp_four_fst_gammaRandomLaw :
    MemLp (fun p : ℝ × ProbabilityMeasure E => p.1) 4 (gammaRandomLaw r hr q) := by
  have := isProbabilityMeasure_gammaMeasure0 hr.le one_pos
  exact (memLp_four_gammaMeasure0 hr.le).comp_measurePreserving measurePreserving_fst

omit [IsProbabilityMeasure q] in
theorem abs_gammaIntegral_le (hC : ∀ y, |h y| ≤ C) (p : ℝ × ProbabilityMeasure E) :
    |gammaIntegral h p| ≤ |p.1| * C := by
  have h1 := norm_integral_le_of_norm_le_const (μ := (p.2 : Measure E)) (f := h) (C := C)
    (ae_of_all _ hC)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h1
  rw [gammaIntegral, abs_mul]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

theorem memLp_four_gammaIntegral (hh : Measurable h) (hC : ∀ y, |h y| ≤ C) :
    MemLp (gammaIntegral h) 4 (gammaRandomLaw r hr q) := by
  refine ((memLp_four_fst_gammaRandomLaw hr q).norm.mul_const C).mono'
    (measurable_gammaIntegral hh).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  exact abs_gammaIntegral_le hC p

 
theorem tendsto_integral_of_uniform (μ : Measure E) [IsProbabilityMeasure μ] {hs : ℕ → E → ℝ}
    (hsm : ∀ k, Measurable (hs k)) (hsC : ∀ k y, |hs k y| ≤ C) {η : ℕ → ℝ}
    (hη : Tendsto η atTop (𝓝 0)) (hsh : ∀ k y, |hs k y - h y| ≤ η k) (i : ℕ) :
    Tendsto (fun k => ∫ y, hs k y ^ i ∂μ) atTop (𝓝 (∫ y, h y ^ i ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => C ^ i)
    (fun k => ((hsm k).pow_const i).aestronglyMeasurable) (integrable_const _)
    (fun k => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
  · rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hsC k y) i
  · exact (tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) (fun k => hsh k y) hη)).pow i

 
theorem tendsto_central_moment {hs : ℕ → E → ℝ} (hsm : ∀ k, Measurable (hs k))
    (hsC : ∀ k y, |hs k y| ≤ C) {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hsh : ∀ k y, |hs k y - h y| ≤ η k) {i : ℕ} (hi : i ≤ 4) :
    Tendsto (fun k => ∫ p, (gammaIntegral (hs k) p - r * ∫ y, hs k y ∂q) ^ i
      ∂(gammaRandomLaw r hr q)) atTop (𝓝 (∫ p, (gammaIntegral h p - r * ∫ y, h y ∂q) ^ i
        ∂(gammaRandomLaw r hr q))) := by
  have := isProbabilityMeasure_gammaRandomLaw hr q
  have hlim (μ : Measure E) [IsProbabilityMeasure μ] :
      Tendsto (fun k => ∫ y, hs k y ∂μ) atTop (𝓝 (∫ y, h y ∂μ)) := by
    simpa only [pow_one] using tendsto_integral_of_uniform μ hsm hsC hη hsh 1
  have hbound : MemLp (fun p : ℝ × ProbabilityMeasure E => ‖p.1‖ * C + r * C) 4
      (gammaRandomLaw r hr q) :=
    ((memLp_four_fst_gammaRandomLaw hr q).norm.mul_const C).add (memLp_const _)
  refine tendsto_integral_of_dominated_convergence
    (fun p : ℝ × ProbabilityMeasure E => (‖p.1‖ * C + r * C) ^ i)
    (fun k => (((measurable_gammaIntegral (hsm k)).sub_const _).pow_const i).aestronglyMeasurable)
    (integrable_pow_of_memLp_four hbound hi) (fun k => ae_of_all _ fun p => ?_)
    (ae_of_all _ fun p => ?_)
  · rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) i
    have h1 := norm_integral_le_of_norm_le_const (μ := q) (f := hs k) (C := C)
      (ae_of_all _ (hsC k))
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h1
    rw [abs_mul r, abs_of_pos hr]
    exact add_le_add (abs_gammaIntegral_le (hsC k) p) (mul_le_mul_of_nonneg_left h1 hr.le)
  · exact (((hlim (p.2 : Measure E)).const_mul p.1).sub ((hlim q).const_mul r)).pow i




theorem moments_gammaIntegral (hh : Measurable h) (hC : ∀ y, |h y| ≤ C) :
    ∫ p, gammaIntegral h p ∂(gammaRandomLaw r hr q) = r * ∫ y, h y ∂q ∧
      Var[gammaIntegral h; gammaRandomLaw r hr q] = r * ∫ y, h y ^ 2 ∂q ∧
      fourthCumulant (gammaIntegral h) (gammaRandomLaw r hr q) = 6 * r * ∫ y, h y ^ 4 ∂q := by
  have := isProbabilityMeasure_gammaRandomLaw hr q
  have hC0 : 0 ≤ C := by
    obtain ⟨y⟩ := q.nonempty_of_neZero
    exact (abs_nonneg _).trans (hC y)
  have hη (k : ℕ) : 0 < 1 / ((k : ℝ) + 1) := by positivity
  have hη0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  choose K c g hc hg hgh using fun k => exists_finite_approx hh hC hC0 (hη k)
  have hsm (k : ℕ) : Measurable fun y => g k (c k y) := (measurable_of_countable _).comp (hc k)
  have hsC (k : ℕ) (y : E) : |g k (c k y)| ≤ C := hg k _
  have hfin (k : ℕ) := moments_gammaRandomLaw_of_finite hr q (hc k) (g k)
  have hlim (i : ℕ) := tendsto_integral_of_uniform (h := h) q hsm hsC hη0 hgh i
  have hmom {i : ℕ} (hi : i ≤ 4) := tendsto_central_moment (h := h) hr q hsm hsC hη0 hgh hi
  have hL := memLp_four_gammaIntegral hr q hh hC
  have h1 : ∫ p, (gammaIntegral h p - r * ∫ y, h y ∂q) ^ 1 ∂(gammaRandomLaw r hr q) = 0 := by
    refine tendsto_nhds_unique (hmom (by norm_num)) ?_
    simp only [fun k => (hfin k).1]
    exact tendsto_const_nhds
  have h2 : ∫ p, (gammaIntegral h p - r * ∫ y, h y ∂q) ^ 2 ∂(gammaRandomLaw r hr q) =
      r * ∫ y, h y ^ 2 ∂q := by
    refine tendsto_nhds_unique (hmom (by norm_num)) ?_
    simp only [fun k => (hfin k).2.1]
    exact (hlim 2).const_mul r
  have h4 : ∫ p, (gammaIntegral h p - r * ∫ y, h y ∂q) ^ 4 ∂(gammaRandomLaw r hr q) =
      6 * r * ∫ y, h y ^ 4 ∂q + 3 * (r * ∫ y, h y ^ 2 ∂q) ^ 2 := by
    refine tendsto_nhds_unique (hmom le_rfl) ?_
    simp only [fun k => (hfin k).2.2]
    exact ((hlim 4).const_mul _).add ((((hlim 2).const_mul r).pow 2).const_mul 3)
  have hmean : ∫ p, gammaIntegral h p ∂(gammaRandomLaw r hr q) = r * ∫ y, h y ∂q := by
    simp only [pow_one] at h1
    rw [integral_sub (hL.integrable (by norm_num)) (integrable_const _), integral_const,
      probReal_univ, one_smul] at h1
    linarith
  have hvar : Var[gammaIntegral h; gammaRandomLaw r hr q] = r * ∫ y, h y ^ 2 ∂q := by
    rw [variance_eq_integral hL.aemeasurable, hmean, h2]
  refine ⟨hmean, hvar, ?_⟩
  rw [fourthCumulant, hmean, h4, hvar]
  ring

end Bounded

end CovarianceLoss.Intervention

import CovarianceLoss.GaussianInterval.CoupledLimit
import CovarianceLoss.GaussianInterval.KallenbergTheorem
import CovarianceLoss.GaussianInterval.UrnVariation













namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset unitInterval
open CovarianceLoss.JointPath
open scoped ENNReal NNReal Topology

universe u

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] {a : ℝ} (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀] (ha : 0 < a) {g : E → ℝ}

 
noncomputable def urnDisplacement (g : E → ℝ) (n : ℕ) (x : Fin n → E) (k : ℕ) (p : ℕ → E) : ℝ :=
  √n * (pathMean ((polyaRule Q₀ ha).future n) g x k p - (polyaRule Q₀ ha).predictiveMean g n x)

 
theorem abs_urnDisplacement_step_le_one (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1) (n : ℕ)
    (x : Fin n → E) (k : ℕ) (p : ℕ → E) :
    |urnDisplacement Q₀ ha g n x (k + 1) p - urnDisplacement Q₀ ha g n x k p| ≤ 1 := by
  refine (abs_embeddedUrn_step_le Q₀ ha hg hg1 n x k p).trans ?_
  have h1 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg (√(n : ℝ) - 1)]

 
noncomputable def stepVariation (g : E → ℝ) (n : ℕ) (x : Fin n → E) (k : ℕ) (p : ℕ → E) : ℝ :=
  ∑ r ∈ range k, (n : ℝ) * ((a + n + r + 1) ^ 2)⁻¹ *
    (1 - pathMean ((polyaRule Q₀ ha).future n) g x r p ^ 2)





theorem abs_embeddedUrn_sub_le (hg1 : ∀ x, g x ^ 2 = 1) {n : ℕ} {x : Fin n → E} {p : ℕ → E}
    (hp : Tendsto (fun k => pathMean ((polyaRule Q₀ ha).future n) g x k p) atTop
      (𝓝 (pathTerminal ((polyaRule Q₀ ha).future n) g x p)))
    {b : ℝ≥0 → ℝ} (hb : Continuous b) {e r : ℝ}
    (h1 : ∀ k, |urnDisplacement Q₀ ha g n x k p - b (stepVariation Q₀ ha g n x k p).toNNReal| ≤ r)
    (h2 : ∀ t, |urnVariation Q₀ ha g n x t p - t| ≤ e)
    (h3 : ∀ s ≤ 1, ∀ t ≤ 1, dist s t ≤ e → |b s - b t| ≤ r) (t : I) :
    |embeddedUrn Q₀ ha g n x p t - b (toNNReal t)| ≤ 2 * r := by
  have hs : (0 : ℝ) < a + n := by positivity
  have hu := sq_pathMean_mem Q₀ ha hg1 n x
  have hm := monotone_urnVariation Q₀ ha hg1 n x p
  have d1 : |embeddedUrn Q₀ ha g n x p t - b (urnVariation Q₀ ha g n x t p).toNNReal| ≤ r := by
    rw [embeddedUrn, urnPath, embedPath_apply hs (tendsto_scaled hp _ _), urnVariation]
    induction ht : clockIndex (a + n) t using ENat.recTopCoe with
    | coe k =>
      rw [extendSeq_natCast, clockSum_eq_sum ht]
      exact h1 k
    | top =>
      have h4 : clockSum (a + n) n
          (fun k => 1 - pathMean ((polyaRule Q₀ ha).future n) g x k p ^ 2) t =
          ∑' k : ℕ, (n : ℝ) * ((a + n + k + 1) ^ 2)⁻¹ *
            (1 - pathMean ((polyaRule Q₀ ha).future n) g x k p ^ 2) := by
        rw [clockSum, ht]
        exact tsum_congr fun k => ite_eq_left le_top
      have h5 : Summable fun k : ℕ => (n : ℝ) * ((a + n + k + 1) ^ 2)⁻¹ *
          (1 - pathMean ((polyaRule Q₀ ha).future n) g x k p ^ 2) :=
        Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (hu k p).1)
          (fun k => mul_le_of_le_one_right (by positivity) (hu k p).2) (summable_gain hs n)
      have h6 : Tendsto (fun k => b (stepVariation Q₀ ha g n x k p).toNNReal) atTop
          (𝓝 (b (∑' k : ℕ, (n : ℝ) * ((a + n + k + 1) ^ 2)⁻¹ *
            (1 - pathMean ((polyaRule Q₀ ha).future n) g x k p ^ 2)).toNNReal)) :=
        (hb.tendsto _).comp ((continuous_real_toNNReal.tendsto _).comp h5.hasSum.tendsto_sum_nat)
      rw [extendSeq_top, h4]
      exact le_of_tendsto ((tendsto_scaled hp n _).sub h6).abs (Eventually.of_forall h1)
  have d2 : 0 ≤ urnVariation Q₀ ha g n x t p :=
    tsum_nonneg fun k => by
      split_ifs
      · exact mul_nonneg (by positivity) (hu k p).1
      · exact le_rfl
  have d3 : urnVariation Q₀ ha g n x t p ≤ 1 := by
    have h4 := urnVariation_one_le Q₀ ha hg1 n x p
    exact (hm (show t ≤ 1 from t.2.2)).trans (h4.1.trans h4.2.le)
  have d4 : |b (urnVariation Q₀ ha g n x t p).toNNReal - b (toNNReal t)| ≤ r := by
    refine h3 _ ?_ _ ?_ ?_
    · rw [Real.toNNReal_le_one]
      exact d3
    · exact_mod_cast t.2.2
    · rw [NNReal.dist_eq, Real.coe_toNNReal _ d2, coe_toNNReal]
      exact h2 t
  have d5 := abs_sub_le (embeddedUrn Q₀ ha g n x p t) (b (urnVariation Q₀ ha g n x t p).toNNReal)
    (b (toNNReal t))
  linarith

variable [Nonempty E]

 
theorem martingale_urnDisplacement (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1) (n : ℕ)
    (x : Fin n → E) :
    Martingale (urnDisplacement Q₀ ha g n x) (futureFiltration E x)
        (continuation ((polyaRule Q₀ ha).future n) x) ∧
      urnDisplacement Q₀ ha g n x 0 =ᵐ[continuation ((polyaRule Q₀ ha).future n) x] 0 := by
  have h1 := ((polyaRule Q₀ ha).harmonicSteps n).harmonicPath (by positivity) hg
    (abs_le_one_of_sq_eq_one hg1) x
  have h2 : ∫ t, g t ∂((polyaRule Q₀ ha).future n 0 (start x)) =
      (polyaRule Q₀ ha).predictiveMean g n x := by rw [future_zero, predictiveMean]
  rw [h2] at h1
  have h3 := h1.scaledMartingale n
  exact ⟨h3.martingale, h3.start⟩



theorem ae_predictableVariation_urnDisplacement (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1)
    (n : ℕ) (x : Fin n → E) :
    ∀ᵐ p ∂(continuation ((polyaRule Q₀ ha).future n) x), ∀ k,
      predictableVariation (urnDisplacement Q₀ ha g n x) (futureFiltration E x)
          (continuation ((polyaRule Q₀ ha).future n) x) k p = stepVariation Q₀ ha g n x k p := by
  filter_upwards [ae_all_iff.2 (condExp_sq_embeddedUrn_step Q₀ ha hg hg1 n x)] with p h1 k
  exact sum_congr rfl fun r _ => h1 r

variable {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} {W : ℝ≥0 → Ω' → ℝ}




theorem exists_embeddedUrn_couplings [StandardBorelSpace Ω'] [Nonempty Ω'] (hg : Measurable g)
    (hg1 : ∀ x, g x ^ 2 = 1) {y : ℕ → Σ n, Fin n → E}
    (hN : Tendsto (fun j => (y j).1) atTop atTop)
    (hc : Tendsto (fun j => (polyaRule Q₀ ha).predictiveMean g (y j).1 (y j).2) atTop (𝓝 0))
    (hW : IsNormalizedBrownian W P) :
    ∃ π : ∀ _ : ℕ, Measure ((ℕ → E) × Ω'),
      (∀ j, MeasurePreserving Prod.fst (π j)
          (continuation ((polyaRule Q₀ ha).future (y j).1) (y j).2) ∧
        MeasurePreserving Prod.snd (π j) P) ∧
      ∀ ε, 0 < ε → Tendsto (fun j => π j {z | ∃ t : I,
        ε < |embeddedUrn Q₀ ha g (y j).1 (y j).2 z.1 t - W (toNNReal t) z.2|}) atTop (𝓝 0) := by
  have hNR : Tendsto (fun j => ((y j).1 : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hM (j : ℕ) := martingale_urnDisplacement Q₀ ha hg hg1 (y j).1 (y j).2
  have hstep : ∀ ε, 0 < ε → Tendsto
      (fun j => continuation ((polyaRule Q₀ ha).future (y j).1) (y j).2 {p | ∃ k,
        ε < |urnDisplacement Q₀ ha g (y j).1 (y j).2 (k + 1) p -
          urnDisplacement Q₀ ha g (y j).1 (y j).2 k p|}) atTop (𝓝 0) := by
    intro ε hε
    have h1 : Tendsto (fun j => 2 / √((y j).1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hNR)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h1.eventually (eventually_lt_nhds hε), hNR.eventually_gt_atTop 0] with j hj h0
    have h2 : {p : ℕ → E | ∃ k, ε < |urnDisplacement Q₀ ha g (y j).1 (y j).2 (k + 1) p -
        urnDisplacement Q₀ ha g (y j).1 (y j).2 k p|} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun p ⟨k, hk⟩ => ?_
      have h3 := abs_embeddedUrn_step_le Q₀ ha hg hg1 (y j).1 (y j).2 k p
      have h4 : 2 * √((y j).1 : ℝ) / (a + (y j).1 + 1) ≤ 2 / √((y j).1 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.2 h0), mul_assoc,
          Real.mul_self_sqrt h0.le]
        linarith
      exact absurd ((h3.trans h4).trans hj.le) (not_le.2 hk)
    rw [h2, measure_empty]
  obtain ⟨π, hπ, hπ1, -⟩ := kallenberg_predictable_clock hW (fun j => (hM j).1) (fun j => (hM j).2)
    (fun j k => ae_of_all _ (abs_urnDisplacement_step_le_one Q₀ ha hg hg1 (y j).1 (y j).2 k)) hstep
  refine ⟨π, hπ, fun ε hε => ENNReal.tendsto_nhds_zero.2 fun η hη => ?_⟩
  have hP := hW.isProbabilityMeasure
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨K, hK⟩ := ((tendsto_measure_modulus (P := P) hW.measurable hW.continuous 1
    hε2).eventually (eventually_le_nhds hη2)).exists
  have hK0 : (0 : ℝ) < 1 / ((K : ℝ) + 1) := by positivity
  have h1 := (hπ1 (ε / 2) hε2).add (tendsto_measure_urnVariation Q₀ ha hg hg1 hN hc hK0)
  rw [add_zero] at h1
  filter_upwards [h1.eventually (eventually_le_nhds hη2)] with j hj
  set n := (y j).1
  set x := (y j).2
  let μ : Measure (ℕ → E) := continuation ((polyaRule Q₀ ha).future n) x
  let E1 : Set ((ℕ → E) × Ω') := {z | ∃ k,
    predictableVariation (urnDisplacement Q₀ ha g n x) (futureFiltration E x) μ k z.1 ≤ 1 ∧
      ε / 2 < |urnDisplacement Q₀ ha g n x k z.1 - W (predictableVariation
        (urnDisplacement Q₀ ha g n x) (futureFiltration E x) μ k z.1).toNNReal z.2|}
  let E2 : Set ((ℕ → E) × Ω') := {z | ∃ t : I,
    1 / ((K : ℝ) + 1) < |urnVariation Q₀ ha g n x t z.1 - t|}
  let E3 : Set ((ℕ → E) × Ω') := {z | ∃ s ≤ 1, ∃ t ≤ 1, dist s t ≤ 1 / ((K : ℝ) + 1) ∧
    ε / 2 < |W s z.2 - W t z.2|}
  have b2 : π j E2 ≤ μ {p | ∃ t : I, 1 / ((K : ℝ) + 1) < |urnVariation Q₀ ha g n x t p - t|} := by
    refine (Measure.le_map_apply (μ := π j) measurable_fst.aemeasurable
      {p : ℕ → E | ∃ t : I, 1 / ((K : ℝ) + 1) < |urnVariation Q₀ ha g n x t p - t|}).trans ?_
    rw [(hπ j).1.map_eq]
  have b3 : π j E3 ≤ η / 2 := by
    refine (Measure.le_map_apply (μ := π j) measurable_snd.aemeasurable
      {ω : Ω' | ∃ s ≤ 1, ∃ t ≤ 1, dist s t ≤ 1 / ((K : ℝ) + 1) ∧
        ε / 2 < |W s ω - W t ω|}).trans ?_
    rw [(hπ j).2.map_eq]
    exact hK
  have hae := (hπ j).1.quasiMeasurePreserving.ae
    ((((polyaRule Q₀ ha).harmonicSteps n).ae_tendsto_pathTerminal (by positivity) hg
      (abs_le_one_of_sq_eq_one hg1) x).and
        (ae_predictableVariation_urnDisplacement Q₀ ha hg hg1 n x))
  refine (measure_mono_ae (t := (E1 ∪ E2) ∪ E3) ?_).trans ((measure_union_le _ _).trans
    ((add_le_add (((measure_union_le _ _).trans (add_le_add le_rfl b2)).trans hj) b3).trans
      (ENNReal.add_halves η).le))
  filter_upwards [hae] with z hz hbad
  by_contra hgood
  have hgood1 : z ∉ (E1 ∪ E2) ∪ E3 := hgood
  simp only [Set.mem_union, not_or] at hgood1
  obtain ⟨⟨c1, c2⟩, c3⟩ := hgood1
  obtain ⟨t, ht⟩ := hbad
  have d1 (k : ℕ) : stepVariation Q₀ ha g n x k z.1 ≤ 1 := by
    have h2 := urnVariation_one_le Q₀ ha hg1 n x z.1
    refine le_trans ?_ (h2.1.trans h2.2.le)
    have hu := sq_pathMean_mem Q₀ ha hg1 n x
    rw [urnVariation, clockSum_one]
    exact Summable.sum_le_tsum (range k)
      (fun r _ => mul_nonneg (by positivity) (hu r z.1).1)
      (Summable.of_nonneg_of_le (fun r => mul_nonneg (by positivity) (hu r z.1).1)
        (fun r => mul_le_of_le_one_right (by positivity) (hu r z.1).2)
          (summable_gain (by positivity) n))
  have h2 := abs_embeddedUrn_sub_le Q₀ ha hg1 (b := fun t => W t z.2) hz.1 (hW.continuous z.2)
    (e := 1 / ((K : ℝ) + 1)) (r := ε / 2)
    (fun k => not_lt.1 fun h3 => c1 ⟨k, by
      rw [hz.2 k]
      exact ⟨d1 k, h3⟩⟩)
    (fun t => not_lt.1 fun h3 => c2 ⟨t, h3⟩)
    (fun s hs t ht hst => not_lt.1 fun h3 => c3 ⟨s, hs, t, ht, hst, h3⟩) t
  linarith



theorem tendstoInDistribution_embeddedUrn_of_kallenberg [IsProbabilityMeasure P]
    (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1) {y : ℕ → Σ n, Fin n → E}
    (hN : Tendsto (fun j => (y j).1) atTop atTop)
    (hc : Tendsto (fun j => (polyaRule Q₀ ha).predictiveMean g (y j).1 (y j).2) atTop (𝓝 0))
    (hW : IsNormalizedBrownian W P) :
    TendstoInDistribution (fun j => embeddedUrn Q₀ ha g (y j).1 (y j).2) atTop
      (hW.unitPath √1) (fun j => continuation ((polyaRule Q₀ ha).future (y j).1) (y j).2) P := by
  have hU (j : ℕ) : AEMeasurable (embeddedUrn Q₀ ha g (y j).1 (y j).2)
      (continuation ((polyaRule Q₀ ha).future (y j).1) (y j).2) :=
    aemeasurable_embedPath (by positivity) (fun k => (((martingale_urnDisplacement Q₀ ha hg hg1
      (y j).1 (y j).2).1.stronglyMeasurable k).mono ((futureFiltration E (y j).2).le k)).measurable)
      ((((polyaRule Q₀ ha).harmonicSteps (y j).1).ae_tendsto_pathTerminal (by positivity) hg
        (abs_le_one_of_sq_eq_one hg1) (y j).2).mono fun _ hp => tendsto_scaled hp _ _)
  have hV := hW.isNormalizedBrownian_continuousPath
  have hVP := hV.isProbabilityMeasure
  have hVm : Measurable (hV.unitPath √1) := measurable_of_continuous_paths
    (hV.continuous_unitPath √1) (hV.measurable_unitPath_apply √1)
  have hWm : Measurable (hW.unitPath √1) := measurable_of_continuous_paths
    (hW.continuous_unitPath √1) (hW.measurable_unitPath_apply √1)
  obtain ⟨π, hπ, hπ1⟩ := exists_embeddedUrn_couplings Q₀ ha hg hg1 hN hc hV
  have h1 : TendstoInDistribution (fun j => embeddedUrn Q₀ ha g (y j).1 (y j).2) atTop
      (hV.unitPath √1) (fun j => continuation ((polyaRule Q₀ ha).future (y j).1) (y j).2)
        (P.map hW.continuousPath) := by
    refine tendstoInDistribution_of_coupling hU hVm.aemeasurable (fun j => (hπ j).1)
      (fun j => (hπ j).2) fun ε hε => ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hπ1 ε hε)
      (fun j => zero_le) fun j => measure_mono fun z hz => ?_
    by_contra hgood
    have h2 (t : I) : |embeddedUrn Q₀ ha g (y j).1 (y j).2 z.1 t - hV.unitPath √1 z.2 t| ≤ ε := by
      rw [hV.unitPath_apply, Real.sqrt_one, one_mul]
      exact not_lt.1 fun h3 => hgood ⟨t, h3⟩
    refine absurd hz (not_lt.2 ((SkorokhodSpace.edist_le_iSup _ _).trans (iSup_le fun t => ?_)))
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (h2 t)
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hU hWm.aemeasurable).2
    fun F => ?_
  have h3 := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hU
    hVm.aemeasurable).1 h1 F
  have h4 (ω : Ω') : hV.unitPath √1 (hW.continuousPath ω) = hW.unitPath √1 ω := by
    refine SkorokhodSpace.ext (funext fun t => ?_)
    change √1 * (W (toNNReal t) ω - W 0 ω) = √1 * W (toNNReal t) ω
    rw [hW.zero, sub_zero]
  have h5 : ∫ f, F (hV.unitPath √1 f) ∂(P.map hW.continuousPath) =
      ∫ ω, F (hW.unitPath √1 ω) ∂P := by
    rw [integral_map (f := fun f => F (hV.unitPath √1 f)) hW.measurable_continuousPath.aemeasurable
      (F.continuous.measurable.comp hVm).aestronglyMeasurable]
    simp only [h4]
  rwa [h5] at h3

end HarmonicRule

end CovarianceLoss.GaussianInterval

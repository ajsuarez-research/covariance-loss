import Probability.Transport
import CovarianceLoss.TransportWeak
import CovarianceLoss.ZeroLossLaw











namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.GaussianInterval
open scoped ENNReal RealInnerProductSpace

section Transport

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

 
theorem norm_sq_sub_add_norm_sq_sub (m x y : H) :
    ‖x - m‖ ^ 2 + ‖x - y‖ ^ 2 =
      2 * ‖x - (1 / 2 : ℝ) • (m + y)‖ ^ 2 + 1 / 2 * ‖y - m‖ ^ 2 := by
  have h1 : x - y = (x - m) - (y - m) := by abel
  have h2 : x - (1 / 2 : ℝ) • (m + y) = (x - m) - (1 / 2 : ℝ) • (y - m) := by module
  rw [h1, h2, norm_sub_sq_real (x - m) (y - m), norm_sub_sq_real (x - m) ((1 / 2 : ℝ) • (y - m)),
    real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

omit [InnerProductSpace ℝ H] in
theorem edist_sq_eq_ofReal (x y : H) : edist x y ^ 2 = ENNReal.ofReal (‖x - y‖ ^ 2) := by
  exact Agreement.Probability.edist_sq_eq_ofReal x y

 
theorem edist_sq_add_edist_sq (m x y : H) :
    edist x m ^ 2 + edist x y ^ 2 =
      2 * edist x ((1 / 2 : ℝ) • (m + y)) ^ 2 + ENNReal.ofReal (1 / 2 * ‖y - m‖ ^ 2) := by
  rw [edist_sq_eq_ofReal, edist_sq_eq_ofReal, edist_sq_eq_ofReal,
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), norm_sq_sub_add_norm_sq_sub,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul two_pos.le,
    ENNReal.ofReal_ofNat]

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [InnerProductSpace ℝ H] in
 
theorem quadraticTransportSq_dirac (ν : Measure H) [IsProbabilityMeasure ν] (m : H) :
    quadraticTransportSq ν (Measure.dirac m) = ∫⁻ x, edist x m ^ 2 ∂ν := by
  refine le_antisymm ?_ ?_
  · have hm : Measurable fun x : H => (x, m) := measurable_id.prodMk measurable_const
    refine iInf_le_of_le (ν.map fun x => (x, m)) <| iInf_le_of_le
      ((Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance) <|
        iInf_le_of_le ?_ <|
        iInf_le_of_le ?_ ?_
    · rw [Measure.map_map measurable_fst hm]
      exact Measure.map_id
    · rw [Measure.map_map measurable_snd hm]
      change ν.map (fun _ => m) = _
      rw [Measure.map_const, measure_univ, one_smul]
    · rw [lintegral_map ((measurable_fst.edist measurable_snd).pow_const 2) hm]
  · refine le_iInf fun π => le_iInf fun hπ => le_iInf fun h1 => le_iInf fun h2 => ?_
    have h3 : ∀ᵐ z ∂π, z.2 = m := by
      have h4 : ∀ᵐ y ∂(π.map Prod.snd), y = m := by
        rw [h2]
        exact (ae_dirac_iff (measurableSet_singleton m)).2 rfl
      exact ae_of_ae_map measurable_snd.aemeasurable h4
    have hA : Measurable fun x : H => edist x m ^ 2 :=
      (measurable_id.edist measurable_const).pow_const 2
    rw [← h1, lintegral_map hA measurable_fst]
    exact (lintegral_congr_ae (h3.mono fun z hz => by simp only [hz])).le



theorem quadraticTransportSq_dirac_add (ν D : Measure H) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure D] (m : H) :
    quadraticTransportSq ν (Measure.dirac m) + quadraticTransportSq ν D =
      2 * quadraticTransportSq ν (D.map fun y => (1 / 2 : ℝ) • (m + y)) +
        ∫⁻ y, ENNReal.ofReal (1 / 2 * ‖y - m‖ ^ 2) ∂D := by
  have hh : Measurable fun y : H => (1 / 2 : ℝ) • (m + y) := by fun_prop
  have hB : Measurable fun y : H => ENNReal.ofReal (1 / 2 * ‖y - m‖ ^ 2) := by fun_prop
  have hA : Measurable fun x : H => edist x m ^ 2 :=
    (measurable_id.edist measurable_const).pow_const 2
  have hc : Measurable fun z : H × H => edist z.1 z.2 ^ 2 :=
    (measurable_fst.edist measurable_snd).pow_const 2
  have hc' : Measurable fun z : H × H => edist z.1 ((1 / 2 : ℝ) • (m + z.2)) ^ 2 :=
    (measurable_fst.edist (hh.comp measurable_snd)).pow_const 2
  have key (π : Measure (H × H)) (h1 : π.map Prod.fst = ν) (h2 : π.map Prod.snd = D) :
      ∫⁻ x, edist x m ^ 2 ∂ν + ∫⁻ z, edist z.1 z.2 ^ 2 ∂π =
        2 * ∫⁻ z, edist z.1 ((1 / 2 : ℝ) • (m + z.2)) ^ 2 ∂π +
          ∫⁻ y, ENNReal.ofReal (1 / 2 * ‖y - m‖ ^ 2) ∂D := by
    rw [← h1, ← h2, lintegral_map hA measurable_fst, lintegral_map hB measurable_snd,
      ← lintegral_const_mul 2 hc']
    have hA' : Measurable fun z : H × H => edist z.1 m ^ 2 := hA.comp measurable_fst
    have hc2 : Measurable fun z : H × H => 2 * edist z.1 ((1 / 2 : ℝ) • (m + z.2)) ^ 2 :=
      hc'.const_mul 2
    rw [← lintegral_add_left hA', ← lintegral_add_left hc2]
    exact lintegral_congr fun z => edist_sq_add_edist_sq m z.1 z.2
  rw [quadraticTransportSq_dirac]
  refine le_antisymm ?_ ?_
  · have h2 : 2 * quadraticTransportSq ν (D.map fun y => (1 / 2 : ℝ) • (m + y)) +
        ∫⁻ y, ENNReal.ofReal (1 / 2 * ‖y - m‖ ^ 2) ∂D =
        ⨅ (π : Measure (H × H)) (_ : IsProbabilityMeasure π) (_ : π.map Prod.fst = ν)
          (_ : π.map Prod.snd = D.map fun y => (1 / 2 : ℝ) • (m + y)),
            (2 * ∫⁻ z, edist z.1 z.2 ^ 2 ∂π + ∫⁻ y, ENNReal.ofReal (1 / 2 * ‖y - m‖ ^ 2) ∂D) := by
      simp only [quadraticTransportSq, ENNReal.mul_iInf_of_ne two_ne_zero ENNReal.ofNat_ne_top,
        ENNReal.iInf_add]
    rw [h2]
    refine le_iInf fun π => le_iInf fun hπ => le_iInf fun h3 => le_iInf fun h4 => ?_
    have hg : Measurable fun z : H × H => (z.1, (2 : ℝ) • z.2 - m) := by fun_prop
    have h5 : (π.map fun z : H × H => (z.1, (2 : ℝ) • z.2 - m)).map Prod.fst = ν := by
      rw [Measure.map_map measurable_fst hg]
      exact h3
    have h6 : (π.map fun z : H × H => (z.1, (2 : ℝ) • z.2 - m)).map Prod.snd = D := by
      have hb : Measurable fun y : H => (2 : ℝ) • y - m := by fun_prop
      have h7 : π.map (Prod.snd ∘ fun z : H × H => (z.1, (2 : ℝ) • z.2 - m)) =
          (π.map Prod.snd).map fun y => (2 : ℝ) • y - m := by
        rw [Measure.map_map hb measurable_snd]
        rfl
      rw [Measure.map_map measurable_snd hg, h7, h4, Measure.map_map hb hh]
      have h8 : ((fun y : H => (2 : ℝ) • y - m) ∘ fun y => (1 / 2 : ℝ) • (m + y)) = id := by
        funext y
        simp only [Function.comp_apply, id_eq]
        module
      rw [h8, Measure.map_id]
    have h9 := key _ h5 h6
    have h10 : ∫⁻ z, edist z.1 ((1 / 2 : ℝ) • (m + z.2)) ^ 2
        ∂(π.map fun z : H × H => (z.1, (2 : ℝ) • z.2 - m)) = ∫⁻ z, edist z.1 z.2 ^ 2 ∂π := by
      rw [lintegral_map hc' hg]
      refine lintegral_congr fun z => ?_
      have h11 : (1 / 2 : ℝ) • (m + ((2 : ℝ) • z.2 - m)) = z.2 := by module
      simp only [h11]
    rw [h10] at h9
    rw [← h9]
    exact add_le_add le_rfl (iInf_le_of_le _ <| iInf_le_of_le
      ((Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance) <|
        iInf_le_of_le h5 <| iInf_le_of_le h6 le_rfl)
  · have h2 : ∫⁻ x, edist x m ^ 2 ∂ν + quadraticTransportSq ν D =
        ⨅ (π : Measure (H × H)) (_ : IsProbabilityMeasure π) (_ : π.map Prod.fst = ν)
          (_ : π.map Prod.snd = D),
            (∫⁻ x, edist x m ^ 2 ∂ν + ∫⁻ z, edist z.1 z.2 ^ 2 ∂π) := by
      simp only [quadraticTransportSq, ENNReal.add_iInf]
    rw [h2]
    refine le_iInf fun π => le_iInf fun hπ => le_iInf fun h3 => le_iInf fun h4 => ?_
    rw [key π h3 h4]
    have hg : Measurable fun z : H × H => (z.1, (1 / 2 : ℝ) • (m + z.2)) := by fun_prop
    refine add_le_add (mul_le_mul_right ?_ 2) le_rfl
    refine iInf_le_of_le (π.map fun z => (z.1, (1 / 2 : ℝ) • (m + z.2))) <| iInf_le_of_le
      ((Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance) <|
        iInf_le_of_le ?_ <| iInf_le_of_le ?_ ?_
    · rw [Measure.map_map measurable_fst hg]
      exact h3
    · rw [Measure.map_map measurable_snd hg, ← h4, Measure.map_map hh measurable_snd]
      rfl
    · rw [lintegral_map hc hg]

theorem quadraticTransportSq_rescale_le (ν L : Measure H) {r : ℝ} (hr : r ≠ 0) (c : H) :
    quadraticTransportSq (ν.map fun u => r • (u - c)) (L.map fun u => r • (u - c)) ≤
      ENNReal.ofReal (r ^ 2) * quadraticTransportSq ν L := by
  have hg : Measurable fun u : H => r • (u - c) := by fun_prop
  have hgg : Measurable fun z : H × H => (r • (z.1 - c), r • (z.2 - c)) := by fun_prop
  have hc : Measurable fun z : H × H => edist z.1 z.2 ^ 2 :=
    (measurable_fst.edist measurable_snd).pow_const 2
  have h0 : ENNReal.ofReal (r ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have h2 : ENNReal.ofReal (r ^ 2) * quadraticTransportSq ν L =
      ⨅ (π : Measure (H × H)) (_ : IsProbabilityMeasure π) (_ : π.map Prod.fst = ν)
        (_ : π.map Prod.snd = L), ENNReal.ofReal (r ^ 2) * ∫⁻ z, edist z.1 z.2 ^ 2 ∂π := by
    simp only [quadraticTransportSq, ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  rw [h2]
  refine le_iInf fun π => le_iInf fun hπ => le_iInf fun h3 => le_iInf fun h4 => ?_
  refine iInf_le_of_le (π.map fun z => (r • (z.1 - c), r • (z.2 - c))) <| iInf_le_of_le
    ((Measure.isProbabilityMeasure_map_iff hgg.aemeasurable).2 inferInstance) <|
      iInf_le_of_le ?_ <| iInf_le_of_le ?_ ?_
  · rw [Measure.map_map measurable_fst hgg, ← h3, Measure.map_map hg measurable_fst]
    rfl
  · rw [Measure.map_map measurable_snd hgg, ← h4, Measure.map_map hg measurable_snd]
    rfl
  · rw [lintegral_map hc hgg, ← lintegral_const_mul _ hc]
    refine (lintegral_congr fun z => ?_).le
    have h5 : r • (z.1 - c) - r • (z.2 - c) = r • (z.1 - z.2) := by module
    rw [edist_sq_eq_ofReal, edist_sq_eq_ofReal, h5, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      ENNReal.ofReal_mul (sq_nonneg _)]

 
theorem quadraticTransportSq_rescale (ν L : Measure H) {r : ℝ} (hr : r ≠ 0) (c : H) :
    quadraticTransportSq (ν.map fun u => r • (u - c)) (L.map fun u => r • (u - c)) =
      ENNReal.ofReal (r ^ 2) * quadraticTransportSq ν L := by
  have hg : Measurable fun u : H => r • (u - c) := by fun_prop
  have hg' : Measurable fun u : H => r⁻¹ • (u - -(r • c)) := by fun_prop
  have h1 (μ : Measure H) : (μ.map fun u => r • (u - c)).map (fun u => r⁻¹ • (u - -(r • c))) =
      μ := by
    have h2 : (fun u : H => r⁻¹ • (u - -(r • c))) ∘ (fun u => r • (u - c)) = id := by
      funext u
      have h3 : r • (u - c) - -(r • c) = r • u := by module
      simp only [Function.comp_apply, h3, smul_smul, inv_mul_cancel₀ hr, one_smul, id_eq]
    rw [Measure.map_map hg' hg, h2, Measure.map_id]
  refine le_antisymm (quadraticTransportSq_rescale_le ν L hr c) ?_
  have h4 := quadraticTransportSq_rescale_le (ν.map fun u => r • (u - c))
    (L.map fun u => r • (u - c)) (inv_ne_zero hr) (-(r • c))
  rw [h1, h1] at h4
  refine (mul_le_mul_right h4 (ENNReal.ofReal (r ^ 2))).trans (le_of_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, mul_inv_cancel₀ hr, one_pow,
    ENNReal.ofReal_one, one_mul]

omit [InnerProductSpace ℝ H] in
theorem quadraticTransportSq_self (ν : Measure H) [IsProbabilityMeasure ν] :
    quadraticTransportSq ν ν = 0 := by
  have hm : Measurable fun x : H => (x, x) := measurable_id.prodMk measurable_id
  refine nonpos_iff_eq_zero.1 (iInf_le_of_le (ν.map fun x => (x, x)) <| iInf_le_of_le
    ((Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance) <|
      iInf_le_of_le ?_ <| iInf_le_of_le ?_ ?_)
  · rw [Measure.map_map measurable_fst hm]
    exact Measure.map_id
  · rw [Measure.map_map measurable_snd hm]
    exact Measure.map_id
  · rw [lintegral_map ((measurable_fst.edist measurable_snd).pow_const 2) hm]
    simp

omit [InnerProductSpace ℝ H] [SecondCountableTopology H] in
 
theorem eq_of_quadraticTransportSq_eq_zero {ν ν' : Measure H} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] (h : quadraticTransportSq ν ν' = 0) : ν = ν' := by
  let P : ProbabilityMeasure H := ⟨ν, inferInstance⟩
  let P' : ProbabilityMeasure H := ⟨ν', inferInstance⟩
  have h0 : Tendsto (fun _ : ℕ => quadraticTransportSq (P : Measure H) (P' : Measure H)) atTop
      (𝓝 0) := by
    change Tendsto (fun _ : ℕ => quadraticTransportSq ν ν') atTop (𝓝 0)
    rw [h]
    exact tendsto_const_nhds
  have h1 : Tendsto (fun _ : ℕ => P) atTop (𝓝 P') :=
    tendsto_weak_of_transport (Q := fun _ => P') tendsto_const_nhds h0
  have h2 : P = P' := tendsto_nhds_unique tendsto_const_nhds h1
  exact congrArg (fun p : ProbabilityMeasure H => (p : Measure H)) h2

end Transport

section Rule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}



noncomputable def midpointLaw (s : ℝ) (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q]
    (Φ : E → H) : Measure H :=
  (stickLaw s hs q).map fun p : ProbabilityMeasure E =>
    (1 / 2 : ℝ) • (∫ y, Φ y ∂q + ∫ y, Φ y ∂(p : Measure E))



theorem exists_terminal_coupling (ha : 0 < a) (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
    ∃ (Ω : Type u) (m m₀ : MeasurableSpace Ω) (μ : Measure Ω) (V : Ω → H),
      m ≤ m₀ ∧ IsProbabilityMeasure μ ∧ MemLp V 2 μ ∧
      (continuation (R.future n) x).map (R.terminalFeature Φ n x) = μ.map μ[V | m] ∧
      (∀ F : H → H, Measurable F → (stickLaw (a + n) (by positivity) (R.opinion n x)).map
        (F ∘ fun p : ProbabilityMeasure E => ∫ y, Φ y ∂(p : Measure E)) = μ.map (F ∘ V)) ∧
      ∫ ω, ‖V ω - ∫ y, Φ y ∂(R.opinion n x)‖ ^ 2 ∂μ =
        featureVariance (R.opinion n x) Φ / (a + n + 1) := by
  have hb := R.jointLaw_initial_beta ha n x
  have hiM : MemLp Φ 2 (initialMeasure (Fin n → E) E ∘ₘ R.jointLaw ha n x) := by
    rw [mixture_of_rectangles (by positivity) (rectangles_of_beta (by positivity) hb)]
    exact hi
  refine ⟨_, ⨆ k, observed (Fin n → E) E (ProbabilityMeasure E) k, _, R.jointLaw ha n x,
    fun ω => ∫ y, Φ y ∂(initialMeasure (Fin n → E) E) ω,
    iSup_le (observed (Fin n → E) E (ProbabilityMeasure E)).le, inferInstance,
    memLp_feature_mean hiM, ?_, fun F hF => R.initialFeature_map ha n x hΦ hF,
    variance_of_beta (by positivity) hb hΦ hi⟩
  simpa only [Function.id_comp] using R.terminalFeature_map ha n x hΦ hi (F := id) measurable_id




theorem quadraticTransportSq_midpointLaw_le (ha : 0 < a) (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
    quadraticTransportSq (midpointLaw (a + n) (by positivity) (R.opinion n x) Φ)
        ((continuation (R.future n) x).map (R.terminalFeature Φ n x)) ≤
      ENNReal.ofReal (featureVariance (R.opinion n x) Φ / (4 * (a + n + 1))) := by
  obtain ⟨Ω, m, m₀, μ, V, hm, hμ, hV, h1, h2, h3⟩ := exists_terminal_coupling R ha n x hΦ hi
  set c := ∫ y, Φ y ∂(R.opinion n x) with hc
  have hh : Measurable fun y : H => (1 / 2 : ℝ) • (c + y) := by fun_prop
  have h4 : midpointLaw (a + n) (by positivity) (R.opinion n x) Φ =
      μ.map fun ω => (1 / 2 : ℝ) • (c + V ω) := h2 _ hh
  have hU : MemLp μ[V | m] 2 μ := hV.condExp (by norm_num)
  have hW : MemLp (fun ω => (1 / 2 : ℝ) • (c + V ω)) 2 μ :=
    ((memLp_const c).add hV).const_smul _
  rw [h1, h4]
  refine (quadraticTransportSq_upper hW hU).trans (ENNReal.ofReal_le_ofReal ?_)
  have h5 := orthogonality_cost hm hV (U := μ[V | m]) EventuallyEq.rfl c
  have h6 (ω : Ω) : ‖(1 / 2 : ℝ) • (c + V ω) - μ[V | m] ω‖ ^ 2 =
      1 / 2 * ‖μ[V | m] ω - c‖ ^ 2 +
        (1 / 2 * ‖V ω - μ[V | m] ω‖ ^ 2 + -(1 / 4) * ‖V ω - c‖ ^ 2) := by
    have h7 := norm_sq_sub_add_norm_sq_sub c (μ[V | m] ω) (V ω)
    rw [norm_sub_rev (μ[V | m] ω) (V ω)] at h7
    rw [norm_sub_rev]
    linarith
  have i1 : Integrable (fun ω => 1 / 2 * ‖μ[V | m] ω - c‖ ^ 2) μ :=
    (hU.sub (memLp_const c)).norm.integrable_sq.const_mul _
  have i2 : Integrable (fun ω => 1 / 2 * ‖V ω - μ[V | m] ω‖ ^ 2) μ :=
    (hV.sub hU).norm.integrable_sq.const_mul _
  have i3 : Integrable (fun ω => -(1 / 4) * ‖V ω - c‖ ^ 2) μ :=
    (hV.sub (memLp_const c)).norm.integrable_sq.const_mul _
  have i4 : Integrable (fun ω => 1 / 2 * ‖V ω - μ[V | m] ω‖ ^ 2 + -(1 / 4) * ‖V ω - c‖ ^ 2) μ :=
    i2.add i3
  simp only [h6]
  rw [integral_add i1 i4, integral_add i2 i3, integral_const_mul, integral_const_mul,
    integral_const_mul, h5, h3]
  refine le_of_eq ?_
  have hp : (0 : ℝ) < a + n + 1 := by positivity
  field_simp
  ring

end Rule

end CovarianceLoss.PrintedSteps

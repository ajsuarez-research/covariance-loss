import CovarianceLoss.GaussianInterval.Quantile
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure









namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Real

 
noncomputable def lawQuantile (ν : Measure ℝ) (p : ℝ) : ℝ :=
  StatLean.HypothesisTesting.quantile (fun x => ν.real (Iic x)) p

theorem lawQuantile_eq_quantile_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    lawQuantile ν = StatLean.HypothesisTesting.quantile (cdf ν) := by
  have h : (fun x => ν.real (Iic x)) = cdf ν := by
    funext x
    exact (cdf_eq_real ν x).symm
  funext p
  rw [lawQuantile, h]

theorem lawQuantile_gaussianReal : lawQuantile (gaussianReal 0 1) = normalQuantile := by
  rw [lawQuantile_eq_quantile_cdf]
  rfl

private theorem nonempty_levelSet (ν : Measure ℝ) [IsProbabilityMeasure ν] {p : ℝ} (hp : p < 1) :
    {x : ℝ | p ≤ cdf ν x}.Nonempty := by
  obtain ⟨x, hx⟩ := ((tendsto_cdf_atTop ν).eventually_const_lt hp).exists
  exact ⟨x, hx.le⟩

private theorem bddBelow_levelSet (ν : Measure ℝ) {p : ℝ} (hp : 0 < p) :
    BddBelow {x : ℝ | p ≤ cdf ν x} := by
  obtain ⟨b, hb⟩ := eventually_atBot.mp ((tendsto_cdf_atBot ν).eventually_lt_const hp)
  refine ⟨b, fun y hy => ?_⟩
  by_contra hc
  exact absurd (hb y (not_le.mp hc).le) (not_lt.mpr hy)

private theorem lawQuantile_le_iff_of_nonempty (ν : Measure ℝ) [IsProbabilityMeasure ν] {p c : ℝ}
    (hp0 : 0 < p) (hne : {x : ℝ | p ≤ cdf ν x}.Nonempty) :
    lawQuantile ν p ≤ c ↔ p ≤ ν.real (Iic c) := by
  rw [lawQuantile_eq_quantile_cdf, ← cdf_eq_real]
  exact StatLean.HypothesisTesting.quantile_le_iff (monotone_cdf ν)
    (fun y => (cdf ν).right_continuous y) hne (bddBelow_levelSet ν hp0)

theorem lawQuantile_le_iff (ν : Measure ℝ) [IsProbabilityMeasure ν] {p c : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) : lawQuantile ν p ≤ c ↔ p ≤ ν.real (Iic c) :=
  lawQuantile_le_iff_of_nonempty ν hp0 (nonempty_levelSet ν hp1)

theorem lawQuantile_mono (ν : Measure ℝ) [IsProbabilityMeasure ν] {p q : ℝ}
    (hp0 : 0 < p) (hpq : p ≤ q) (hq1 : q < 1) : lawQuantile ν p ≤ lawQuantile ν q := by
  rw [lawQuantile_le_iff ν hp0 (hpq.trans_lt hq1)]
  exact hpq.trans ((lawQuantile_le_iff ν (hp0.trans_le hpq) hq1).mp le_rfl)

theorem measurable_real_Iic (c : ℝ) :
    Measurable fun ν : ProbabilityMeasure ℝ => (ν : Measure ℝ).real (Iic c) :=
  ((Measure.measurable_coe measurableSet_Iic).comp measurable_subtypeVal).ennreal_toReal

 
theorem measurable_lawQuantile :
    Measurable fun x : ProbabilityMeasure ℝ × ℝ => lawQuantile (x.1 : Measure ℝ) x.2 := by
  refine measurable_of_Iic fun c => ?_
  have hF : ∀ c : ℝ,
      Measurable fun x : ProbabilityMeasure ℝ × ℝ => (x.1 : Measure ℝ).real (Iic c) :=
    fun c => (measurable_real_Iic c).comp measurable_fst
  have hle : ∀ c : ℝ,
      MeasurableSet {x : ProbabilityMeasure ℝ × ℝ | x.2 ≤ (x.1 : Measure ℝ).real (Iic c)} :=
    fun c => measurableSet_le measurable_snd (hF c)
  have hneg : MeasurableSet {x : ProbabilityMeasure ℝ × ℝ | x.2 ≤ 0} :=
    measurableSet_le measurable_snd measurable_const
  have hex : MeasurableSet
      {x : ProbabilityMeasure ℝ × ℝ | ∃ n : ℕ, x.2 ≤ (x.1 : Measure ℝ).real (Iic (n : ℝ))} := by
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun n => hle n
  have hset : (fun x : ProbabilityMeasure ℝ × ℝ => lawQuantile (x.1 : Measure ℝ) x.2) ⁻¹' Iic c =
      ({x | x.2 ≤ 0} ∩ {_x | 0 ≤ c}) ∪
        (({x | x.2 ≤ 0}ᶜ ∩ {x | ∃ n : ℕ, x.2 ≤ (x.1 : Measure ℝ).real (Iic (n : ℝ))}) ∩
          {x | x.2 ≤ (x.1 : Measure ℝ).real (Iic c)}) ∪
        (({x | x.2 ≤ 0}ᶜ ∩ {x | ∃ n : ℕ, x.2 ≤ (x.1 : Measure ℝ).real (Iic (n : ℝ))}ᶜ) ∩
          {_x | 0 ≤ c}) := by
    ext ⟨ν, p⟩
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff]
    rcases le_or_gt p 0 with hp | hp
    · have hu : {x : ℝ | p ≤ (ν : Measure ℝ).real (Iic x)} = univ :=
        eq_univ_of_forall fun x => hp.trans measureReal_nonneg
      have h0 : lawQuantile (ν : Measure ℝ) p = 0 := by
        rw [lawQuantile, StatLean.HypothesisTesting.quantile, hu, Real.sInf_univ]
      simp [h0, hp]
    · by_cases hn : ∃ n : ℕ, p ≤ (ν : Measure ℝ).real (Iic (n : ℝ))
      · have hne : {x : ℝ | p ≤ cdf (ν : Measure ℝ) x}.Nonempty := by
          obtain ⟨n, hn⟩ := hn
          exact ⟨n, by rw [mem_ofPred_eq, cdf_eq_real]; exact hn⟩
        rw [lawQuantile_le_iff_of_nonempty _ hp hne]
        simp only [not_le.mpr hp, hn, false_and, not_false_eq_true, true_and, not_true_eq_false,
          false_or, or_false]
      · have he : {x : ℝ | p ≤ (ν : Measure ℝ).real (Iic x)} = ∅ := by
          refine eq_empty_of_forall_notMem fun x hx => hn ?_
          obtain ⟨n, hxn⟩ := exists_nat_ge x
          exact ⟨n, le_trans hx (measureReal_mono (Iic_subset_Iic.mpr hxn))⟩
        have h0 : lawQuantile (ν : Measure ℝ) p = 0 := by
          rw [lawQuantile, StatLean.HypothesisTesting.quantile, he, Real.sInf_empty]
        simp only [h0, not_le.mpr hp, hn, false_and, not_false_eq_true, true_and, false_or]
  rw [hset]
  exact ((hneg.inter (MeasurableSet.const _)).union ((hneg.compl.inter hex).inter (hle c))).union
    ((hneg.compl.inter hex.compl).inter (MeasurableSet.const _))

private theorem measurable_lawQuantile_coe (ν : ProbabilityMeasure ℝ) :
    Measurable fun p : ℝ => lawQuantile (ν : Measure ℝ) p := by
  have h : Measurable fun p : ℝ => (ν, p) := measurable_const.prodMk measurable_id
  exact Measurable.comp (g := fun x : ProbabilityMeasure ℝ × ℝ => lawQuantile (x.1 : Measure ℝ) x.2)
    (f := fun p : ℝ => (ν, p)) measurable_lawQuantile h

theorem measurable_lawQuantile_right (ν : Measure ℝ) [hν : IsProbabilityMeasure ν] :
    Measurable fun p : ℝ => lawQuantile ν p :=
  measurable_lawQuantile_coe ⟨ν, hν⟩

 
theorem map_lawQuantile (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (lawQuantile ν) = ν := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact StatLean.HypothesisTesting.map_quantile_uniform ν (fun x => ν.real (Iic x)) fun x => rfl

theorem lintegral_comp_lawQuantile (ν : Measure ℝ) [IsProbabilityMeasure ν] {F : ℝ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ p in Ioo (0 : ℝ) 1, F (lawQuantile ν p) = ∫⁻ x, F x ∂ν := by
  conv_rhs => rw [← map_lawQuantile ν]
  rw [lintegral_map hF (measurable_lawQuantile_right ν)]



theorem lintegral_pairing {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u in Ioo (0 : ℝ) 1, (F ((1 + u) / 2) + F ((1 - u) / 2)) =
      2 * ∫⁻ p in Ioo (0 : ℝ) 1, F p := by
  have hFu : Measurable fun u : ℝ => F ((1 + u) / 2) := hF.comp (by fun_prop)
  have hFl : Measurable fun u : ℝ => F ((1 - u) / 2) := hF.comp (by fun_prop)
  have hup : ∫⁻ p in Ioo (1 / 2 : ℝ) 1, F p =
      ENNReal.ofReal (1 / 2) * ∫⁻ u in Ioo (0 : ℝ) 1, F ((1 + u) / 2) := by
    have himg : (fun u : ℝ => (1 + u) / 2) '' Ioo (0 : ℝ) 1 = Ioo (1 / 2 : ℝ) 1 := by
      ext p
      constructor
      · rintro ⟨u, ⟨h0, h1⟩, rfl⟩
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h0, h1⟩
        exact ⟨2 * p - 1, ⟨by linarith, by linarith⟩, by ring⟩
    have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1,
        HasDerivWithinAt (fun u : ℝ => (1 + u) / 2) (1 / 2) (Ioo (0 : ℝ) 1) u := fun u _ =>
      (((hasDerivAt_id u).const_add 1).div_const 2).hasDerivWithinAt
    have hinj : InjOn (fun u : ℝ => (1 + u) / 2) (Ioo (0 : ℝ) 1) := fun a _ b _ hab => by
      have : (1 + a) / 2 = (1 + b) / 2 := hab
      linarith
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj,
      ← lintegral_const_mul _ hFu,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hlo : ∫⁻ p in Ioo (0 : ℝ) (1 / 2), F p =
      ENNReal.ofReal (1 / 2) * ∫⁻ u in Ioo (0 : ℝ) 1, F ((1 - u) / 2) := by
    have himg : (fun u : ℝ => (1 - u) / 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) (1 / 2) := by
      ext p
      constructor
      · rintro ⟨u, ⟨h0, h1⟩, rfl⟩
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h0, h1⟩
        exact ⟨1 - 2 * p, ⟨by linarith, by linarith⟩, by ring⟩
    have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1,
        HasDerivWithinAt (fun u : ℝ => (1 - u) / 2) (-1 / 2) (Ioo (0 : ℝ) 1) u := fun u _ =>
      (((hasDerivAt_id u).const_sub 1).div_const 2).hasDerivWithinAt
    have hinj : InjOn (fun u : ℝ => (1 - u) / 2) (Ioo (0 : ℝ) 1) := fun a _ b _ hab => by
      have : (1 - a) / 2 = (1 - b) / 2 := hab
      linarith
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj,
      ← lintegral_const_mul _ hFl,
      show |(-1 / 2 : ℝ)| = 1 / 2 by rw [abs_of_neg] <;> norm_num]
  have hsplit : ∫⁻ p in Ioo (0 : ℝ) 1, F p =
      (∫⁻ p in Ioo (0 : ℝ) (1 / 2), F p) + ∫⁻ p in Ioo (1 / 2 : ℝ) 1, F p := by
    have hU : Ioc (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2) 1 = Ioo 0 1 :=
      Ioc_union_Ioo_eq_Ioo (by norm_num) (by norm_num)
    have hd : Disjoint (Ioc (0 : ℝ) (1 / 2)) (Ioo (1 / 2) 1) := by
      rw [Set.disjoint_left]
      intro x hx hx'
      exact absurd hx.2 (not_le.mpr hx'.1)
    rw [← hU, lintegral_union measurableSet_Ioo hd, setLIntegral_congr Ioo_ae_eq_Ioc.symm]
  have htwo : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 1 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [lintegral_add_left hFu, hsplit, hup, hlo, mul_add, ← mul_assoc, ← mul_assoc, htwo, one_mul,
    one_mul, add_comm]



theorem ae_pairing_iff {s : Set ℝ} (hs : MeasurableSet s) :
    (∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), (1 + u) / 2 ∈ s ∧ (1 - u) / 2 ∈ s) ↔
      ∀ᵐ p ∂(volume.restrict (Ioo (0 : ℝ) 1)), p ∈ s := by
  have hF : Measurable (sᶜ.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hs.compl
  have h := lintegral_pairing hF
  have hu : Measurable fun u : ℝ => sᶜ.indicator (1 : ℝ → ℝ≥0∞) ((1 + u) / 2) :=
    hF.comp (by fun_prop)
  have hl : Measurable fun u : ℝ => sᶜ.indicator (1 : ℝ → ℝ≥0∞) ((1 - u) / 2) :=
    hF.comp (by fun_prop)
  have h1 : (∀ᵐ p ∂(volume.restrict (Ioo (0 : ℝ) 1)), p ∈ s) ↔
      ∫⁻ p in Ioo (0 : ℝ) 1, sᶜ.indicator (1 : ℝ → ℝ≥0∞) p = 0 := by
    rw [lintegral_eq_zero_iff hF]
    refine eventually_congr (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ s <;> simp [hp]
  have h2 : (∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), (1 + u) / 2 ∈ s ∧ (1 - u) / 2 ∈ s) ↔
      ∫⁻ u in Ioo (0 : ℝ) 1, (sᶜ.indicator (1 : ℝ → ℝ≥0∞) ((1 + u) / 2) +
        sᶜ.indicator (1 : ℝ → ℝ≥0∞) ((1 - u) / 2)) = 0 := by
    rw [lintegral_eq_zero_iff (f := fun u : ℝ => sᶜ.indicator (1 : ℝ → ℝ≥0∞) ((1 + u) / 2) +
      sᶜ.indicator (1 : ℝ → ℝ≥0∞) ((1 - u) / 2)) (hu.add hl)]
    refine eventually_congr (Eventually.of_forall fun u => ?_)
    by_cases hp : (1 + u) / 2 ∈ s <;> by_cases hq : (1 - u) / 2 ∈ s <;> simp [hp, hq]
  rw [h1, h2, h]
  simp

 
noncomputable def lawMidpoint (ν : Measure ℝ) (u : ℝ) : ℝ :=
  (lawQuantile ν ((1 + u) / 2) + lawQuantile ν ((1 - u) / 2)) / 2

 
noncomputable def lawHalfWidth (ν : Measure ℝ) (u : ℝ) : ℝ :=
  (lawQuantile ν ((1 + u) / 2) - lawQuantile ν ((1 - u) / 2)) / 2

theorem lawHalfWidth_nonneg (ν : Measure ℝ) [IsProbabilityMeasure ν] {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) : 0 ≤ lawHalfWidth ν u := by
  have h := lawQuantile_mono ν (p := (1 - u) / 2) (q := (1 + u) / 2)
    (by linarith [hu.2]) (by linarith [hu.1]) (by linarith [hu.2])
  rw [lawHalfWidth]
  linarith

theorem lawMidpoint_add_lawHalfWidth (ν : Measure ℝ) (u : ℝ) :
    lawMidpoint ν u + lawHalfWidth ν u = lawQuantile ν ((1 + u) / 2) := by
  rw [lawMidpoint, lawHalfWidth]
  ring

theorem lawMidpoint_sub_lawHalfWidth (ν : Measure ℝ) (u : ℝ) :
    lawMidpoint ν u - lawHalfWidth ν u = lawQuantile ν ((1 - u) / 2) := by
  rw [lawMidpoint, lawHalfWidth]
  ring

theorem measurable_lawMidpoint :
    Measurable fun x : ProbabilityMeasure ℝ × ℝ => lawMidpoint (x.1 : Measure ℝ) x.2 := by
  have h1 : Measurable fun x : ProbabilityMeasure ℝ × ℝ => (x.1, (1 + x.2) / 2) :=
    measurable_fst.prodMk (by fun_prop)
  have h2 : Measurable fun x : ProbabilityMeasure ℝ × ℝ => (x.1, (1 - x.2) / 2) :=
    measurable_fst.prodMk (by fun_prop)
  exact ((measurable_lawQuantile.comp h1).add (measurable_lawQuantile.comp h2)).div_const 2

theorem measurable_lawHalfWidth :
    Measurable fun x : ProbabilityMeasure ℝ × ℝ => lawHalfWidth (x.1 : Measure ℝ) x.2 := by
  have h1 : Measurable fun x : ProbabilityMeasure ℝ × ℝ => (x.1, (1 + x.2) / 2) :=
    measurable_fst.prodMk (by fun_prop)
  have h2 : Measurable fun x : ProbabilityMeasure ℝ × ℝ => (x.1, (1 - x.2) / 2) :=
    measurable_fst.prodMk (by fun_prop)
  exact ((measurable_lawQuantile.comp h1).sub (measurable_lawQuantile.comp h2)).div_const 2

theorem measurable_lawMidpoint_right (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Measurable fun u : ℝ => lawMidpoint ν u := by
  have h1 : Measurable fun u : ℝ => lawQuantile ν ((1 + u) / 2) :=
    (measurable_lawQuantile_right ν).comp (by fun_prop)
  have h2 : Measurable fun u : ℝ => lawQuantile ν ((1 - u) / 2) :=
    (measurable_lawQuantile_right ν).comp (by fun_prop)
  exact (h1.add h2).div_const 2

theorem measurable_lawHalfWidth_right (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Measurable fun u : ℝ => lawHalfWidth ν u := by
  have h1 : Measurable fun u : ℝ => lawQuantile ν ((1 + u) / 2) :=
    (measurable_lawQuantile_right ν).comp (by fun_prop)
  have h2 : Measurable fun u : ℝ => lawQuantile ν ((1 - u) / 2) :=
    (measurable_lawQuantile_right ν).comp (by fun_prop)
  exact (h1.sub h2).div_const 2

 
theorem lintegral_sq_lawMidpoint_add_sq_lawHalfWidth (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (lawMidpoint ν u ^ 2 + lawHalfWidth ν u ^ 2) =
      ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ν := by
  have hsq : Measurable fun x : ℝ => ENNReal.ofReal (x ^ 2) := by fun_prop
  have hG : Measurable fun p : ℝ => ENNReal.ofReal (lawQuantile ν p ^ 2) :=
    hsq.comp (measurable_lawQuantile_right ν)
  have hpt : ∀ u : ℝ, (2 : ℝ≥0∞) * ENNReal.ofReal (lawMidpoint ν u ^ 2 + lawHalfWidth ν u ^ 2) =
      ENNReal.ofReal (lawQuantile ν ((1 + u) / 2) ^ 2) +
        ENNReal.ofReal (lawQuantile ν ((1 - u) / 2) ^ 2) := by
    intro u
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
      lawMidpoint, lawHalfWidth]
    congr 1
    ring
  have hm : Measurable fun u : ℝ =>
      ENNReal.ofReal (lawMidpoint ν u ^ 2 + lawHalfWidth ν u ^ 2) :=
    (((measurable_lawMidpoint_right ν).pow_const 2).add
      ((measurable_lawHalfWidth_right ν).pow_const 2)).ennreal_ofReal
  have h := lintegral_pairing hG
  rw [← lintegral_comp_lawQuantile ν hsq]
  simp only [← hpt] at h
  rw [lintegral_const_mul _ hm] at h
  exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp h

 
theorem lintegral_sq_lawHalfWidth_le (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (lawHalfWidth ν u ^ 2) ≤
      ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ν := by
  rw [← lintegral_sq_lawMidpoint_add_sq_lawHalfWidth ν]
  exact lintegral_mono fun u =>
    ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (lawMidpoint ν u)])

end CovarianceLoss.GaussianInterval

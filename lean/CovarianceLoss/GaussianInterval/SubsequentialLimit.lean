import CovarianceLoss.GaussianInterval.LimitIdentification
import Mathlib.MeasureTheory.Measure.TightNormed











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

private theorem real_tail_le {ν : Measure ℝ} [IsProbabilityMeasure ν] {C a : ℝ} (hC0 : 0 ≤ C)
    (hC : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ν ≤ ENNReal.ofReal C) (ha : 0 < a) :
    ν.real {x | a ≤ |x|} ≤ C / a ^ 2 := by
  have ha2 : 0 < a ^ 2 := by positivity
  have hsub : {x : ℝ | a ≤ |x|} ⊆ {x | ENNReal.ofReal (a ^ 2) ≤ ENNReal.ofReal (x ^ 2)} := by
    intro x hx
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs x]
    exact pow_le_pow_left₀ ha.le hx 2
  have h := (mul_le_mul_right (measure_mono hsub) (ENNReal.ofReal (a ^ 2))).trans
    ((mul_meas_ge_le_lintegral (μ := ν) (f := fun x : ℝ => ENNReal.ofReal (x ^ 2)) (by fun_prop)
      (ENNReal.ofReal (a ^ 2))).trans hC)
  rw [← ofReal_measureReal, ← ENNReal.ofReal_mul ha2.le, ENNReal.ofReal_le_ofReal_iff hC0] at h
  rw [le_div_iff₀ ha2, mul_comm]
  exact h



theorem abs_lawQuantile_le {ν : Measure ℝ} [IsProbabilityMeasure ν] {C M p : ℝ} (hC0 : 0 ≤ C)
    (hC : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ν ≤ ENNReal.ofReal C) (hM : 0 < M)
    (hp : p ∈ Ioo (0 : ℝ) 1) (h1 : C / M ^ 2 ≤ p) (h2 : C / M ^ 2 ≤ 1 - p) :
    |lawQuantile ν p| ≤ M := by
  rw [abs_le]
  constructor
  · by_contra hq
    have hq' : lawQuantile ν p < -M := not_le.mp hq
    have hq0 : 0 < -lawQuantile ν p := by linarith
    have h3 : p ≤ ν.real (Iic (lawQuantile ν p)) := (lawQuantile_le_iff ν hp.1 hp.2).mp le_rfl
    have h4 : ν.real (Iic (lawQuantile ν p)) ≤ ν.real {x | -lawQuantile ν p ≤ |x|} := by
      refine measureReal_mono fun x hx => ?_
      have hx' : x ≤ lawQuantile ν p := hx
      have : -x ≤ |x| := neg_le_abs x
      change -lawQuantile ν p ≤ |x|
      linarith
    have h5 := real_tail_le hC0 hC hq0
    have h6 : M ^ 2 < (-lawQuantile ν p) ^ 2 := pow_lt_pow_left₀ (by linarith) hM.le (by norm_num)
    have h7 : 0 < C := by
      by_contra hc
      have hC' : C = 0 := le_antisymm (not_lt.mp hc) hC0
      rw [hC', zero_div] at h5
      linarith [hp.1]
    have h8 : C / (-lawQuantile ν p) ^ 2 < C / M ^ 2 :=
      div_lt_div_of_pos_left h7 (by positivity) h6
    linarith
  · rw [lawQuantile_le_iff ν hp.1 hp.2]
    have h3 : ν.real (Iic M)ᶜ ≤ ν.real {x | M ≤ |x|} := by
      refine measureReal_mono fun x hx => ?_
      have hx' : M < x := not_le.mp hx
      exact hx'.le.trans (le_abs_self x)
    have h4 := real_tail_le hC0 hC hM
    rw [probReal_compl_eq_one_sub measurableSet_Iic] at h3
    linarith



theorem abs_le_of_cover_zero {ν : Measure ℝ} {y u M : ℝ}
    (h1 : |lawQuantile ν ((1 + u) / 2)| ≤ M) (h2 : |lawQuantile ν ((1 - u) / 2)| ≤ M)
    (h : |y + lawMidpoint ν u - 0| ≤ lawHalfWidth ν u) : |y| ≤ M := by
  rw [abs_le] at h h1 h2
  rw [lawMidpoint, lawHalfWidth] at h
  rw [abs_le]
  constructor <;> linarith [h.1, h.2, h1.1, h1.2, h2.1, h2.2]

 
theorem continuous_wassersteinTwo_shift {K : ℝ≥0} (γ : Measure ℝ) [IsProbabilityMeasure γ] :
    Continuous fun z : ℝ × ℝ × fourthMomentBall K => wassersteinTwo
      (((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ).map fun x => (z.2.1 - z.1) + x) γ := by
  refine continuous_iff_seqContinuous.mpr fun zs z hz => ?_
  have hc : Tendsto (fun n => (zs n).2.1 - (zs n).1) atTop (𝓝 (z.2.1 - z.1)) :=
    (((continuous_fst.comp continuous_snd).sub continuous_fst).tendsto z).comp hz
  have hν : Tendsto (fun n => (zs n).2.2) atTop (𝓝 z.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto z).comp hz
  have hW := tendsto_wassersteinTwo hν
  have hd : Tendsto (fun n => ENNReal.ofReal |((zs n).2.1 - (zs n).1) - (z.2.1 - z.1)|) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun n => |((zs n).2.1 - (zs n).1) - (z.2.1 - z.1)|) atTop (𝓝 0) := by
      simpa using (hc.sub_const (z.2.1 - z.1)).abs
    simpa using ENNReal.tendsto_ofReal h1
  refine tendsto_wassersteinTwo_left ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hd.add hW) (fun _ => zero_le) fun n => ?_
  have h2 := wassersteinTwo_triangle
    ((((zs n).2.2 : ProbabilityMeasure ℝ) : Measure ℝ).map fun x => ((zs n).2.1 - (zs n).1) + x)
    ((((zs n).2.2 : ProbabilityMeasure ℝ) : Measure ℝ).map fun x => (z.2.1 - z.1) + x)
    (((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ).map fun x => (z.2.1 - z.1) + x)
  rwa [wassersteinTwo_map_const_add_const_add, wassersteinTwo_map_const_add] at h2

section Converse

variable {K : ℝ≥0} {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)] {P : ∀ n, Measure (𝒳 n)}
  [∀ n, IsProbabilityMeasure (P n)] {T Y : ∀ n, 𝒳 n → ℝ} {μ : ∀ n, 𝒳 n → fourthMomentBall K}
  {L : ℝ → ∀ n, 𝒳 n → ℝ}

 
theorem isTightMeasureSet_of_cover_zero (hY : ∀ n, Measurable (Y n)) (hμ : ∀ n, Measurable (μ n))
    (hcov : ∀ u ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal u ≤
      liminf (fun n => P n {x | |Y n x + lawMidpoint ((μ n x : ProbabilityMeasure ℝ) :
        Measure ℝ) u - 0| ≤ lawHalfWidth ((μ n x : ProbabilityMeasure ℝ) : Measure ℝ) u}) atTop) :
    IsTightMeasureSet (range fun n => (P n).map (Y n)) := by
  refine isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt
    (ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_)
  obtain ⟨δ, hδ0, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ENNReal.ofReal δ ≤ ε := by
    rcases eq_or_ne ε ∞ with rfl | hne
    · exact ⟨1 / 2, by norm_num, by norm_num, le_top⟩
    · have h0 : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hne
      refine ⟨min (1 / 2) ε.toReal, by positivity, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
      exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (ENNReal.ofReal_toReal hne).le
  set C : ℝ := 1 + K with hC
  have hC0 : 0 < C := by positivity
  set M : ℝ := √(2 * C / δ) with hM
  have hM0 : 0 < M := Real.sqrt_pos.mpr (by positivity)
  have hCM : C / M ^ 2 = δ / 2 := by
    rw [hM, Real.sq_sqrt (by positivity)]
    field_simp
  have hu : 1 - δ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  filter_upwards [eventually_ge_atTop M] with r hr
  have hmeas : ∀ n, MeasurableSet {x | |Y n x + lawMidpoint ((μ n x : ProbabilityMeasure ℝ) :
      Measure ℝ) (1 - δ) - 0| ≤
        lawHalfWidth ((μ n x : ProbabilityMeasure ℝ) : Measure ℝ) (1 - δ)} := by
    intro n
    have hp : Measurable fun x => (((μ n x : ProbabilityMeasure ℝ)), (1 - δ : ℝ)) :=
      (measurable_subtypeVal.comp (hμ n)).prodMk measurable_const
    have h1 : Measurable fun x =>
        lawMidpoint ((μ n x : ProbabilityMeasure ℝ) : Measure ℝ) (1 - δ) :=
      Measurable.comp
        (g := fun x : ProbabilityMeasure ℝ × ℝ => lawMidpoint (x.1 : Measure ℝ) x.2)
        (f := fun x => (((μ n x : ProbabilityMeasure ℝ)), (1 - δ : ℝ))) measurable_lawMidpoint hp
    have h2 : Measurable fun x =>
        lawHalfWidth ((μ n x : ProbabilityMeasure ℝ) : Measure ℝ) (1 - δ) :=
      Measurable.comp
        (g := fun x : ProbabilityMeasure ℝ × ℝ => lawHalfWidth (x.1 : Measure ℝ) x.2)
        (f := fun x => (((μ n x : ProbabilityMeasure ℝ)), (1 - δ : ℝ))) measurable_lawHalfWidth hp
    exact measurableSet_le (continuous_abs.measurable.comp (((hY n).add h1).sub_const 0)) h2
  have hsm : ∀ n x, ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂((μ n x : ProbabilityMeasure ℝ) : Measure ℝ) ≤
      ENNReal.ofReal C := by
    intro n x
    refine (lintegral_sq_le_of_mem_ball (μ n x)).trans (le_of_eq ?_)
    rw [hC, ENNReal.ofReal_add zero_le_one K.coe_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_coe_nnreal]
  have hle : ∀ n, (P n).map (Y n) {y | r < ‖y‖} ≤
      1 - P n {x | |Y n x + lawMidpoint ((μ n x : ProbabilityMeasure ℝ) :
        Measure ℝ) (1 - δ) - 0| ≤
          lawHalfWidth ((μ n x : ProbabilityMeasure ℝ) : Measure ℝ) (1 - δ)} := by
    intro n
    rw [Measure.map_apply (hY n) (measurableSet_lt measurable_const measurable_norm),
      ← prob_compl_eq_one_sub (hmeas n)]
    refine measure_mono fun x hx hx' => ?_
    have hx1 : r < |Y n x| := hx
    have hq1 := abs_lawQuantile_le (p := (1 + (1 - δ)) / 2) hC0.le (hsm n x) hM0
      ⟨by linarith, by linarith⟩ (by rw [hCM]; linarith) (by rw [hCM]; linarith)
    have hq2 := abs_lawQuantile_le (p := (1 - (1 - δ)) / 2) hC0.le (hsm n x) hM0
      ⟨by linarith, by linarith⟩ (by rw [hCM]; linarith) (by rw [hCM]; linarith)
    linarith [abs_le_of_cover_zero hq1 hq2 hx']
  calc limsup (fun n => (P n).map (Y n) {y | r < ‖y‖}) atTop
      ≤ limsup (fun n => 1 - P n {x | |Y n x + lawMidpoint ((μ n x : ProbabilityMeasure ℝ) :
        Measure ℝ) (1 - δ) - 0| ≤
          lawHalfWidth ((μ n x : ProbabilityMeasure ℝ) : Measure ℝ) (1 - δ)}) atTop :=
        limsup_le_limsup (Eventually.of_forall hle)
    _ = 1 - liminf (fun n => P n {x | |Y n x + lawMidpoint ((μ n x : ProbabilityMeasure ℝ) :
        Measure ℝ) (1 - δ) - 0| ≤
          lawHalfWidth ((μ n x : ProbabilityMeasure ℝ) : Measure ℝ) (1 - δ)}) atTop :=
        ENNReal.limsup_const_sub _ _ ENNReal.one_ne_top
    _ ≤ 1 - ENNReal.ofReal (1 - δ) := tsub_le_tsub_left (hcov _ hu) 1
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hu.1.le]
        congr 1
        ring
    _ ≤ ε := hδε







theorem tendsto_wassersteinTwo_of_coverage (hT : ∀ n, Measurable (T n))
    (hY : ∀ n, Measurable (Y n)) (hμ : ∀ n, Measurable (μ n)) (hL : ∀ h n, Measurable (L h n))
    (hL0 : ∀ n x, L 0 n x = 1)
    (hCLT : Tendsto (fun n => ((P n).map (T n)).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 1).toProbabilityMeasure))
    (hmass : ∀ h, ∀ᶠ n in atTop, ∫⁻ x, ENNReal.ofReal (L h n x) ∂(P n) ≤ 1)
    (hLAN : ∀ h ε : ℝ, 0 < ε →
      Tendsto (fun n => P n {x | L h n x + ε ≤ Real.exp (h * T n x - h ^ 2 / 2)}) atTop (𝓝 0))
    (hmean : ∀ n, ∀ᵐ x ∂(P n), ∫ y, y ∂((μ n x : ProbabilityMeasure ℝ) : Measure ℝ) = 0)
    (hcov : ∀ h, ∀ u ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal u ≤
      liminf (fun n => ∫⁻ x in {x | |Y n x + lawMidpoint ((μ n x : ProbabilityMeasure ℝ) :
        Measure ℝ) u - h| ≤ lawHalfWidth ((μ n x : ProbabilityMeasure ℝ) : Measure ℝ) u},
        ENNReal.ofReal (L h n x) ∂(P n)) atTop)
    (hwidth : ∀ ε : ℝ≥0, 0 < ε → Tendsto (fun n => P n {x |
      1 + (ε : ℝ≥0∞) ≤ halfWidthSq ((μ n x : ProbabilityMeasure ℝ) : Measure ℝ)}) atTop (𝓝 0))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun n => P n {x | ε ≤ wassersteinTwo
      (((μ n x : ProbabilityMeasure ℝ) : Measure ℝ).map fun y => (Y n x - T n x) + y)
      (gaussianReal 0 1)}) atTop (𝓝 0) := by
  have hX : ∀ n, Measurable fun x => (T n x, Y n x, μ n x) := fun n =>
    (hT n).prodMk ((hY n).prodMk (hμ n))
  have hYt : IsTightMeasureSet (range fun n => (P n).map (Y n)) := by
    refine isTightMeasureSet_of_cover_zero hY hμ fun u hu => ?_
    have h := hcov 0 u hu
    simpa only [hL0, ENNReal.ofReal_one, setLIntegral_one] using h
  have hTt : IsTightMeasureSet (range fun n => (P n).map (T n)) := by
    have hcomp := hCLT.isCompact_insert_range
    have hc2 : IsCompact (closure (range fun n => ((P n).map (T n)).toProbabilityMeasure)) :=
      hcomp.closure_of_subset (subset_insert _ _)
    refine (isTightMeasureSet_of_isCompact_closure hc2).subset ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨((P n).map (T n)).toProbabilityMeasure, ⟨n, rfl⟩, rfl⟩
  have htight : IsTightMeasureSet
      {((m : ProbabilityMeasure (ℝ × ℝ × fourthMomentBall K)) :
        Measure (ℝ × ℝ × fourthMomentBall K)) |
        m ∈ range fun n => ((P n).map fun x => (T n x, Y n x, μ n x)).toProbabilityMeasure} := by
    refine IsTightMeasureSet.prodMk ?_ (IsTightMeasureSet.prodMk ?_ ?_)
    · refine hTt.subset ?_
      rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
      exact ⟨n, (Measure.map_map measurable_fst (hX n)).symm⟩
    · refine hYt.subset ?_
      rintro _ ⟨_, ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      refine ⟨n, ?_⟩
      simp only [Measure.coe_toProbabilityMeasure, Measure.snd, Measure.fst]
      rw [Measure.map_map measurable_snd (hX n), Measure.map_map measurable_fst
        (measurable_snd.comp (hX n))]
      rfl
    · exact IsTightMeasureSet.of_compactSpace
  have hcomp := isCompact_closure_of_isTightMeasureSet htight
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ρ, -, φ, hφ, hρ⟩ := hcomp.tendsto_subseq
    (x := fun k => ((P (ns k)).map fun x => (T (ns k) x, Y (ns k) x, μ (ns k) x)
      ).toProbabilityMeasure) fun k => subset_closure ⟨ns k, rfl⟩
  have hsub : Tendsto (fun k => ns (φ k)) atTop atTop := hns.comp hφ.tendsto_atTop
  refine ⟨φ, ?_⟩
  have hid := limit_identification (P := fun k => P (ns (φ k))) (T := fun k => T (ns (φ k)))
    (Y := fun k => Y (ns (φ k))) (μ := fun k => μ (ns (φ k))) (L := fun h k => L h (ns (φ k)))
    (fun k => hT _) (fun k => hY _) (fun k => hμ _) (fun h k => hL h _) hρ (hCLT.comp hsub)
    (fun h => hsub.eventually (hmass h)) (fun h ε hε => (hLAN h ε hε).comp hsub)
    (fun k => hmean _) (fun h u hu => (hcov h u hu).trans (hsub.liminf_le_liminf_comp))
    fun ε hε => (hwidth ε hε).comp hsub
  have hF := continuous_wassersteinTwo_shift (K := K) (gaussianReal 0 1)
  have hclosed : IsClosed {z : ℝ × ℝ × fourthMomentBall K | ε ≤ wassersteinTwo
      (((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ).map fun x => (z.2.1 - z.1) + x)
      (gaussianReal 0 1)} := isClosed_le continuous_const hF
  have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hρ hclosed
  have hzero : (ρ : Measure (ℝ × ℝ × fourthMomentBall K)) {z | ε ≤ wassersteinTwo
      (((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ).map fun x => (z.2.1 - z.1) + x)
      (gaussianReal 0 1)} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hid] with z hz hz'
    have h0 : wassersteinTwo (((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ).map
        fun x => (z.2.1 - z.1) + x) (gaussianReal 0 1) = 0 := by
      rw [hz.1, hz.2, sub_self]
      have h1 := wassersteinTwo_map_const_add_const_add (gaussianReal 0 1) 0 0
      simpa using h1
    have hz'' : ε ≤ wassersteinTwo (((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ).map
        fun x => (z.2.1 - z.1) + x) (gaussianReal 0 1) := hz'
    rw [h0] at hz''
    exact absurd hz'' (not_le.mpr hε)
  rw [hzero] at hlimsup
  refine tendsto_of_le_liminf_of_limsup_le zero_le (le_trans (le_of_eq ?_) hlimsup)
  refine congrArg (fun f : ℕ → ℝ≥0∞ => limsup f atTop) (funext fun k => ?_)
  exact (Measure.map_apply (hX _) hclosed.measurableSet).symm

end Converse

end CovarianceLoss.GaussianInterval

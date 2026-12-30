import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.CDF
import CovarianceLoss.GaussianInterval.Mass
import CovarianceLoss.SpectralCollapse.FreshTerm











namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Finset Filter CovarianceLoss.GaussianInterval
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u

section Line

 
theorem continuous_cdf_of_nullSingletonClass (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] : Continuous (cdf ν) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [(monotone_cdf ν).continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
  have h1 := (cdf ν).measure_singleton x
  rw [measure_cdf, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero, sub_nonpos] at h1
  exact le_antisymm ((monotone_cdf ν).leftLim_le le_rfl) h1




theorem tendstoUniformly_cdf {νs : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    [NullSingletonClass (ν : Measure ℝ)] (h : Tendsto νs atTop (𝓝 ν)) :
    TendstoUniformly (fun n => cdf (νs n : Measure ℝ)) (cdf (ν : Measure ℝ)) atTop := by
  set F := cdf (ν : Measure ℝ) with hF
  have hcont : Continuous F := continuous_cdf_of_nullSingletonClass _
  have hpt (x : ℝ) : Tendsto (fun n => cdf (νs n : Measure ℝ) x) atTop (𝓝 (F x)) := by
    have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h
      (E := Set.Iic x) (by rw [frontier_Iic, measure_singleton])
    have h2 := (ENNReal.tendsto_toReal (measure_ne_top (ν : Measure ℝ) (Set.Iic x))).comp h1
    simpa only [hF, cdf_eq_real, measureReal_def, Function.comp_def] using h2
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (3 / ε)
  have hK0 : (0 : ℝ) < K := (by positivity : (0 : ℝ) < 3 / ε).trans hK
  have hKε : 3 / (K : ℝ) < ε := by
    rw [div_lt_iff₀ hK0]
    rw [div_lt_iff₀ hε] at hK
    linarith
  have hgrid (i : ℕ) : ∃ x, 0 < i → i < K → F x = i / K := by
    by_cases hi : 0 < i ∧ i < K
    · have h1 : (0 : ℝ) < i / K := div_pos (by exact_mod_cast hi.1) hK0
      have h2 : (i : ℝ) / K < 1 := (div_lt_one hK0).2 (by exact_mod_cast hi.2)
      obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hcont
        (((tendsto_cdf_atBot _).eventually (ge_mem_nhds h1)).exists)
        (((tendsto_cdf_atTop _).eventually (le_mem_nhds h2)).exists)
      exact ⟨x, fun _ _ => hx⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose g hg using hgrid
  have hfin : ∀ᶠ n in atTop, ∀ i ∈ range K, |cdf (νs n : Measure ℝ) (g i) - F (g i)| < 1 / K := by
    rw [eventually_all_finset]
    intro i _
    have h1 := Metric.tendsto_nhds.1 (hpt (g i)) (1 / K) (by positivity)
    simpa only [Real.dist_eq] using h1
  filter_upwards [hfin] with n hn x
  set G := cdf (νs n : Measure ℝ) with hG
  set j := ⌊(K : ℝ) * F x⌋₊ with hj
  have hFx0 : 0 ≤ F x := cdf_nonneg _ x
  have hj1 : (j : ℝ) / K ≤ F x := by
    rw [div_le_iff₀ hK0, mul_comm]
    exact Nat.floor_le (by positivity)
  have hj2 : F x < ((j : ℝ) + 1) / K := by
    rw [lt_div_iff₀ hK0, mul_comm]
    exact Nat.lt_floor_add_one _
  have hstep (i : ℕ) : ((i : ℝ) + 1) / K = i / K + 1 / K := add_div _ _ _
  have hupper : G x ≤ F x + 2 / K := by
    have h2K : (2 : ℝ) / K = 1 / K + 1 / K := by ring
    by_cases hjK : j + 1 < K
    · have h1 := hg (j + 1) (Nat.succ_pos j) hjK
      push_cast at h1
      have h2 : x ≤ g (j + 1) := by
        by_contra hcon
        have h3 := monotone_cdf (ν : Measure ℝ) (not_le.1 hcon).le
        rw [← hF, h1] at h3
        linarith
      have h3 := monotone_cdf (νs n : Measure ℝ) h2
      have h4 := (abs_lt.1 (hn (j + 1) (mem_range.2 hjK))).2
      rw [h1] at h4
      rw [hstep] at h4
      rw [h2K]
      linarith
    · have h1 : (1 : ℝ) ≤ ((j : ℝ) + 1) / K := by
        rw [le_div_iff₀ hK0, one_mul]
        exact_mod_cast not_lt.1 hjK
      have h2 := cdf_le_one (νs n : Measure ℝ) x
      rw [hstep] at h1
      rw [h2K]
      have : (0 : ℝ) < 1 / K := by positivity
      linarith
  have hlower : F x - 3 / K < G x := by
    have h3K : (3 : ℝ) / K = 1 / K + 1 / K + 1 / K := by ring
    have hG0 : 0 ≤ G x := cdf_nonneg _ x
    have hpos : (0 : ℝ) < 1 / K := by positivity
    rw [hstep] at hj2
    by_cases hj3 : 2 ≤ j
    · obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hjK : (j : ℝ) ≤ K := by
        have h1 := hj1.trans (cdf_le_one (ν : Measure ℝ) x)
        rwa [div_le_one hK0] at h1
      have hiK : i < K := by
        have : j ≤ K := by exact_mod_cast hjK
        omega
      have h1 := hg i (by omega) hiK
      have h2 : (j : ℝ) / K = i / K + 1 / K := by rw [hi, ← hstep, Nat.cast_add_one]
      have h3 : g i ≤ x := by
        by_contra hcon
        have h4 := monotone_cdf (ν : Measure ℝ) (not_le.1 hcon).le
        rw [← hF, h1] at h4
        linarith
      have h4 := monotone_cdf (νs n : Measure ℝ) h3
      have h5 := (abs_lt.1 (hn i (mem_range.2 hiK))).1
      rw [h1] at h5
      rw [h3K]
      linarith
    · have h1 : (j : ℝ) ≤ 1 := by exact_mod_cast (by omega : j ≤ 1)
      have h2 : (j : ℝ) / K ≤ 1 / K := div_le_div_of_nonneg_right h1 hK0.le
      rw [h3K]
      linarith
  rw [Real.dist_eq, abs_lt]
  have h2K : (2 : ℝ) / K ≤ 3 / K := div_le_div_of_nonneg_right (by norm_num) hK0.le
  constructor <;> linarith



theorem measureReal_Icc_le_add (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : Continuous (cdf ν)) {δ : ℝ} (h : ∀ x, |cdf μ x - cdf ν x| ≤ δ) {a b : ℝ} (hab : a ≤ b) :
    μ.real (Set.Icc a b) ≤ ν.real (Set.Icc a b) + 2 * δ := by
  have hIoc (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {s : ℝ} (hs : s ≤ b) :
      ρ.real (Set.Ioc s b) = cdf ρ b - cdf ρ s := by
    have hset : Set.Ioc s b = Set.Iic b \ Set.Iic s := by
      ext y
      simp [and_comm]
    rw [cdf_eq_real, cdf_eq_real, hset,
      measureReal_sdiff (Set.Iic_subset_Iic.2 hs) measurableSet_Iic]
  have h1 : ∀ᶠ s in 𝓝[<] a, μ.real (Set.Icc a b) ≤ cdf ν b - cdf ν s + 2 * δ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs : s < a := hs
    have h2 : μ.real (Set.Icc a b) ≤ μ.real (Set.Ioc s b) :=
      measureReal_mono fun y hy => ⟨hs.trans_le hy.1, hy.2⟩
    rw [hIoc μ (hs.le.trans hab)] at h2
    have h3 := abs_le.1 (h b)
    have h4 := abs_le.1 (h s)
    linarith [h3.2, h4.1]
  have h2 : Tendsto (fun s => cdf ν b - cdf ν s + 2 * δ) (𝓝[<] a)
      (𝓝 (cdf ν b - cdf ν a + 2 * δ)) :=
    (tendsto_const_nhds.sub ((hν.tendsto a).mono_left nhdsWithin_le_nhds)).add tendsto_const_nhds
  have h3 := ge_of_tendsto h2 h1
  rw [← hIoc ν hab] at h3
  exact h3.trans (add_le_add_left (measureReal_mono Set.Ioc_subset_Icc_self) _)

 
theorem measureReal_abs_add_le_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun X Y μ) {ρ c : ℝ} (hc : ∀ x, μ.real {ω | |x + Y ω| ≤ ρ} ≤ c) :
    μ.real {ω | |X ω + Y ω| ≤ ρ} ≤ c := by
  have hs : MeasurableSet {z : ℝ × ℝ | |z.1 + z.2| ≤ ρ} :=
    measurableSet_le (by fun_prop) measurable_const
  have h1 : μ.real {ω | |X ω + Y ω| ≤ ρ} =
      ((μ.map X).prod (μ.map Y)).real {z : ℝ × ℝ | |z.1 + z.2| ≤ ρ} := by
    rw [← (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 hind,
      map_measureReal_apply (hX.prodMk hY) hs]
    rfl
  have h2 (x : ℝ) : (μ.map Y).real {y | |x + y| ≤ ρ} ≤ c := by
    rw [map_measureReal_apply hY (measurableSet_le (by fun_prop) measurable_const)]
    exact hc x
  have h3 : (μ.map X).prod (μ.map Y) {z : ℝ × ℝ | |z.1 + z.2| ≤ ρ} ≤ ENNReal.ofReal c := by
    rw [Measure.prod_apply hs]
    calc ∫⁻ x, μ.map Y (Prod.mk x ⁻¹' {z : ℝ × ℝ | |z.1 + z.2| ≤ ρ}) ∂(μ.map X)
        ≤ ∫⁻ _, ENNReal.ofReal c ∂(μ.map X) := by
          refine lintegral_mono fun x => ?_
          rw [← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal (h2 x)
      _ = ENNReal.ofReal c := by rw [lintegral_const, measure_univ, mul_one]
  have hc0 : 0 ≤ c := measureReal_nonneg.trans (hc 0)
  rw [h1, measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hc0 h3

end Line

namespace GainRecursion

variable {E : Type u} [MeasurableSpace E] [Fintype E] [MeasurableSingletonClass E]
  {P : Measure E} [IsProbabilityMeasure P] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] (R : GainRecursion P H) (A : H →L[ℝ] H) {L r : ℝ}




theorem eventually_measureReal_abs_past_add_fresh_le (hL : 1 ≤ L) (t : H)
    (hv : 0 < R.limitVar A L t) {ρ : ℝ} (hρ : 0 ≤ ρ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (Measure.infinitePi fun _ : ℕ => P).real
      {ω | |⟪t, R.pastTerm A ⌊(n : ℝ) / L⌋₊ n ω⟫ + ⟪t, R.freshTerm A ⌊(n : ℝ) / L⌋₊ n ω⟫| ≤ ρ} ≤
        2 * stdCDF (ρ / √(R.limitVar A L t)) - 1 + ε := by
  set μ := Measure.infinitePi fun _ : ℕ => P with hμ
  set v : ℝ≥0 := (R.limitVar A L t).toNNReal with hvdef
  have hv0 : v ≠ 0 := (Real.toNNReal_pos.2 hv).ne'
  have hvc : (v : ℝ) = R.limitVar A L t := Real.coe_toNNReal _ hv.le
  have hatom := nullSingletonClass_gaussianReal (μ := 0) hv0
  have : NullSingletonClass ((gaussianReal 0 v).toProbabilityMeasure : Measure ℝ) := by
    rwa [Measure.coe_toProbabilityMeasure]
  have hunif := Metric.tendstoUniformly_iff.1
    (tendstoUniformly_cdf (R.tendsto_law_inner_freshTerm A hL t)) (ε / 2) (by positivity)
  filter_upwards [hunif] with n hn
  simp only [Measure.coe_toProbabilityMeasure] at hn
  set k := ⌊(n : ℝ) / L⌋₊ with hk
  have hfresh : Measurable fun ω => ⟪t, R.freshTerm A k n ω⟫ :=
    ((innerSL ℝ t).continuous.comp_stronglyMeasurable
      (R.stronglyMeasurable_freshTerm A k n)).measurable
  have hpast : Measurable fun ω : ℕ → E => ⟪t, R.pastTerm A k n ω⟫ := by
    have h1 : Measurable fun x : Fin k → E => ⟪t, √n • windowProd A k n (R.state k x)⟫ :=
      measurable_of_countable _
    exact h1.comp (measurable_samplePrefix k)
  have hind : IndepFun (fun ω => ⟪t, R.pastTerm A k n ω⟫) (fun ω => ⟪t, R.freshTerm A k n ω⟫) μ := by
    borelize H
    have h1 := R.indepFun_freshTerm (k := k) (n := n) A
      (fun x : Fin k → E => ⟪t, √n • windowProd A k n (R.state k x)⟫)
    exact h1.comp measurable_id (innerSL ℝ t).continuous.measurable
  refine measureReal_abs_add_le_of_indepFun hpast hfresh hind fun x => ?_
  have h1 : μ.real {ω | |x + ⟪t, R.freshTerm A k n ω⟫| ≤ ρ} =
      (μ.map fun ω => ⟪t, R.freshTerm A k n ω⟫).real (Set.Icc (-x - ρ) (-x + ρ)) := by
    rw [map_measureReal_apply hfresh measurableSet_Icc]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, abs_le]
    constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
  rw [h1]
  have hprob : IsProbabilityMeasure (μ.map fun ω => ⟪t, R.freshTerm A k n ω⟫) := inferInstance
  have h2 := measureReal_Icc_le_add (μ.map fun ω => ⟪t, R.freshTerm A k n ω⟫) (gaussianReal 0 v)
    (continuous_cdf_of_nullSingletonClass _) (δ := ε / 2)
    (fun y => by
      have h3 := (hn y).le
      rwa [Real.dist_eq, abs_sub_comm] at h3) (by linarith : -x - ρ ≤ -x + ρ)
  have h3 := gaussianReal_real_Icc_le 0 (-x) hv0 hρ
  rw [hvc] at h3
  linarith

 
private theorem limsup_le_of_forall_eventually_le {f : ℕ → ℝ} (h0 : ∀ n, 0 ≤ f n) {c : ℝ}
    (h : ∀ ε > 0, ∀ᶠ n in atTop, f n ≤ c + ε) : limsup f atTop ≤ c :=
  le_of_forall_pos_le_add fun ε hε =>
    limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x := 0) h0) (h ε hε)

 
theorem limsup_measureReal_abs_past_add_fresh_le (hL : 1 ≤ L) (t : H)
    (hv : 0 < R.limitVar A L t) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    limsup (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P).real
      {ω | |⟪t, R.pastTerm A ⌊(n : ℝ) / L⌋₊ n ω⟫ + ⟪t, R.freshTerm A ⌊(n : ℝ) / L⌋₊ n ω⟫| ≤ ρ})
      atTop ≤ 2 * stdCDF (ρ / √(R.limitVar A L t)) - 1 :=
  limsup_le_of_forall_eventually_le (fun _ => measureReal_nonneg) fun _ hε =>
    R.eventually_measureReal_abs_past_add_fresh_le A hL t hv hρ hε



theorem limsup_measureReal_path_le (h : R.HasLocalGain A) (hL : 1 ≤ L) {t : H} (ht : ‖t‖ ≤ 1)
    (r : ℝ) :
    limsup (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P).real
      {ω | √n * ‖R.path n ω‖ ≤ r}) atTop ≤
    limsup (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P).real
      {ω | |⟪t, R.pastTerm A ⌊(n : ℝ) / L⌋₊ n ω⟫ + ⟪t, R.freshTerm A ⌊(n : ℝ) / L⌋₊ n ω⟫| ≤
        r + 1}) atTop := by
  set μ := Measure.infinitePi fun _ : ℕ => P with hμ
  set g : ℕ → ℝ := fun n => μ.real
    {ω | |⟪t, R.pastTerm A ⌊(n : ℝ) / L⌋₊ n ω⟫ + ⟪t, R.freshTerm A ⌊(n : ℝ) / L⌋₊ n ω⟫| ≤
      r + 1} with hg
  refine limsup_le_of_forall_eventually_le (fun _ => measureReal_nonneg) fun ε hε => ?_
  have h1 := (R.tendsto_measureReal_remainder h hL r one_pos).eventually_lt_const (half_pos hε)
  have h2 : ∀ᶠ n in atTop, g n < limsup g atTop + ε / 2 :=
    eventually_lt_of_limsup_lt (lt_add_of_pos_right _ (half_pos hε))
      (isBoundedUnder_of ⟨1, fun n => measureReal_le_one⟩)
  filter_upwards [h1, h2, eventually_ge_atTop 1] with n hn1 hn2 hn
  have hkn : ⌊(n : ℝ) / L⌋₊ ≤ n := floor_le_self hL n
  have hsub : {ω | √n * ‖R.path n ω‖ ≤ r} ⊆
      {ω | √n * ‖R.path n ω‖ ≤ r ∧ 1 ≤ ‖R.driftTerm A ⌊(n : ℝ) / L⌋₊ n ω‖ +
        ‖R.gainTerm A ⌊(n : ℝ) / L⌋₊ n ω‖} ∪
      {ω | |⟪t, R.pastTerm A ⌊(n : ℝ) / L⌋₊ n ω⟫ + ⟪t, R.freshTerm A ⌊(n : ℝ) / L⌋₊ n ω⟫| ≤
        r + 1} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    by_cases hrem : 1 ≤ ‖R.driftTerm A ⌊(n : ℝ) / L⌋₊ n ω‖ + ‖R.gainTerm A ⌊(n : ℝ) / L⌋₊ n ω‖
    · exact Or.inl ⟨hω, hrem⟩
    · refine Or.inr ?_
      rw [Set.mem_ofPred_eq, ← inner_add_right]
      have h3 : R.pastTerm A ⌊(n : ℝ) / L⌋₊ n ω + R.freshTerm A ⌊(n : ℝ) / L⌋₊ n ω =
          √n • R.path n ω - (R.driftTerm A ⌊(n : ℝ) / L⌋₊ n ω +
            R.gainTerm A ⌊(n : ℝ) / L⌋₊ n ω) := by
        rw [R.sqrt_smul_path_eq A hkn ω]
        abel
      rw [h3]
      refine (abs_real_inner_le_norm _ _).trans ?_
      refine (mul_le_of_le_one_left (norm_nonneg _) ht).trans ?_
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact hω
      · exact (norm_add_le _ _).trans (not_le.1 hrem).le
  have h3 := (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_union_le _ _)
  have h4 : g n = μ.real
    {ω | |⟪t, R.pastTerm A ⌊(n : ℝ) / L⌋₊ n ω⟫ + ⟪t, R.freshTerm A ⌊(n : ℝ) / L⌋₊ n ω⟫| ≤
      r + 1} := rfl
  linarith



theorem limsup_measureReal_path_le_stdCDF (h : R.HasLocalGain A) (hL : 1 ≤ L) {t : H}
    (ht : ‖t‖ ≤ 1) (hv : 0 < R.limitVar A L t) (hr : 0 ≤ r) :
    limsup (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P).real
      {ω | √n * ‖R.path n ω‖ ≤ r}) atTop ≤
        2 * stdCDF ((r + 1) / √(R.limitVar A L t)) - 1 :=
  (R.limsup_measureReal_path_le A h hL ht r).trans
    (R.limsup_measureReal_abs_past_add_fresh_le A hL t hv (by linarith))

end GainRecursion

end CovarianceLoss.SpectralCollapse

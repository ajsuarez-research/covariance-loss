import CovarianceLoss.ExternalLimit.RowsInMeasure
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
























namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}



theorem exists_seq_pos_tendsto_zero {f : ℕ → ℝ → ℝ}
    (hf : ∀ ε > 0, Tendsto (fun n => f n ε) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun n => f n (ε n)) atTop (𝓝 0) := by
  have h1 (j : ℕ) : ∃ N : ℕ, ∀ n ≥ N, |f n (1 / ((j : ℝ) + 1))| ≤ 1 / ((j : ℝ) + 1) := by
    have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    have h2 := (hf _ hpos).abs
    rw [abs_zero] at h2
    exact eventually_atTop.1 (h2.eventually_le_const hpos)
  choose N hN using h1
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ, g = fun n => Nat.findGreatest (fun j => N j ≤ n) n := ⟨_, rfl⟩
  have hgn (n : ℕ) : g n = Nat.findGreatest (fun j => N j ≤ n) n := by rw [hg]
  have hg1 : Tendsto g atTop atTop := by
    refine tendsto_atTop.2 fun J => ?_
    filter_upwards [eventually_ge_atTop (max J (N J))] with n hn
    rw [hgn]
    exact Nat.le_findGreatest ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
  have hg2 (n : ℕ) (hn : N 0 ≤ n) : N (g n) ≤ n := by
    rw [hgn]
    exact Nat.findGreatest_spec (P := fun j => N j ≤ n) (Nat.zero_le n) hn
  have hε : Tendsto (fun n => 1 / ((g n : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hg1
  refine ⟨fun n => 1 / ((g n : ℝ) + 1), fun n => by positivity, hε, ?_⟩
  refine squeeze_zero_norm' ?_ hε
  filter_upwards [eventually_ge_atTop (N 0)] with n hn
  rw [Real.norm_eq_abs]
  exact hN (g n) n (hg2 n hn)

section Truncation

 
noncomputable def truncPart (x : Ω → ℝ) (ε : ℝ) (ω : Ω) : ℝ :=
  if |x ω| ≤ ε then x ω else 0

 
noncomputable def tailPart (x : Ω → ℝ) (ε : ℝ) (ω : Ω) : ℝ :=
  if |x ω| ≤ ε then 0 else x ω

 
noncomputable def centredTrunc (μ : Measure Ω) (m : MeasurableSpace Ω) (x : Ω → ℝ) (ε : ℝ)
    (ω : Ω) : ℝ :=
  truncPart x ε ω - (μ[truncPart x ε | m]) ω

variable {x : Ω → ℝ} {ε : ℝ}

theorem truncPart_add_tailPart (x : Ω → ℝ) (ε : ℝ) (ω : Ω) :
    truncPart x ε ω + tailPart x ε ω = x ω := by
  unfold truncPart tailPart
  split_ifs <;> simp

theorem abs_truncPart_le (x : Ω → ℝ) (hε : 0 ≤ ε) (ω : Ω) : |truncPart x ε ω| ≤ ε := by
  unfold truncPart
  split_ifs with h
  · exact h
  · rwa [abs_zero]

theorem sq_eq_truncPart_sq_add (x : Ω → ℝ) (ε : ℝ) (ω : Ω) :
    x ω ^ 2 = truncPart x ε ω ^ 2 + tailPart x ε ω ^ 2 := by
  unfold truncPart tailPart
  split_ifs <;> simp

 
theorem abs_tailPart_le (x : Ω → ℝ) (hε : 0 < ε) (ω : Ω) :
    |tailPart x ε ω| ≤ tailPart x ε ω ^ 2 / ε := by
  unfold tailPart
  split_ifs with h
  · simp
  · rw [le_div_iff₀ hε, ← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left (not_le.1 h).le (abs_nonneg _)

theorem tailPart_sq_eq_indicator (x : Ω → ℝ) (ε : ℝ) :
    (fun ω => tailPart x ε ω ^ 2) = {ω | ε < |x ω|}.indicator fun ω => x ω ^ 2 := by
  funext ω
  unfold tailPart
  split_ifs with h
  · rw [Set.indicator_of_notMem fun h' : ε < |x ω| => absurd h (not_le.2 h')]
    exact zero_pow two_ne_zero
  · rw [Set.indicator_of_mem (show ε < |x ω| from not_le.1 h)]

theorem stronglyMeasurable_truncPart {m : MeasurableSpace Ω} (hx : StronglyMeasurable[m] x)
    (ε : ℝ) : StronglyMeasurable[m] (truncPart x ε) := by
  have h : StronglyMeasurable[m] fun ω => if |x ω| ≤ ε then x ω else 0 :=
    StronglyMeasurable.ite
      (measurableSet_le (continuous_abs.measurable.comp hx.measurable) measurable_const) hx
      stronglyMeasurable_const
  exact h

theorem stronglyMeasurable_tailPart {m : MeasurableSpace Ω} (hx : StronglyMeasurable[m] x)
    (ε : ℝ) : StronglyMeasurable[m] (tailPart x ε) := by
  have h : StronglyMeasurable[m] fun ω => if |x ω| ≤ ε then 0 else x ω :=
    StronglyMeasurable.ite
      (measurableSet_le (continuous_abs.measurable.comp hx.measurable) measurable_const)
      stronglyMeasurable_const hx
  exact h

variable [IsProbabilityMeasure μ]

theorem memLp_truncPart (hx : StronglyMeasurable x) (hε : 0 ≤ ε) {p : ℝ≥0∞} :
    MemLp (truncPart x ε) p μ :=
  MemLp.of_bound (stronglyMeasurable_truncPart hx ε).aestronglyMeasurable ε
    (.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact abs_truncPart_le x hε ω)

theorem memLp_tailPart (hx : StronglyMeasurable x) (hx2 : MemLp x 2 μ) (hε : 0 ≤ ε) :
    MemLp (tailPart x ε) 2 μ := by
  have e : tailPart x ε = x - truncPart x ε := by
    funext ω
    rw [Pi.sub_apply, ← truncPart_add_tailPart x ε ω]
    ring
  rw [e]
  exact hx2.sub (memLp_truncPart hx hε)

variable {m : MeasurableSpace Ω}

 
theorem abs_condExp_le_of_abs_le (hm : m ≤ m₀) {f : Ω → ℝ} {c : ℝ} (hf : Integrable f μ)
    (hb : ∀ᵐ ω ∂μ, |f ω| ≤ c) : ∀ᵐ ω ∂μ, |(μ[f | m]) ω| ≤ c := by
  have h1 := condExp_mono (m := m) hf (integrable_const c)
    (hb.mono fun ω h => (le_abs_self _).trans h)
  have h2 := condExp_mono (m := m) (integrable_const (-c)) hf
    (hb.mono fun ω h => (neg_le_neg h).trans (neg_abs_le _))
  rw [condExp_const hm] at h1 h2
  filter_upwards [h1, h2] with ω h3 h4
  exact abs_le.2 ⟨h4, h3⟩

theorem abs_condExp_truncPart_le (hm : m ≤ m₀) (hx : StronglyMeasurable[m₀] x) (hε : 0 ≤ ε) :
    ∀ᵐ ω ∂μ, |(μ[truncPart x ε | m]) ω| ≤ ε :=
  abs_condExp_le_of_abs_le hm ((memLp_truncPart hx hε (p := 1)).integrable le_rfl)
    (.of_forall (abs_truncPart_le x hε))

 
theorem abs_centredTrunc_le (hm : m ≤ m₀) (hx : StronglyMeasurable[m₀] x) (hε : 0 ≤ ε) :
    ∀ᵐ ω ∂μ, |centredTrunc μ m x ε ω| ≤ 2 * ε := by
  filter_upwards [abs_condExp_truncPart_le (μ := μ) hm hx hε] with ω hω
  unfold centredTrunc
  exact (abs_sub _ _).trans (by linarith [abs_truncPart_le x hε ω])

omit [IsProbabilityMeasure μ] in
theorem stronglyMeasurable_centredTrunc {m' : MeasurableSpace Ω} (hmm' : m ≤ m')
    (hx : StronglyMeasurable[m'] x) (ε : ℝ) : StronglyMeasurable[m'] (centredTrunc μ m x ε) :=
  (stronglyMeasurable_truncPart hx ε).sub (stronglyMeasurable_condExp.mono hmm')

 
theorem condExp_centredTrunc (hm : m ≤ m₀) (hx : StronglyMeasurable[m₀] x) (hε : 0 ≤ ε) :
    μ[centredTrunc μ m x ε | m] =ᵐ[μ] 0 := by
  have h1 := condExp_sub ((memLp_truncPart hx hε (p := 1) (μ := μ)).integrable le_rfl)
    (integrable_condExp (μ := μ) (m := m) (f := truncPart x ε)) m
  have h2 : μ[μ[truncPart x ε | m] | m] = μ[truncPart x ε | m] :=
    condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp integrable_condExp
  rw [h2] at h1
  have e : centredTrunc μ m x ε = truncPart x ε - μ[truncPart x ε | m] := rfl
  rw [e]
  filter_upwards [h1] with ω hω
  rw [hω, Pi.sub_apply, sub_self, Pi.zero_apply]

 
theorem condExp_truncPart_eq_neg (hx : StronglyMeasurable[m₀] x) (hx2 : MemLp x 2 μ)
    (hc : μ[x | m] =ᵐ[μ] 0) (hε : 0 ≤ ε) :
    ∀ᵐ ω ∂μ, (μ[truncPart x ε | m]) ω = -(μ[tailPart x ε | m]) ω := by
  have h2 := condExp_add ((memLp_truncPart hx hε (p := 1) (μ := μ)).integrable le_rfl)
    ((memLp_tailPart hx hx2 hε).integrable one_le_two) m
  have e : truncPart x ε + tailPart x ε = x := funext fun ω => truncPart_add_tailPart x ε ω
  rw [e] at h2
  filter_upwards [h2, hc] with ω h3 h4
  rw [h4, Pi.zero_apply, Pi.add_apply] at h3
  linarith



theorem integral_abs_sub_centredTrunc_le (hx : StronglyMeasurable[m₀] x) (hx2 : MemLp x 2 μ)
    (hc : μ[x | m] =ᵐ[μ] 0) (hε : 0 < ε) :
    ∫ ω, |x ω - centredTrunc μ m x ε ω| ∂μ ≤ 2 / ε * ∫ ω, tailPart x ε ω ^ 2 ∂μ := by
  have hzi : Integrable (tailPart x ε) μ := (memLp_tailPart hx hx2 hε.le).integrable one_le_two
  have hz2 : Integrable (fun ω => tailPart x ε ω ^ 2) μ :=
    (memLp_tailPart hx hx2 hε.le).integrable_sq
  have h5 : ∀ᵐ ω ∂μ, |x ω - centredTrunc μ m x ε ω| ≤
      |tailPart x ε ω| + |(μ[tailPart x ε | m]) ω| := by
    filter_upwards [condExp_truncPart_eq_neg (m := m) hx hx2 hc hε.le] with ω hω
    have e : x ω - centredTrunc μ m x ε ω = tailPart x ε ω + (μ[truncPart x ε | m]) ω := by
      unfold centredTrunc
      linarith [truncPart_add_tailPart x ε ω]
    rw [e, hω]
    exact (abs_add_le _ _).trans (by rw [abs_neg])
  have h6 : Integrable (fun ω => |tailPart x ε ω| + |(μ[tailPart x ε | m]) ω|) μ :=
    hzi.abs.add integrable_condExp.abs
  calc ∫ ω, |x ω - centredTrunc μ m x ε ω| ∂μ
      ≤ ∫ ω, (|tailPart x ε ω| + |(μ[tailPart x ε | m]) ω|) ∂μ :=
        integral_mono_of_nonneg (.of_forall fun ω => abs_nonneg _) h6 h5
    _ = ∫ ω, |tailPart x ε ω| ∂μ + ∫ ω, |(μ[tailPart x ε | m]) ω| ∂μ :=
        integral_add hzi.abs integrable_condExp.abs
    _ ≤ 2 * ∫ ω, |tailPart x ε ω| ∂μ := by
        linarith [integral_abs_condExp_le (μ := μ) (m := m) (tailPart x ε)]
    _ ≤ 2 * ∫ ω, tailPart x ε ω ^ 2 / ε ∂μ :=
        mul_le_mul_of_nonneg_left
          (integral_mono hzi.abs (hz2.div_const ε) fun ω => abs_tailPart_le x hε ω) zero_le_two
    _ = 2 / ε * ∫ ω, tailPart x ε ω ^ 2 ∂μ := by
        rw [integral_div]
        ring



theorem integral_abs_condExp_sq_sub_le (hm : m ≤ m₀) (hx : StronglyMeasurable[m₀] x)
    (hx2 : MemLp x 2 μ) (hc : μ[x | m] =ᵐ[μ] 0) (hε : 0 < ε) :
    ∫ ω, |(μ[fun ω => x ω ^ 2 | m]) ω - (μ[fun ω => centredTrunc μ m x ε ω ^ 2 | m]) ω| ∂μ ≤
      2 * ∫ ω, tailPart x ε ω ^ 2 ∂μ := by
  obtain ⟨T, hT⟩ : ∃ T : Ω → ℝ, T = truncPart x ε := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Ω → ℝ, Z = tailPart x ε := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : Ω → ℝ, c = centredTrunc μ m x ε := ⟨_, rfl⟩
  obtain ⟨mm, hmm⟩ : ∃ mm : Ω → ℝ, mm = μ[T | m] := ⟨_, rfl⟩
  have hTm : StronglyMeasurable[m₀] T := by
    rw [hT]
    exact stronglyMeasurable_truncPart hx ε
  have hTb (ω : Ω) : |T ω| ≤ ε := by
    rw [hT]
    exact abs_truncPart_le x hε.le ω
  have hTp {p : ℝ≥0∞} : MemLp T p μ := by
    rw [hT]
    exact memLp_truncPart hx hε.le
  have hTi : Integrable T μ := (hTp (p := 1)).integrable le_rfl
  have hZ2 : MemLp Z 2 μ := by
    rw [hZ]
    exact memLp_tailPart hx hx2 hε.le
  have hZi : Integrable Z μ := hZ2.integrable one_le_two
  have hZsq : Integrable (fun ω => Z ω ^ 2) μ := hZ2.integrable_sq
  have hmmm : StronglyMeasurable[m] mm := by
    rw [hmm]
    exact stronglyMeasurable_condExp
  have hmmi : Integrable mm μ := by
    rw [hmm]
    exact integrable_condExp
  have hmmb : ∀ᵐ ω ∂μ, |mm ω| ≤ ε := by
    rw [hmm, hT]
    exact abs_condExp_truncPart_le hm hx hε.le
  have hcT : c = T - mm := by
    rw [hcdef, hmm, hT]
    rfl
  have hcm : StronglyMeasurable[m₀] c := by
    rw [hcT]
    exact hTm.sub (hmmm.mono hm)
  have hcb : ∀ᵐ ω ∂μ, |c ω| ≤ 2 * ε := by
    rw [hcdef]
    exact abs_centredTrunc_le hm hx hε.le
  have hcp {p : ℝ≥0∞} : MemLp c p μ := MemLp.of_bound hcm.aestronglyMeasurable (2 * ε) hcb
  have hci : Integrable c μ := (hcp (p := 1)).integrable le_rfl
  have hc0 : μ[c | m] =ᵐ[μ] 0 := by
    rw [hcdef]
    exact condExp_centredTrunc hm hx hε.le
  have hTsq : Integrable (fun ω => T ω ^ 2) μ := (hTp (p := 2)).integrable_sq
  have hcsq : Integrable (fun ω => c ω ^ 2) μ := (hcp (p := 2)).integrable_sq
  have hprod : Integrable (mm * (T + c)) μ := by
    refine Integrable.mono' ((hTi.add hci).abs.const_mul ε)
      ((hmmm.mono hm).aestronglyMeasurable.mul (hTi.add hci).aestronglyMeasurable) ?_
    filter_upwards [hmmb] with ω hω
    rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hω (abs_nonneg _)
   
  have hA : μ[fun ω => x ω ^ 2 | m] =ᵐ[μ] μ[fun ω => T ω ^ 2 | m] + μ[fun ω => Z ω ^ 2 | m] := by
    have e : (fun ω => x ω ^ 2) = (fun ω => T ω ^ 2) + fun ω => Z ω ^ 2 := by
      funext ω
      rw [hT, hZ]
      exact sq_eq_truncPart_sq_add x ε ω
    rw [e]
    exact condExp_add hTsq hZsq m
   
  have hB : μ[fun ω => T ω ^ 2 | m] =ᵐ[μ] μ[fun ω => c ω ^ 2 | m] + mm * mm := by
    have e : (fun ω => T ω ^ 2) = (fun ω => c ω ^ 2) + mm * (T + c) := by
      funext ω
      rw [hcT]
      simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
      ring
    have h1 := condExp_add hcsq hprod m
    rw [← e] at h1
    have h2 := condExp_stronglyMeasurable_mul_of_bound hm hmmm (hTi.add hci) ε
      (hmmb.mono fun ω hω => by rwa [Real.norm_eq_abs])
    have h3 := condExp_add hTi hci m
    filter_upwards [h1, h2, h3, hc0] with ω h4 h5 h6 h7
    rw [h4, Pi.add_apply, Pi.add_apply, h5, Pi.mul_apply, Pi.mul_apply, h6, Pi.add_apply, h7,
      Pi.zero_apply, add_zero, hmm]
  have hmm2 : ∫ ω, mm ω * mm ω ∂μ ≤ ∫ ω, Z ω ^ 2 ∂μ := by
    have h1 : ∀ᵐ ω ∂μ, mm ω = -(μ[Z | m]) ω := by
      rw [hmm, hT, hZ]
      exact condExp_truncPart_eq_neg hx hx2 hc hε.le
    have h2 : ∀ᵐ ω ∂μ, mm ω * mm ω ≤ ε * |(μ[Z | m]) ω| := by
      filter_upwards [h1, hmmb] with ω h3 h4
      have h5 : |mm ω| = |(μ[Z | m]) ω| := by rw [h3, abs_neg]
      calc mm ω * mm ω ≤ |mm ω| * |mm ω| := by
            rw [← abs_mul]
            exact le_abs_self _
        _ ≤ ε * |(μ[Z | m]) ω| := by
            rw [← h5]
            exact mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
    have h6 : ∫ ω, |Z ω| ∂μ ≤ ∫ ω, Z ω ^ 2 / ε ∂μ :=
      integral_mono hZi.abs (hZsq.div_const ε) fun ω => by
        rw [hZ]
        exact abs_tailPart_le x hε ω
    calc ∫ ω, mm ω * mm ω ∂μ ≤ ∫ ω, ε * |(μ[Z | m]) ω| ∂μ :=
          integral_mono_of_nonneg (.of_forall fun ω => mul_self_nonneg _)
            (integrable_condExp.abs.const_mul ε) h2
      _ = ε * ∫ ω, |(μ[Z | m]) ω| ∂μ := integral_const_mul _ _
      _ ≤ ε * ∫ ω, Z ω ^ 2 / ε ∂μ :=
          mul_le_mul_of_nonneg_left ((integral_abs_condExp_le (μ := μ) (m := m) Z).trans h6)
            hε.le
      _ = ∫ ω, Z ω ^ 2 ∂μ := by
          rw [integral_div]
          field_simp
  have hmmsq : Integrable (fun ω => mm ω * mm ω) μ := by
    refine Integrable.mono' (hmmi.abs.const_mul ε)
      ((hmmm.mono hm).mul (hmmm.mono hm)).aestronglyMeasurable ?_
    filter_upwards [hmmb] with ω hω
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hω (abs_nonneg _)
  have hdiff : ∀ᵐ ω ∂μ,
      |(μ[fun ω => x ω ^ 2 | m]) ω - (μ[fun ω => c ω ^ 2 | m]) ω| ≤
        |(μ[fun ω => Z ω ^ 2 | m]) ω| + mm ω * mm ω := by
    filter_upwards [hA, hB] with ω h1 h2
    rw [h1, Pi.add_apply, h2, Pi.add_apply, Pi.mul_apply]
    have e : (μ[fun ω => c ω ^ 2 | m]) ω + mm ω * mm ω + (μ[fun ω => Z ω ^ 2 | m]) ω -
        (μ[fun ω => c ω ^ 2 | m]) ω = (μ[fun ω => Z ω ^ 2 | m]) ω + mm ω * mm ω := by ring
    rw [e]
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (mul_self_nonneg (mm ω))])
  rw [← hcdef, ← hZ]
  calc ∫ ω, |(μ[fun ω => x ω ^ 2 | m]) ω - (μ[fun ω => c ω ^ 2 | m]) ω| ∂μ
      ≤ ∫ ω, (|(μ[fun ω => Z ω ^ 2 | m]) ω| + mm ω * mm ω) ∂μ :=
        integral_mono_of_nonneg (.of_forall fun ω => abs_nonneg _)
          (integrable_condExp.abs.add hmmsq) hdiff
    _ = ∫ ω, |(μ[fun ω => Z ω ^ 2 | m]) ω| ∂μ + ∫ ω, mm ω * mm ω ∂μ :=
        integral_add integrable_condExp.abs hmmsq
    _ ≤ ∫ ω, |Z ω ^ 2| ∂μ + ∫ ω, Z ω ^ 2 ∂μ :=
        add_le_add (integral_abs_condExp_le (μ := μ) (m := m) fun ω => Z ω ^ 2) hmm2
    _ = 2 * ∫ ω, Z ω ^ 2 ∂μ := by
        simp only [abs_sq]
        ring

end Truncation

variable {ℱ : Filtration ℕ m₀} [IsProbabilityMeasure μ]





theorem tendsto_setIntegral_cexp_of_lindeberg_rows {x v : ℕ → ℕ → Ω → ℝ} {E : Set Ω} {w : ℝ}
    (hx : ∀ n, ∀ k < n, StronglyMeasurable[ℱ (k + 1)] (x n k))
    (hx2 : ∀ n, ∀ k < n, MemLp (x n k) 2 μ) (hc : ∀ n, ∀ k < n, μ[x n k | ℱ k] =ᵐ[μ] 0)
    (hv : ∀ n, ∀ k < n, μ[fun ω => x n k ω ^ 2 | ℱ k] =ᵐ[μ] v n k)
    (hL : ∀ ε > 0, Tendsto
      (fun n => ∑ k ∈ range n, ∫ ω in {ω | ε < |x n k ω|}, x n k ω ^ 2 ∂μ) atTop (𝓝 0))
    (hE : MeasurableSet[⨆ k, ℱ k] E) (hw : 0 ≤ w)
    (hlim : TendstoInMeasure (μ.restrict E) (fun n ω => ∑ k ∈ range n, v n k ω) atTop
      fun _ => w) (t : ℝ) :
    Tendsto (fun n => ∫ ω in E, Complex.exp ((t * ∑ k ∈ range n, x n k ω : ℝ) * Complex.I) ∂μ)
      atTop (𝓝 ((μ.real E : ℂ) * (Real.exp (-(t ^ 2 / 2 * w)) : ℂ))) := by
  have hxm (n k : ℕ) (hk : k < n) : StronglyMeasurable (x n k) := (hx n k hk).mono (ℱ.le _)
  obtain ⟨Lf, hLf⟩ : ∃ Lf : ℕ → ℝ → ℝ,
      Lf = fun n ε => ∑ k ∈ range n, ∫ ω, tailPart (x n k) ε ω ^ 2 ∂μ := ⟨_, rfl⟩
  have hLfn (n : ℕ) (ε : ℝ) : Lf n ε = ∑ k ∈ range n, ∫ ω, tailPart (x n k) ε ω ^ 2 ∂μ := by
    rw [hLf]
  have hLeq (n : ℕ) (ε : ℝ) :
      Lf n ε = ∑ k ∈ range n, ∫ ω in {ω | ε < |x n k ω|}, x n k ω ^ 2 ∂μ := by
    rw [hLfn]
    refine sum_congr rfl fun k hk => ?_
    rw [tailPart_sq_eq_indicator, integral_indicator]
    exact measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (hxm n k (mem_range.1 hk)).measurable)
  have hdiag (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n => Lf n ε / ε) atTop (𝓝 0) := by
    have h := (hL ε hε).div_const ε
    rw [zero_div] at h
    exact h.congr fun n => by rw [hLeq]
  obtain ⟨ε, hε0, hε, hLε⟩ := exists_seq_pos_tendsto_zero hdiag
  have hLε' : Tendsto (fun n => Lf n (ε n)) atTop (𝓝 0) := by
    have h := hε.mul hLε
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    have := (hε0 n).ne'
    field_simp
  obtain ⟨x', hx'def⟩ : ∃ x' : ℕ → ℕ → Ω → ℝ,
      x' = fun n k => centredTrunc μ (ℱ k) (x n k) (ε n) := ⟨_, rfl⟩
  have hx'nk (n k : ℕ) : x' n k = centredTrunc μ (ℱ k) (x n k) (ε n) := by rw [hx'def]
  obtain ⟨v', hv'def⟩ : ∃ v' : ℕ → ℕ → Ω → ℝ,
      v' = fun n k => μ[fun ω => x' n k ω ^ 2 | ℱ k] := ⟨_, rfl⟩
  have hv'nk (n k : ℕ) : v' n k = μ[fun ω => x' n k ω ^ 2 | ℱ k] := by rw [hv'def]
  have hx'm (n k : ℕ) (hk : k < n) : StronglyMeasurable[ℱ (k + 1)] (x' n k) := by
    rw [hx'nk]
    exact stronglyMeasurable_centredTrunc (ℱ.mono k.le_succ) (hx n k hk) _
  have hx'b (n k : ℕ) (hk : k < n) : ∀ᵐ ω ∂μ, |x' n k ω| ≤ 2 * ε n := by
    rw [hx'nk]
    exact abs_centredTrunc_le (ℱ.le k) (hxm n k hk) (hε0 n).le
  have hx'i (n k : ℕ) (hk : k < n) : Integrable (x' n k) μ :=
    (MemLp.of_bound (p := 1) ((hx'm n k hk).mono (ℱ.le _)).aestronglyMeasurable (2 * ε n)
      (hx'b n k hk)).integrable le_rfl
  have hds (n : ℕ) : ∫ ω, |∑ k ∈ range n, x n k ω - ∑ k ∈ range n, x' n k ω| ∂μ ≤
      2 * (Lf n (ε n) / ε n) := by
    have hi (k : ℕ) (hk : k ∈ range n) : Integrable (fun ω => |x n k ω - x' n k ω|) μ :=
      (((hx2 n k (mem_range.1 hk)).integrable one_le_two).sub
        (hx'i n k (mem_range.1 hk))).abs
    calc ∫ ω, |∑ k ∈ range n, x n k ω - ∑ k ∈ range n, x' n k ω| ∂μ
        ≤ ∫ ω, ∑ k ∈ range n, |x n k ω - x' n k ω| ∂μ := by
          refine integral_mono_of_nonneg (.of_forall fun ω => abs_nonneg _)
            (integrable_finsetSum _ hi) (.of_forall fun ω => ?_)
          have e : ∑ k ∈ range n, x n k ω - ∑ k ∈ range n, x' n k ω =
              ∑ k ∈ range n, (x n k ω - x' n k ω) := by rw [sum_sub_distrib]
          change |∑ k ∈ range n, x n k ω - ∑ k ∈ range n, x' n k ω| ≤
            ∑ k ∈ range n, |x n k ω - x' n k ω|
          rw [e]
          exact abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ range n, ∫ ω, |x n k ω - x' n k ω| ∂μ := integral_finsetSum _ hi
      _ ≤ ∑ k ∈ range n, 2 / ε n * ∫ ω, tailPart (x n k) (ε n) ω ^ 2 ∂μ :=
          sum_le_sum fun k hk => by
            rw [hx'nk]
            exact integral_abs_sub_centredTrunc_le (hxm n k (mem_range.1 hk))
              (hx2 n k (mem_range.1 hk)) (hc n k (mem_range.1 hk)) (hε0 n)
      _ = 2 * (Lf n (ε n) / ε n) := by
          rw [hLfn, ← mul_sum]
          ring
  have hdv (n : ℕ) : ∫ ω, |∑ k ∈ range n, v' n k ω - ∑ k ∈ range n, v n k ω| ∂μ ≤
      2 * Lf n (ε n) := by
    have hvv (k : ℕ) (hk : k ∈ range n) : (fun ω => |v' n k ω - v n k ω|) =ᵐ[μ] fun ω =>
        |(μ[fun ω => x n k ω ^ 2 | ℱ k]) ω - (μ[fun ω => x' n k ω ^ 2 | ℱ k]) ω| := by
      filter_upwards [hv n k (mem_range.1 hk)] with ω hω
      rw [hv'nk, hω, abs_sub_comm]
    have hi (k : ℕ) (hk : k ∈ range n) : Integrable (fun ω => |v' n k ω - v n k ω|) μ := by
      have h : Integrable (fun ω =>
          |(μ[fun ω => x n k ω ^ 2 | ℱ k]) ω - (μ[fun ω => x' n k ω ^ 2 | ℱ k]) ω|) μ :=
        (integrable_condExp.sub integrable_condExp).abs
      exact h.congr (hvv k hk).symm
    calc ∫ ω, |∑ k ∈ range n, v' n k ω - ∑ k ∈ range n, v n k ω| ∂μ
        ≤ ∫ ω, ∑ k ∈ range n, |v' n k ω - v n k ω| ∂μ := by
          refine integral_mono_of_nonneg (.of_forall fun ω => abs_nonneg _)
            (integrable_finsetSum _ hi) (.of_forall fun ω => ?_)
          have e : ∑ k ∈ range n, v' n k ω - ∑ k ∈ range n, v n k ω =
              ∑ k ∈ range n, (v' n k ω - v n k ω) := by rw [sum_sub_distrib]
          change |∑ k ∈ range n, v' n k ω - ∑ k ∈ range n, v n k ω| ≤
            ∑ k ∈ range n, |v' n k ω - v n k ω|
          rw [e]
          exact abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ range n, ∫ ω, |v' n k ω - v n k ω| ∂μ := integral_finsetSum _ hi
      _ ≤ ∑ k ∈ range n, 2 * ∫ ω, tailPart (x n k) (ε n) ω ^ 2 ∂μ :=
          sum_le_sum fun k hk => by
            rw [integral_congr_ae (hvv k hk), hx'nk]
            exact integral_abs_condExp_sq_sub_le (ℱ.le k) (hxm n k (mem_range.1 hk))
              (hx2 n k (mem_range.1 hk)) (hc n k (mem_range.1 hk)) (hε0 n)
      _ = 2 * Lf n (ε n) := by rw [hLfn, mul_sum]
  have hlim' : TendstoInMeasure (μ.restrict E) (fun n ω => ∑ k ∈ range n, v' n k ω) atTop
      fun _ => w := by
    have hgi (n : ℕ) :
        Integrable (fun ω => ∑ k ∈ range n, v' n k ω - ∑ k ∈ range n, v n k ω) μ := by
      have h1 : Integrable (fun ω => ∑ k ∈ range n, v' n k ω) μ :=
        integrable_finsetSum _ fun k _ => by
          rw [hv'nk]
          exact integrable_condExp
      have h2 : Integrable (fun ω => ∑ k ∈ range n, v n k ω) μ :=
        integrable_finsetSum _ fun k hk => integrable_condExp.congr (hv n k (mem_range.1 hk))
      exact h1.sub h2
    have h0 : Tendsto (fun n => ∫ ω, |∑ k ∈ range n, v' n k ω - ∑ k ∈ range n, v n k ω| ∂μ)
        atTop (𝓝 0) := by
      have h := hLε'.const_mul 2
      rw [mul_zero] at h
      exact squeeze_zero (fun n => integral_nonneg fun ω => abs_nonneg _) hdv h
    have h1 := tendstoInMeasure_add_zero hlim
      (tendstoInMeasure_restrict (tendstoInMeasure_of_tendsto_integral_abs hgi h0) E)
    exact h1.congr_left fun n => .of_forall fun ω => add_sub_cancel _ _
  have hβ2 : Tendsto (fun n => 2 * ε n) atTop (𝓝 0) := by
    have h := hε.const_mul 2
    rwa [mul_zero] at h
  have hA := tendsto_setIntegral_cexp_of_bounded_rows_of_tendstoInMeasure (μ := μ) (ℱ := ℱ)
    (x := x') (v := v') (β := fun n => 2 * ε n) hx'm
    (fun n => mul_nonneg zero_le_two (hε0 n).le) hx'b
    (fun n k hk => by
      rw [hx'nk]
      exact condExp_centredTrunc (ℱ.le k) (hxm n k hk) (hε0 n).le)
    (fun n k _ => by rw [hv'nk]) hβ2 hE hw hlim' t
  have hXm (n : ℕ) : StronglyMeasurable fun ω => ∑ k ∈ range n, x n k ω :=
    Finset.stronglyMeasurable_fun_sum _ fun k hk => hxm n k (mem_range.1 hk)
  have hX'm (n : ℕ) : StronglyMeasurable fun ω => ∑ k ∈ range n, x' n k ω :=
    Finset.stronglyMeasurable_fun_sum _ fun k hk => (hx'm n k (mem_range.1 hk)).mono (ℱ.le _)
  have hcexp {f : Ω → ℝ} (hf : StronglyMeasurable f) :
      StronglyMeasurable fun ω => Complex.exp ((t * f ω : ℝ) * Complex.I) :=
    (by fun_prop : Continuous fun s : ℝ =>
      Complex.exp ((t * s : ℝ) * Complex.I)).comp_stronglyMeasurable hf
  have hnorm (s : ℝ) : ‖Complex.exp ((t * s : ℝ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _
  have hlip (a b : ℝ) : ‖Complex.exp ((t * a : ℝ) * Complex.I) -
      Complex.exp ((t * b : ℝ) * Complex.I)‖ ≤ |t| * |a - b| := by
    rw [abs_sub_comm]
    exact norm_cexp_sub_cexp_le t a b
  have hdi (n : ℕ) :
      Integrable (fun ω => |∑ k ∈ range n, x n k ω - ∑ k ∈ range n, x' n k ω|) μ := by
    have h1 : Integrable (fun ω => ∑ k ∈ range n, x n k ω) μ :=
      integrable_finsetSum _ fun k hk => (hx2 n k (mem_range.1 hk)).integrable one_le_two
    have h2 : Integrable (fun ω => ∑ k ∈ range n, x' n k ω) μ :=
      integrable_finsetSum _ fun k hk => hx'i n k (mem_range.1 hk)
    exact (h1.sub h2).abs
  have hD : Tendsto (fun n => ∫ ω in E,
      (Complex.exp ((t * ∑ k ∈ range n, x n k ω : ℝ) * Complex.I) -
        Complex.exp ((t * ∑ k ∈ range n, x' n k ω : ℝ) * Complex.I)) ∂μ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => |t| * (2 * (Lf n (ε n) / ε n))) atTop (𝓝 0) := by
      have h := (hLε.const_mul 2).const_mul |t|
      rwa [mul_zero, mul_zero] at h
    refine squeeze_zero_norm (fun n => ?_) h1
    calc ‖∫ ω in E, (Complex.exp ((t * ∑ k ∈ range n, x n k ω : ℝ) * Complex.I) -
          Complex.exp ((t * ∑ k ∈ range n, x' n k ω : ℝ) * Complex.I)) ∂μ‖
        ≤ ∫ ω in E, ‖Complex.exp ((t * ∑ k ∈ range n, x n k ω : ℝ) * Complex.I) -
          Complex.exp ((t * ∑ k ∈ range n, x' n k ω : ℝ) * Complex.I)‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ω in E, |t| * |∑ k ∈ range n, x n k ω - ∑ k ∈ range n, x' n k ω| ∂μ :=
          integral_mono_of_nonneg (.of_forall fun ω => norm_nonneg _)
            ((hdi n).const_mul |t|).restrict (.of_forall fun ω => hlip _ _)
      _ ≤ ∫ ω, |t| * |∑ k ∈ range n, x n k ω - ∑ k ∈ range n, x' n k ω| ∂μ :=
          setIntegral_le_integral ((hdi n).const_mul |t|)
            (.of_forall fun ω => mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = |t| * ∫ ω, |∑ k ∈ range n, x n k ω - ∑ k ∈ range n, x' n k ω| ∂μ :=
          integral_const_mul _ _
      _ ≤ |t| * (2 * (Lf n (ε n) / ε n)) :=
          mul_le_mul_of_nonneg_left (hds n) (abs_nonneg t)
  have hsum := hD.add hA
  rw [zero_add] at hsum
  refine hsum.congr fun n => ?_
  rw [integral_sub
    (.of_bound (hcexp (hXm n)).aestronglyMeasurable 1 (.of_forall fun ω => (hnorm _).le))
    (.of_bound (hcexp (hX'm n)).aestronglyMeasurable 1 (.of_forall fun ω => (hnorm _).le)),
    sub_add_cancel]

end CovarianceLoss.ExternalLimit

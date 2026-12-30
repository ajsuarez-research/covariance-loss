import CovarianceLoss.GaussianInterval.ClockPath
import CovarianceLoss.GaussianInterval.StandardBrownian
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Probability.Martingale.Centering














namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal ENNReal

section Differences

variable {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℕ (m n)} {D v : ∀ n, ℕ → Ω n → ℝ}
  {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} {B : ℝ≥0 → Ω' → ℝ}
  [StandardBorelSpace Ω'] [Nonempty Ω']



def FollowsClock {Ω : Type*} (D v : ℕ → Ω → ℝ) (B : ℝ≥0 → Ω' → ℝ) (ε : ℝ) : Set (Ω × Ω') :=
  {z | ∀ k, clock v k z.1 ≤ 1 → v k z.1 ≤ ε ∧
    |∑ i ∈ range k, D i z.1 - B (clock v k z.1).toNNReal z.2| ≤ ε}

 
theorem eventually_exists_coupling_of_small_jumps
    (h : ∀ n, DifferenceRow (μ n) (ℱ n) 1 (D n) (v n))
    (hsup : ∀ ε, 0 < ε → Tendsto (fun n => μ n {ω | ∃ k, ε < |D n k ω|}) atTop (𝓝 0))
    (hB : IsNormalizedBrownian B P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ π : Measure (Ω n × Ω'), IsProbabilityMeasure π ∧ π.fst = μ n ∧ π.snd = P ∧
      π (FollowsClock (D n) (v n) B ε)ᶜ ≤ ENNReal.ofReal ε := by
  have h0 (n : ℕ) : μ n {ω | ∃ k, 1 < |D n k ω|} = 0 := by
    have h1 : ∀ᵐ ω ∂(μ n), ¬∃ k, 1 < |D n k ω| := by
      filter_upwards [ae_all_iff.2 (h n).bound] with ω h2 h3
      obtain ⟨k, hk⟩ := h3
      exact absurd (h2 k) (not_le.2 hk)
    simpa only [ae_iff, not_not] using h1
  obtain ⟨b, hb, hb0, hbp⟩ := exists_seq_tendsto_zero
    (Q := fun n e => μ n {ω | ∃ k, e < |D n k ω|} ≤ ENNReal.ofReal e)
    (fun n => (h0 n).le.trans zero_le)
    fun e he => (hsup e he).eventually (eventually_le_nhds (ENNReal.ofReal_pos.2 he))
  let δ : ℕ → ℝ := fun n => √√(b n)
  have hδp (n : ℕ) : 0 < δ n := Real.sqrt_pos.2 (Real.sqrt_pos.2 (hb n).1)
  have hδ1 (n : ℕ) : δ n ≤ 1 := Real.sqrt_le_one.2 (Real.sqrt_le_one.2 (hb n).2)
  have hδ2 (n : ℕ) : δ n ^ 2 = √(b n) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hs0 : Tendsto (fun n => √(b n)) atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp hb0
    rwa [Real.sqrt_zero] at h1
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp hs0
    rwa [Real.sqrt_zero] at h1
  have hpr (n : ℕ) : (μ n).real {ω | ∃ k, b n < |D n k ω|} ≤ b n :=
    ENNReal.toReal_le_of_le_ofReal (hb n).1.le (hbp n)
  have hβ0 : Tendsto (fun n => 3 * b n) atTop (𝓝 0) := by
    have h1 := hb0.const_mul 3
    rwa [mul_zero] at h1
  have hε2 : 0 < ε / 2 := by positivity
  have hc := eventually_exists_infinite_coupling (δ := δ) (β := fun n => 3 * b n) (T := 2)
    (fun n => (h n).stop (b n) (δ n)) (fun n => (hδp n).le)
    (fun n => ae_of_all _ fun ω k => stopRow_variance_le (hδp n).le k ω) hδ0
    (fun n k => ae_of_all _ fun ω => (clock_stopRow_le (hδp n).le k ω).trans (by
      push_cast
      linarith [hδ1 n]))
    (fun n K => ((h n).sum_integral_cube_stopRow_le (hb n).1.le (hδp n).le K).trans (by
      nlinarith [hpr n, hδ1 n, (hb n).1])) hβ0 hB hε hε2
  have l1 : Tendsto (fun n => b n + 3 * √(b n)) atTop (𝓝 0) := by
    have h1 := hb0.add (hs0.const_mul 3)
    rwa [mul_zero, add_zero] at h1
  filter_upwards [hc, l1.eventually (eventually_lt_nhds hε2),
    hδ0.eventually (eventually_lt_nhds hε)]
    with n hn a1 a2
  obtain ⟨π, hπ, hπ1, hπ2, hπ3⟩ := hn
  refine ⟨π, hπ, hπ1, hπ2, ?_⟩
  let E1 : Set (Ω n × Ω') := {z | ∃ k, ε < |∑ i ∈ range k,
    stopRow (D n) (v n) (b n) (δ n) (D n) i z.1 -
      B (clock (stopRow (D n) (v n) (b n) (δ n) (v n)) k z.1).toNNReal z.2|}
  let E2 : Set (Ω n × Ω') := {z | ∃ k, b n < |D n k z.1|}
  let E3 : Set (Ω n × Ω') := {z | ∃ k, z.1 ∈ Running (D n) (v n) (b n) 1 k ∧ δ n < v n k z.1}
  have b2 : π E2 ≤ ENNReal.ofReal (b n) := by
    refine (Measure.le_map_apply (μ := π) measurable_fst.aemeasurable
      {ω : Ω n | ∃ k, b n < |D n k ω|}).trans ?_
    change π.fst _ ≤ _
    rw [hπ1]
    exact hbp n
  have b3 : π E3 ≤ ENNReal.ofReal (3 * √(b n)) := by
    refine (Measure.le_map_apply (μ := π) measurable_fst.aemeasurable
      {ω : Ω n | ∃ k, ω ∈ Running (D n) (v n) (b n) 1 k ∧ δ n < v n k ω}).trans ?_
    change π.fst _ ≤ _
    rw [hπ1]
    refine ((h n).measure_large_variance_le (hb n).1.le (hδp n)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h1 : 0 < √(b n) := Real.sqrt_pos.2 (hb n).1
    rw [hδ2, div_le_iff₀ h1, mul_assoc, Real.mul_self_sqrt (hb n).1.le]
    linarith [hpr n]
  have hae : ∀ᵐ z ∂π, (¬∃ k, b n < |D n k z.1|) →
      (¬∃ k, z.1 ∈ Running (D n) (v n) (b n) 1 k ∧ δ n < v n k z.1) →
        ∀ k, clock (v n) k z.1 ≤ 1 → z.1 ∈ Running (D n) (v n) (b n) (δ n) k := by
    refine ae_of_ae_map (f := Prod.fst) (p := fun ω => (¬∃ k, b n < |D n k ω|) →
      (¬∃ k, ω ∈ Running (D n) (v n) (b n) 1 k ∧ δ n < v n k ω) →
        ∀ k, clock (v n) k ω ≤ 1 → ω ∈ Running (D n) (v n) (b n) (δ n) k)
          measurable_fst.aemeasurable ?_
    change ∀ᵐ ω ∂π.fst, _
    rw [hπ1]
    exact (h n).ae_running
  have hle : π (FollowsClock (D n) (v n) B ε)ᶜ ≤ π ((E1 ∪ E2) ∪ E3) := by
    refine measure_mono_ae ?_
    filter_upwards [hae] with z hz hbad
    by_contra hgood
    have hgood1 : z ∉ (E1 ∪ E2) ∪ E3 := hgood
    simp only [Set.mem_union, not_or] at hgood1
    obtain ⟨⟨c1, c2⟩, c3⟩ := hgood1
    refine hbad fun k hk => ?_
    have h1 := hz c2 c3 k hk
    refine ⟨((h1.1 k le_rfl).2).trans a2.le, not_lt.1 fun h2 => c1 ⟨k, ?_⟩⟩
    have h3 : clock (stopRow (D n) (v n) (b n) (δ n) (v n)) k z.1 = clock (v n) k z.1 :=
      sum_stopRow_of_running h1 k.le_succ
    rw [sum_stopRow_of_running h1 k.le_succ, h3]
    exact h2
  refine hle.trans ((measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans
    (add_le_add hπ3 b2)) b3).trans ?_))
  have h1 : 0 ≤ √(b n) := Real.sqrt_nonneg _
  rw [← ENNReal.ofReal_add hε2.le (hb n).1.le, ← ENNReal.ofReal_add
    (add_nonneg hε2.le (hb n).1.le) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)



def LeavesClock {Ω : Type*} (D a : ℕ → Ω → ℝ) (B : ℝ≥0 → Ω' → ℝ) (ε : ℝ) : Set (Ω × Ω') :=
  {z | ∃ t : ℝ≥0, t ≤ 1 ∧ (t : ℝ≥0∞) ≤ ⨆ k, ENNReal.ofReal (a k z.1) ∧
    ε < |clockPath D a t z.1 - B t z.2|}




theorem exists_clock_couplings
    (h : ∀ n, DifferenceRow (μ n) (ℱ n) 1 (D n) (v n))
    (hsup : ∀ ε, 0 < ε → Tendsto (fun n => μ n {ω | ∃ k, ε < |D n k ω|}) atTop (𝓝 0))
    (hB : IsNormalizedBrownian B P) :
    ∃ π : ∀ n, Measure (Ω n × Ω'),
      (∀ n, IsProbabilityMeasure (π n) ∧ (π n).fst = μ n ∧ (π n).snd = P) ∧
      (∀ ε, 0 < ε → Tendsto (fun n => π n (FollowsClock (D n) (v n) B ε)ᶜ) atTop (𝓝 0)) ∧
      ∀ ε, 0 < ε →
        Tendsto (fun n => π n (LeavesClock (D n) (clock (v n)) B ε)) atTop (𝓝 0) := by
  have := hB.isProbabilityMeasure
  obtain ⟨e, he, he0, hQ⟩ := exists_seq_tendsto_zero
    (Q := fun n e => ∃ π : Measure (Ω n × Ω'), IsProbabilityMeasure π ∧ π.fst = μ n ∧
      π.snd = P ∧ π (FollowsClock (D n) (v n) B e)ᶜ ≤ ENNReal.ofReal e)
    (fun n => ⟨(μ n).prod P, inferInstance, Measure.fst_prod, Measure.snd_prod, by
      rw [ENNReal.ofReal_one]
      exact prob_le_one⟩)
    fun ε hε => eventually_exists_coupling_of_small_jumps h hsup hB hε
  choose π hπ hπ1 hπ2 hπ3 using hQ
  have he1 : Tendsto (fun n => ENNReal.ofReal (e n)) atTop (𝓝 0) := by
    have h1 := ENNReal.tendsto_ofReal he0
    rwa [ENNReal.ofReal_zero] at h1
  refine ⟨π, fun n => ⟨hπ n, hπ1 n, hπ2 n⟩, fun ε hε => ?_, fun ε hε => ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he1
      (Eventually.of_forall fun n => zero_le) ?_
    filter_upwards [he0.eventually (eventually_lt_nhds hε)] with n hn
    have h1 : FollowsClock (D n) (v n) B (e n) ⊆ FollowsClock (D n) (v n) B ε :=
      fun z hz k hk => ⟨(hz k hk).1.trans hn.le, (hz k hk).2.trans hn.le⟩
    exact (measure_mono (Set.compl_subset_compl.2 h1)).trans (hπ3 n)
  · refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
    have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
    have hε2 : 0 < ε / 2 := by positivity
    obtain ⟨K, hK⟩ := ((tendsto_measure_modulus (P := P) hB.measurable hB.continuous 1
      hε2).eventually (eventually_le_nhds hη2)).exists
    have hK0 : (0 : ℝ) < 1 / ((K : ℝ) + 1) := by positivity
    filter_upwards [he0.eventually (eventually_lt_nhds hε2),
      he0.eventually (eventually_lt_nhds hK0), he1.eventually (eventually_le_nhds hη2)]
      with n a1 a2 a3
    let E : Set (Ω n × Ω') := {z | ∃ s ≤ 1, ∃ t ≤ 1, dist s t ≤ 1 / ((K : ℝ) + 1) ∧
      ε / 2 < |B s z.2 - B t z.2|}
    have b1 : π n E ≤ η / 2 := by
      refine (Measure.le_map_apply (μ := π n) measurable_snd.aemeasurable
        {ω : Ω' | ∃ s ≤ 1, ∃ t ≤ 1, dist s t ≤ 1 / ((K : ℝ) + 1) ∧
          ε / 2 < |B s ω - B t ω|}).trans ?_
      change (π n).snd _ ≤ _
      rw [hπ2]
      exact hK
    have hae : ∀ᵐ z ∂(π n), (∀ k, 0 ≤ v n k z.1) ∧ ((∀ k, clock (v n) k z.1 ≤ 1) →
        ∃ c, Tendsto (fun K => ∑ k ∈ range K, D n k z.1) atTop (𝓝 c)) := by
      refine ae_of_ae_map (f := Prod.fst) (p := fun ω => (∀ k, 0 ≤ v n k ω) ∧
        ((∀ k, clock (v n) k ω ≤ 1) →
          ∃ c, Tendsto (fun K => ∑ k ∈ range K, D n k ω) atTop (𝓝 c)))
            measurable_fst.aemeasurable ?_
      change ∀ᵐ ω ∂(π n).fst, _
      rw [hπ1]
      exact (h n).variance_nonneg.and (h n).ae_exists_tendsto_of_clock_le
    have hle : π n (LeavesClock (D n) (clock (v n)) B ε) ≤
        π n ((FollowsClock (D n) (v n) B (e n))ᶜ ∪ E) := by
      refine measure_mono_ae ?_
      filter_upwards [hae] with z hz hbad
      by_contra hgood
      have hgood1 : z ∉ (FollowsClock (D n) (v n) B (e n))ᶜ ∪ E := hgood
      simp only [Set.mem_union, not_or, Set.mem_compl_iff, not_not] at hgood1
      obtain ⟨c1, c2⟩ := hgood1
      obtain ⟨t, ht, hζ, hlt⟩ := hbad
      have h1 := abs_clockPath_sub_le (D := D n) (v := v n) (b := fun t => B t z.2)
        (hB.continuous z.2) hz.1 (e := 1 / ((K : ℝ) + 1)) (r := ε / 2)
        (fun k hk => ⟨(c1 k hk).1.trans a2.le, (c1 k hk).2.trans a1.le⟩)
        (fun s hs t ht hst => not_lt.1 fun h2 => c2 ⟨s, hs, t, ht, hst, h2⟩) hε2.le hz.2 ht hζ
      linarith
    refine hle.trans ((measure_union_le _ _).trans ((add_le_add ((hπ3 n).trans a3) b1).trans ?_))
    rw [ENNReal.add_halves]

end Differences

end CovarianceLoss.GaussianInterval

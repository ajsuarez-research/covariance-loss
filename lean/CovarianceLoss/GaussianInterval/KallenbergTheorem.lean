import CovarianceLoss.GaussianInterval.KallenbergClock














namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal ENNReal

section Martingale

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {M : ℕ → Ω → ℝ}

 
theorem differenceRow_of_martingale (hM : Martingale M ℱ μ) {L : ℝ}
    (hb : ∀ k, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ L) :
    DifferenceRow μ ℱ L (fun k ω => M (k + 1) ω - M k ω)
      (fun k => μ[fun ω => (M (k + 1) ω - M k ω) ^ 2 | ℱ k]) where
  adapted k := (hM.stronglyMeasurable (k + 1)).sub
    ((hM.stronglyMeasurable k).mono (ℱ.mono k.le_succ))
  adapted_variance k := stronglyMeasurable_condExp
  bound := hb
  centred k := by
    have h1 := condExp_sub (hM.integrable (k + 1)) (hM.integrable k) (ℱ k)
    have h2 := hM.condExp_ae_eq k.le_succ
    have h3 := hM.condExp_ae_eq (le_refl k)
    filter_upwards [h1, h2, h3] with ω a1 a2 a3
    change (μ[M (k + 1) - M k | ℱ k]) ω = 0
    rw [a1, Pi.sub_apply, a2, a3, sub_self]
  variance k := EventuallyEq.rfl



noncomputable def predictableVariation (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m₀) (μ : Measure Ω)
    (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ range k, (μ[fun ω => (M (i + 1) ω - M i ω) ^ 2 | ℱ i]) ω



theorem predictablePart_sq_ae_eq (hM : Martingale M ℱ μ) (h2 : ∀ k, MemLp (M k) 2 μ) :
    ∀ᵐ ω ∂μ, ∀ k, predictablePart (fun k ω => M k ω ^ 2) ℱ μ k ω =
      predictableVariation M ℱ μ k ω := by
  have h (i : ℕ) : μ[(fun ω => M (i + 1) ω ^ 2) - (fun ω => M i ω ^ 2) | ℱ i] =ᵐ[μ]
      μ[fun ω => (M (i + 1) ω - M i ω) ^ 2 | ℱ i] := by
    have a1 : Integrable (fun ω => (M (i + 1) ω - M i ω) ^ 2) μ :=
      ((h2 (i + 1)).sub (h2 i)).integrable_sq
    have a2 : Integrable (M i * (M (i + 1) - M i)) μ :=
      (h2 i).integrable_mul ((h2 (i + 1)).sub (h2 i))
    have a3 : (fun ω => M (i + 1) ω ^ 2) - (fun ω => M i ω ^ 2) =
        (fun ω => (M (i + 1) ω - M i ω) ^ 2) + (2 : ℝ) • (M i * (M (i + 1) - M i)) := by
      funext ω
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      ring
    have a4 := condExp_mul_of_stronglyMeasurable_left (hM.stronglyMeasurable i) a2
      ((hM.integrable (i + 1)).sub (hM.integrable i))
    have a5 := condExp_sub (hM.integrable (i + 1)) (hM.integrable i) (ℱ i)
    rw [a3]
    filter_upwards [condExp_add a1 (a2.smul (2 : ℝ)) (ℱ i),
      condExp_smul (2 : ℝ) (M i * (M (i + 1) - M i)) (ℱ i) (μ := μ), a4, a5,
      hM.condExp_ae_eq i.le_succ, hM.condExp_ae_eq (le_refl i)] with ω b1 b2 b3 b4 b5 b6
    rw [b1, Pi.add_apply, b2, Pi.smul_apply, b3, Pi.mul_apply, b4, Pi.sub_apply, b5, b6, sub_self,
      mul_zero, smul_zero, add_zero]
  filter_upwards [ae_all_iff.2 h] with ω hω k
  rw [predictablePart, Finset.sum_apply]
  exact sum_congr rfl fun i _ => hω i

end Martingale

section Extension

variable {Ω Ω₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₂] {P : Measure Ω} {π : Measure Ω₂}
  {B : ℝ≥0 → Ω → ℝ}

 
theorem IsNormalizedBrownian.comp_measurePreserving (hB : IsNormalizedBrownian B P) {f : Ω₂ → Ω}
    (hf : MeasurePreserving f π P) : IsNormalizedBrownian (fun t z => B t (f z)) π where
  isPreBrownian := .mk' fun I => (hB.isPreBrownian.hasLaw I).comp hf.hasLaw
  measurable t := (hB.measurable t).comp hf.measurable
  continuous z := hB.continuous (f z)
  zero z := hB.zero (f z)

 
def IsNormalizedBrownian.continuousPath (hB : IsNormalizedBrownian B P) (ω : Ω) : C(ℝ≥0, ℝ) :=
  ⟨fun t => B t ω, hB.continuous ω⟩

theorem IsNormalizedBrownian.measurable_continuousPath (hB : IsNormalizedBrownian B P) :
    Measurable hB.continuousPath :=
  ContinuousMap.measurable_iff_eval.2 fun t => hB.measurable t

 
theorem IsNormalizedBrownian.isNormalizedBrownian_continuousPath (hB : IsNormalizedBrownian B P) :
    IsNormalizedBrownian (fun (t : ℝ≥0) (f : C(ℝ≥0, ℝ)) => f t - f 0)
      (P.map hB.continuousPath) where
  isPreBrownian := .mk' fun I => by
    have hm : Measurable fun f : C(ℝ≥0, ℝ) => I.restrict fun t => f t - f 0 :=
      Measurable.of_eval fun t =>
        (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
    refine ⟨hm.aemeasurable, ?_⟩
    rw [Measure.map_map hm hB.measurable_continuousPath, ← (hB.isPreBrownian.hasLaw I).map_eq]
    congr 1
    funext ω
    ext t
    change B t ω - B 0 ω = B t ω
    rw [hB.zero, sub_zero]
  measurable t := (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  continuous f := f.continuous.sub continuous_const
  zero f := sub_self _

 
theorem exists_isNormalizedBrownian_continuousMap :
    ∃ W : Measure C(ℝ≥0, ℝ), IsNormalizedBrownian (fun t f => f t - f 0) W := by
  obtain ⟨C, hC, -⟩ := exists_isNormalizedBrownian isBrownianReal_brownian
  exact ⟨_, hC.isNormalizedBrownian_continuousPath⟩

end Extension

section Published

variable {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℕ (m n)} {M : ∀ n, ℕ → Ω n → ℝ}






theorem kallenberg_predictable_clock {Ω' : Type*} [MeasurableSpace Ω'] [StandardBorelSpace Ω']
    [Nonempty Ω'] {P : Measure Ω'} {B : ℝ≥0 → Ω' → ℝ} (hB : IsNormalizedBrownian B P)
    (hM : ∀ n, Martingale (M n) (ℱ n) (μ n)) (h0 : ∀ n, M n 0 =ᵐ[μ n] 0)
    (hb : ∀ n k, ∀ᵐ ω ∂(μ n), |M n (k + 1) ω - M n k ω| ≤ 1)
    (hsup : ∀ ε, 0 < ε →
      Tendsto (fun n => μ n {ω | ∃ k, ε < |M n (k + 1) ω - M n k ω|}) atTop (𝓝 0)) :
    ∃ π : ∀ n, Measure (Ω n × Ω'),
      (∀ n, MeasurePreserving Prod.fst (π n) (μ n) ∧ MeasurePreserving Prod.snd (π n) P) ∧
      (∀ ε, 0 < ε → Tendsto (fun n => π n {z | ∃ k,
        predictableVariation (M n) (ℱ n) (μ n) k z.1 ≤ 1 ∧
          ε < |M n k z.1 - B (predictableVariation (M n) (ℱ n) (μ n) k z.1).toNNReal z.2|})
            atTop (𝓝 0)) ∧
      ∀ ε, 0 < ε → Tendsto (fun n => π n {z | ∃ t : ℝ≥0, t ≤ 1 ∧
        (t : ℝ≥0∞) ≤ ⨆ k, ENNReal.ofReal (predictableVariation (M n) (ℱ n) (μ n) k z.1) ∧
          ε < |clockPath (fun k ω => M n (k + 1) ω - M n k ω)
            (predictableVariation (M n) (ℱ n) (μ n)) t z.1 - B t z.2|}) atTop (𝓝 0) := by
  obtain ⟨π, hπ, hπ1, hπ2⟩ := exists_clock_couplings
    (fun n => differenceRow_of_martingale (hM n) (hb n)) hsup hB
  have hae (n : ℕ) : ∀ᵐ z ∂(π n), M n 0 z.1 = 0 := by
    refine ae_of_ae_map (f := Prod.fst) (p := fun ω => M n 0 ω = 0) measurable_fst.aemeasurable ?_
    change ∀ᵐ ω ∂(π n).fst, _
    rw [(hπ n).2.1]
    exact h0 n
  refine ⟨π, fun n => ⟨⟨measurable_fst, (hπ n).2.1⟩, ⟨measurable_snd, (hπ n).2.2⟩⟩,
    fun ε hε => ?_, hπ2⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hπ1 ε hε)
    (fun n => zero_le) fun n => measure_mono_ae ?_
  filter_upwards [hae n] with z hz hbad hgood
  obtain ⟨k, hk, hlt⟩ := hbad
  have h1 := (hgood k hk).2
  rw [sum_range_sub (fun i => M n i z.1), hz, sub_zero] at h1
  exact absurd h1 (not_le.2 hlt)






theorem kallenberg_theorem_22_17_ii
    (hM : ∀ n, Martingale (M n) (ℱ n) (μ n)) (h0 : ∀ n, M n 0 =ᵐ[μ n] 0)
    (hb : ∀ n k, ∀ᵐ ω ∂(μ n), |M n (k + 1) ω - M n k ω| ≤ 1)
    (hsup : ∀ ε, 0 < ε →
      Tendsto (fun n => μ n {ω | ∃ k, ε < |M n (k + 1) ω - M n k ω|}) atTop (𝓝 0)) :
    ∃ (π : ∀ n, Measure (Ω n × C(ℝ≥0, ℝ))) (B : ∀ n, ℝ≥0 → Ω n × C(ℝ≥0, ℝ) → ℝ),
      (∀ n, MeasurePreserving Prod.fst (π n) (μ n)) ∧
      (∀ n, IsNormalizedBrownian (B n) (π n)) ∧
      ∀ ε, 0 < ε → Tendsto (fun n => π n {z | ∃ t : ℝ≥0, t ≤ 1 ∧
        (t : ℝ≥0∞) ≤ ⨆ k, ENNReal.ofReal (predictableVariation (M n) (ℱ n) (μ n) k z.1) ∧
          ε < |clockPath (fun k ω => M n (k + 1) ω - M n k ω)
            (predictableVariation (M n) (ℱ n) (μ n)) t z.1 - B n t z|}) atTop (𝓝 0) := by
  obtain ⟨W, hW⟩ := exists_isNormalizedBrownian_continuousMap
  obtain ⟨π, hπ, -, h1⟩ := kallenberg_predictable_clock hW hM h0 hb hsup
  exact ⟨π, fun _ t z => z.2 t - z.2 0, fun n => (hπ n).1,
    fun n => hW.comp_measurePreserving (hπ n).2, h1⟩

end Published

end CovarianceLoss.GaussianInterval

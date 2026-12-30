import CovarianceLoss.Interior.HybridLaw
import CovarianceLoss.Intervention.LocalConvergence
















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

universe u



theorem map_samplePrefix_absolutelyContinuous {E : Type u} [MeasurableSpace E] {a : ℝ}
    (R : HarmonicRule E a) {Q₀ : Measure E} [IsProbabilityMeasure Q₀]
    (hR : ∀ (n : ℕ) (x : Fin n → E), R.opinion n x ≪ Q₀) (n : ℕ) (x : Fin n → E) (k : ℕ) :
    (continuation (R.future n) x).map (samplePrefix k) ≪ Measure.pi fun _ : Fin k => Q₀ := by
  set μ := continuation (R.future n) x with hμ
  induction k with
  | zero =>
    refine Measure.AbsolutelyContinuous.mk fun S _ h0 => ?_
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact measure_empty
    · rw [Subsingleton.eq_univ_of_nonempty hS, measure_univ] at h0
      exact absurd h0 one_ne_zero
  | succ k ih =>
    have h1 := (continuation_draw (R.future n) x k).map_eq
    have h2 : μ.map (withStart x k) = (μ.map (samplePrefix k)).map (Prod.mk x) := by
      rw [Measure.map_map measurable_prodMk_left (measurable_samplePrefix k)]
      rfl
    have h3 : μ.map (fun y => (withStart x k y, y k)) ≪
        ((Measure.pi fun _ : Fin k => Q₀).map (Prod.mk x)).prod Q₀ := by
      rw [h1, h2, ← Measure.compProd_const]
      exact Measure.AbsolutelyContinuous.compProd (ih.map measurable_prodMk_left)
        (ae_of_all _ fun z => hR (n + k) _)
    have hs : Measurable fun z : ((Fin n → E) × (Fin k → E)) × E =>
        (Fin.snoc (α := fun _ => E) z.1.2 z.2 : Fin (k + 1) → E) :=
      (Interior.measurable_snoc k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have h4 := h3.map hs
    have hd : Measurable fun y : ℕ → E => (withStart x k y, y k) :=
      (measurable_withStart x k).prodMk (measurable_pi_apply k)
    have hp : Measurable fun y : ℕ → E => (samplePrefix k y, y k) :=
      (measurable_samplePrefix k).prodMk (measurable_pi_apply k)
    rw [Measure.map_map hs hd] at h4
    have h5 : ((Measure.pi fun _ : Fin k => Q₀).map (Prod.mk x)).prod Q₀ =
        ((Measure.pi fun _ : Fin k => Q₀).prod Q₀).map (Prod.map (Prod.mk x) id) := by
      rw [← Measure.map_prod_map _ _ measurable_prodMk_left measurable_id, Measure.map_id]
    rw [h5, ← map_prefix_next Q₀ k, Measure.map_map (measurable_prodMk_left.prodMap measurable_id)
      hp, Measure.map_map hs ((measurable_prodMk_left.prodMap measurable_id).comp hp)] at h4
    have h6 (y : ℕ → E) := samplePrefix_succ k y
    rw [← map_samplePrefix Q₀ (k + 1), show samplePrefix (E := E) (k + 1) = fun y =>
      Fin.snoc (α := fun _ => E) (samplePrefix k y) (y k) from funext h6]
    exact h4

variable {Q₀ : Measure ℝ} [IsProbabilityMeasure Q₀] {J : ℕ → ℕ} {a : ℝ}





theorem grid_finite_tail_hypotheses (ha : 0 < a) (hQ : volume ≪ Q₀) (hJ : Monotone J)
    (hs : Summable fun i : ℕ => (cellWidth J i * (a + i + 1) ^ 2)⁻¹) (n : ℕ) (x : Fin n → ℝ) :
    let 𝒜 := dyadicGrid hQ hJ
    let μ := continuation ((𝒜.rule ha).future n) x
    (∀ C : Set ℝ, IsCompact C → ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ k, ∫⁻ ω, ∫⁻ y in C,
        ENNReal.ofReal (𝒜.pathDensity a n x k ω y ^ 2) ∂Q₀ ∂μ ≤ M) ∧
      ∀ k, μ.map (samplePrefix k) ≪ Measure.pi fun _ : Fin k => Q₀ := by
  intro 𝒜 μ
  constructor
  · intro C hC
    obtain ⟨r, hr⟩ := hC.isBounded.subset_closedBall 0
    have h1 : C ⊆ Set.Icc (-|r|) |r| := by
      refine hr.trans ?_
      rw [Real.closedBall_eq_Icc, zero_sub, zero_add]
      exact Set.Icc_subset_Icc (neg_le_neg (le_abs_self r)) (le_abs_self r)
    obtain ⟨⟨M, hM, h2⟩, -⟩ := grid_local_l2_convergence ha hQ hJ (abs_nonneg r) hs n x
    exact ⟨M, hM, fun k => (lintegral_mono fun ω => lintegral_mono_set h1).trans (h2 k)⟩
  · refine map_samplePrefix_absolutelyContinuous (𝒜.rule ha) (fun m z => ?_) n x
    rw [𝒜.opinion_eq_withDensity ha]
    exact withDensity_absolutelyContinuous _ _

end CovarianceLoss.Intervention

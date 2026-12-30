import CovarianceLoss.GaussianInterval.TerminalLawConvergence
import CovarianceLoss.GaussianInterval.PooledMinimax











namespace CovarianceLoss.GaussianInterval.HarmonicRule

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.PrintedSteps
open scoped ENNReal NNReal

universe u v

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

section Convergence

variable [Fintype E] {R : ℕ → HarmonicRule E a} {S : HarmonicRule E a}

omit [Fintype E] [StandardBorelSpace E] [Nonempty E] in
 
theorem TendsRows.splice [MeasurableSingletonClass E] (h : TendsRows R S) (N : ℕ) {u : ℝ}
    (ha : 0 ≤ a) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    TendsRows (fun j => PrintedSteps.splice (R j) N ha h0 h1)
      (PrintedSteps.splice S N ha h0 h1) := by
  have hq (n : ℕ) : ∀ (x : Fin n → E) (e : E),
      Tendsto (fun j => ((PrintedSteps.splice (R j) N ha h0 h1).opinion n x).real {e}) atTop
        (𝓝 (((PrintedSteps.splice S N ha h0 h1).opinion n x).real {e})) := by
    induction n with
    | zero =>
      intro x e
      simp only [splice_opinion_of_le _ N ha h0 h1 (Nat.zero_le N)]
      exact h.1 0 x e
    | succ n ih =>
      intro x e
      rcases lt_or_ge n N with hn | hn
      · simp only [splice_opinion_of_le _ N ha h0 h1 hn]
        exact h.1 (n + 1) x e
      · have h2 (T : HarmonicRule E a) :
            ((PrintedSteps.splice T N ha h0 h1).opinion (n + 1) x).real {e} =
              (1 - (1 - u) / (a + n + 1)) *
                  ((PrintedSteps.splice T N ha h0 h1).opinion n (Fin.init x)).real {e} +
                (1 - u) / (a + n + 1) * (Measure.dirac (x (Fin.last n)) : Measure E).real {e} := by
          have h3 := splicedOpinion_snoc T N u hn (Fin.init x) (x (Fin.last n))
          rw [Fin.snoc_init_self] at h3
          change (splicedOpinion T N u (n + 1) x).real {e} = _
          rw [h3]
          exact (convex_real (step_mem ha h0 h1 n).1 (step_mem ha h0 h1 n).2
            ((PrintedSteps.splice T N ha h0 h1).opinion n (Fin.init x)) _ _).2
        simp only [h2]
        exact ((ih _ e).const_mul _).add_const _
  refine ⟨hq, fun n z e => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · simp only [splice_smoothing_of_lt _ N ha h0 h1 hn]
    exact h.2 n z e
  · have h2 (T : HarmonicRule E a) :
        ((PrintedSteps.splice T N ha h0 h1).smoothing n z).real {e} =
          (1 - u) * (Measure.dirac z.2 : Measure E).real {e} +
            u * ((PrintedSteps.splice T N ha h0 h1).opinion n z.1).real {e} := by
      change (splicedSmoothing T N u n z).real {e} = _
      rw [show z = (z.1, z.2) from rfl, splicedSmoothing_apply T N u hn]
      exact (convex_real h0 h1 _ ((PrintedSteps.splice T N ha h0 h1).opinion n z.1) _).2
    simp only [h2]
    exact ((hq n z.1 e).const_mul _).const_add _

 
theorem TendsRows.tendsto_historyLaw (h : TendsRows R S) (n k : ℕ) (x : Fin n → E)
    (z : Fin (n + k) → E) :
    Tendsto (fun j => (historyLaw (R j) n k x).real {z}) atTop
      (𝓝 ((historyLaw S n k x).real {z})) := by
  classical
  have h1 (T : HarmonicRule E a) : (historyLaw T n k x).real {z} =
      ∫ y, (if Fin.append (withStart x k y).1 (withStart x k y).2 = z then (1 : ℝ) else 0)
        ∂(continuation (T.future n) x) := by
    have h2 : MeasurableSet (joinedHistory x k ⁻¹' {z}) :=
      measurable_joinedHistory x k (measurableSet_singleton z)
    rw [historyLaw, map_measureReal_apply (measurable_joinedHistory x k)
      (measurableSet_singleton z), ← integral_indicator_one h2]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only
    by_cases h3 : Fin.append (withStart x k y).1 (withStart x k y).2 = z
    · rw [ite_eq_left h3]
      exact Set.indicator_of_mem (show y ∈ joinedHistory x k ⁻¹' {z} from h3) _
    · rw [ite_eq_right h3]
      exact Set.indicator_of_notMem (show y ∉ joinedHistory x k ⁻¹' {z} from h3) _
  simp only [h1]
  exact h.tendsto_integral_withStart n x k
    (Ψ := fun _ w => if Fin.append w.1 w.2 = z then (1 : ℝ) else 0)
    (Ψ₀ := fun w => if Fin.append w.1 w.2 = z then (1 : ℝ) else 0) fun _ => tendsto_const_nhds

 
noncomputable def pooledMidpointLaw (T : HarmonicRule E a) (ha : 0 < a) (Φ : E → H) (n k : ℕ)
    (x : Fin n → E) : ProbabilityMeasure H :=
  ⟨midpointKernel T ha (n + k) Φ ∘ₘ historyLaw T n k x, by
    have := isMarkovKernel_midpointKernel T ha (n + k) (.of_discrete : StronglyMeasurable Φ)
    infer_instance⟩



theorem integral_pooledMidpointLaw (T : HarmonicRule E a) (ha : 0 < a) (Φ : E → H) {n k : ℕ}
    (hN : 0 < n + k) (x : Fin n → E) {g : H → ℝ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ u, ‖g u‖ ≤ C) :
    ∫ u, g u ∂(pooledMidpointLaw T ha Φ n k x : Measure H) =
      ∑ z, (historyLaw T n k x).real {z} *
        ∫ y, g ((1 / 2 : ℝ) • (∫ e, Φ e ∂((PrintedSteps.splice T (n + k) ha.le le_rfl
            zero_le_one).future (n + k) 0 (withStart z 0 y)) +
          (PrintedSteps.splice T (n + k) ha.le le_rfl zero_le_one).terminalFeature Φ (n + k) z y))
            ∂(continuation ((PrintedSteps.splice T (n + k) ha.le le_rfl zero_le_one).future
              (n + k)) z) := by
  have hΦ : StronglyMeasurable Φ := .of_discrete
  have hk := isMarkovKernel_midpointKernel T ha (n + k) hΦ
  have h1 : (pooledMidpointLaw T ha Φ n k x : Measure H) =
      midpointKernel T ha (n + k) Φ ∘ₘ historyLaw T n k x := rfl
  have hint (ρ : Measure H) [IsProbabilityMeasure ρ] : Integrable g ρ :=
    Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)
  rw [h1, Measure.comp_eq_comp_const_apply, Kernel.integral_comp (hint _), Kernel.const_apply,
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [smul_eq_mul]
  congr 1
  set C' := PrintedSteps.splice T (n + k) ha.le le_rfl zero_le_one with hC'
  have hh : Continuous fun y : H => (1 / 2 : ℝ) • (∫ e, Φ e ∂(T.opinion (n + k) z) + y) := by
    fun_prop
  have hm := (C'.stronglyMeasurable_terminalFeature hΦ (n + k) z).measurable
  have h2 (y : ℕ → E) : C'.future (n + k) 0 (withStart z 0 y) = T.opinion (n + k) z := by
    have h3 : withStart z 0 y = start z := Prod.ext rfl (funext fun i => i.elim0)
    rw [h3, C'.future_zero, splice_opinion_of_le T (n + k) ha.le le_rfl zero_le_one le_rfl]
  rw [midpointKernel_apply T ha (n + k) hΦ, midpointLaw_eq_map _ _ hΦ,
    ← splice_zero_terminal T (n + k) ha hN z hΦ .of_discrete, ← hC',
    integral_map hh.measurable.aemeasurable hg.aestronglyMeasurable]
  simp only [h2]
  exact integral_map hm.aemeasurable (hg.comp hh).aestronglyMeasurable

 
theorem TendsRows.tendsto_pooledMidpoint (h : TendsRows R S) (ha : 0 < a) (Φ : E → H) {n k : ℕ}
    (hN : 0 < n + k) (x : Fin n → E) :
    Tendsto (fun j => pooledMidpointLaw (R j) ha Φ n k x) atTop
      (𝓝 (pooledMidpointLaw S ha Φ n k x)) := by
  refine tendsto_iff_forall_lipschitz_integral_tendsto.2 fun g hgb hg => ?_
  obtain ⟨L, hL⟩ := hg
  obtain ⟨C, hC⟩ := hgb
  have hC' (u : H) : ‖g u‖ ≤ ‖g 0‖ + C := by
    have h1 := hC u 0
    rw [dist_eq_norm] at h1
    linarith [norm_sub_norm_le (g u) (g 0)]
  simp only [integral_pooledMidpointLaw _ ha Φ hN x hL.continuous hC']
  refine tendsto_finsetSum _ fun z _ => (h.tendsto_historyLaw n k x z).mul ?_
  have h2 : LipschitzWith (L * (‖(1 / 2 : ℝ)‖₊ * (1 + 1)))
      fun p : H × H => g ((1 / 2 : ℝ) • (p.1 + p.2)) :=
    hL.comp ((lipschitzWith_smul (1 / 2 : ℝ)).comp
      (LipschitzWith.prod_fst.add LipschitzWith.prod_snd))
  exact (h.splice (n + k) ha.le le_rfl zero_le_one).tendsto_integral_pair ha Φ h2 (n + k) 0 z

end Convergence

end CovarianceLoss.GaussianInterval.HarmonicRule

import CovarianceLoss.GaussianInterval.HarmonicContinuation
import CovarianceLoss.GaussianInterval.PolyaPosterior
import CovarianceLoss.GaussianInterval.RandomStart
import CovarianceLoss.Intervention.SequenceDensities



























namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

universe u

theorem measurable_prefix_apply {E : Type*} [MeasurableSpace E] (n k : ℕ) :
    Measurable fun ω : ℕ → E => (samplePrefix n ω, ω k) :=
  (measurable_samplePrefix n).prodMk (measurable_pi_apply k)

theorem measurable_prefix_fst {E : Type*} [MeasurableSpace E] (n : ℕ) :
    Measurable fun p : E × (ℕ → E) => (samplePrefix n p.2, p.1) :=
  ((measurable_samplePrefix n).comp measurable_snd).prodMk measurable_fst

section Existence

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  (P : Measure (ℕ → E)) [IsProbabilityMeasure P]

 
noncomputable def lastKernel (k : ℕ) : Kernel (History E E k) E :=
  condDistrib (fun ω : ℕ → E => ω k) (fun ω => (ω (k + 1), samplePrefix k ω)) P

instance lastKernel_markov (k : ℕ) : IsMarkovKernel (lastKernel P k) := by
  unfold lastKernel
  infer_instance

 
theorem compProd_lastKernel (k : ℕ) :
    P.map (fun ω => (ω (k + 1), samplePrefix k ω)) ⊗ₘ lastKernel P k =
      P.map fun ω => ((ω (k + 1), samplePrefix k ω), ω k) := by
  have h1 : Measurable fun ω : ℕ → E => (ω (k + 1), samplePrefix k ω) :=
    (measurable_pi_apply (k + 1)).prodMk (measurable_samplePrefix k)
  have h2 : Measurable fun ω : ℕ → E => ω k := measurable_pi_apply k
  unfold lastKernel
  exact compProd_map_condDistrib (μ := P) (X := fun ω : ℕ → E => (ω (k + 1), samplePrefix k ω))
    (Y := fun ω : ℕ → E => ω k) h1.aemeasurable h2.aemeasurable

 
noncomputable def lastLaw : Measure (E × (ℕ → E)) :=
  (P.map fun ω => ω 0) ⊗ₘ continuationKernel (lastKernel P)

instance lastLaw_finite : IsFiniteMeasure (lastLaw P) := by
  unfold lastLaw
  infer_instance

 
theorem map_lastLaw_next (k : ℕ) :
    (lastLaw P).map (fun p => ((p.1, samplePrefix k p.2), p.2 k)) =
      (lastLaw P).map (fun p => (p.1, samplePrefix k p.2)) ⊗ₘ lastKernel P k := by
  have h1 := hasCondDistrib_start (H := E) (E := E) (P.map fun ω : ℕ → E => ω 0) (lastKernel P) k
  exact h1.map_eq

variable {P}



theorem map_lastLaw (hc : ∀ n, P.map (fun ω => (samplePrefix n ω, ω (n + 1))) =
      P.map fun ω => (samplePrefix n ω, ω n)) (n : ℕ) :
    (lastLaw P).map (fun p => (samplePrefix n p.2, p.1)) =
      P.map fun ω => (samplePrefix n ω, ω n) := by
  induction n with
  | zero =>
    have h1 : Measurable fun l : E => ((Fin.elim0 : Fin 0 → E), l) :=
      measurable_const.prodMk measurable_id
    have h2 : (fun p : E × (ℕ → E) => (samplePrefix 0 p.2, p.1)) =
        (fun l => (Fin.elim0, l)) ∘ Prod.fst :=
      funext fun p => Prod.ext (Subsingleton.elim _ _) rfl
    have h3 : (fun ω : ℕ → E => (samplePrefix 0 ω, ω 0)) =
        (fun l => (Fin.elim0, l)) ∘ fun ω => ω 0 :=
      funext fun ω => Prod.ext (Subsingleton.elim _ _) rfl
    have h4 : (lastLaw P).map Prod.fst = P.map fun ω => ω 0 := Measure.fst_compProd _ _
    rw [h2, h3, ← Measure.map_map h1 measurable_fst, ← Measure.map_map h1 (measurable_pi_apply 0),
      h4]
  | succ n ih =>
    rw [← hc n] at ih
    have h1 : (lastLaw P).map (fun p => (p.1, samplePrefix n p.2)) =
        P.map fun ω => (ω (n + 1), samplePrefix n ω) := by
      have h2 := congrArg (Measure.map Prod.swap) ih
      rw [Measure.map_map measurable_swap (measurable_prefix_fst n),
        Measure.map_map measurable_swap (measurable_prefix_apply n (n + 1))] at h2
      exact h2
    have h2 := map_lastLaw_next P n
    have hY : Measurable fun ω : ℕ → E => (ω (n + 1), samplePrefix n ω) :=
      (measurable_pi_apply (n + 1)).prodMk (measurable_samplePrefix n)
    rw [h1, compProd_lastKernel] at h2
    have hZ : Measurable fun p : E × (ℕ → E) => ((p.1, samplePrefix n p.2), p.2 n) :=
      (measurable_fst.prodMk ((measurable_samplePrefix n).comp measurable_snd)).prodMk
        ((measurable_pi_apply n).comp measurable_snd)
    have hW : Measurable fun ω : ℕ → E => ((ω (n + 1), samplePrefix n ω), ω n) :=
      hY.prodMk (measurable_pi_apply n)
    obtain ⟨g, hg⟩ : ∃ g : (E × (Fin n → E)) × E → (Fin (n + 1) → E) × E,
      g = fun z => (HarmonicRule.prefixStep n (z.1.2, z.2), z.1.1) := ⟨_, rfl⟩
    have hgm : Measurable g := by
      rw [hg]
      exact ((HarmonicRule.measurable_prefixStep n).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).prodMk
          (measurable_fst.comp measurable_fst)
    have h4 : (fun p : E × (ℕ → E) => (samplePrefix (n + 1) p.2, p.1)) =
        g ∘ fun p => ((p.1, samplePrefix n p.2), p.2 n) := by
      rw [hg]
      exact funext fun p => Prod.ext (samplePrefix_succ n p.2) rfl
    have h5 : (fun ω : ℕ → E => (samplePrefix (n + 1) ω, ω (n + 1))) =
        g ∘ fun ω => ((ω (n + 1), samplePrefix n ω), ω n) := by
      rw [hg]
      exact funext fun ω => Prod.ext (samplePrefix_succ n ω) rfl
    rw [h4, h5, ← Measure.map_map hgm hZ, ← Measure.map_map hgm hW, h2]

 
theorem map_snd_lastLaw (hc : ∀ n, P.map (fun ω => (samplePrefix n ω, ω (n + 1))) =
      P.map fun ω => (samplePrefix n ω, ω n)) : (lastLaw P).map Prod.snd = P := by
  refine eq_of_map_samplePrefix fun n => ?_
  have h1 := congrArg (Measure.map Prod.fst) (map_lastLaw hc n)
  rw [Measure.map_map measurable_fst (measurable_prefix_fst n),
    Measure.map_map measurable_fst (measurable_prefix_apply n n)] at h1
  rw [Measure.map_map (measurable_samplePrefix n) measurable_snd]
  exact h1

variable {Q : (n : ℕ) → Kernel (Fin n → E) E} [∀ n, IsMarkovKernel (Q n)]





theorem exists_directing_measure
    (h : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P)
    (hc : ∀ n k, n ≤ k → P.map (fun ω => (samplePrefix n ω, ω k)) =
      P.map fun ω => (samplePrefix n ω, ω n)) :
    ∃ α : Kernel (ℕ → E) E, IsMarkovKernel α ∧
      PredictiveLimit P (prefixFiltration E) (fun k ω => Q k (samplePrefix k ω)) α := by
  have h1 (n : ℕ) := hc n (n + 1) n.le_succ
  have h2 : P ⊗ₘ condDistrib Prod.fst Prod.snd (lastLaw P) =
      (lastLaw P).map fun p => (p.2, p.1) := by
    have h3 := compProd_map_condDistrib (μ := lastLaw P) (X := Prod.snd) (Y := Prod.fst)
      measurable_snd.aemeasurable measurable_fst.aemeasurable
    rwa [map_snd_lastLaw h1] at h3
  refine ⟨condDistrib Prod.fst Prod.snd (lastLaw P), inferInstance, fun k B hB => ?_,
    fun hB => ?_⟩
  · have hm : Measurable fun z : Fin k → E => (Q k z).real B :=
      ((Q k).measurable_coe hB).ennreal_toReal
    refine ae_eq_condExp_of_forall_setIntegral_eq ((prefixFiltration E).le k)
      (integrable_kernel_real hB) (fun G _ _ => (Integrable.of_bound
        (hm.comp (measurable_samplePrefix k)).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
          ).integrableOn) (fun G hG _ => ?_)
      (hm.comp (comap_measurable (samplePrefix k))).stronglyMeasurable.aestronglyMeasurable
    · rw [Function.comp_apply, Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    · obtain ⟨G', hG', rfl⟩ := hG
      have hGm : MeasurableSet (samplePrefix k ⁻¹' G' : Set (ℕ → E)) :=
        measurable_samplePrefix k hG'
      have e1 : ∫⁻ ω in samplePrefix k ⁻¹' G', Q k (samplePrefix k ω) B ∂P =
          P.map (fun ω => (samplePrefix k ω, ω k)) (G' ×ˢ B) := by
        rw [(h k).map_eq, Measure.compProd_apply_prod hG' hB,
          setLIntegral_map hG' ((Q k).measurable_coe hB) (measurable_samplePrefix k)]
      have e2 : ∫⁻ ω in samplePrefix k ⁻¹' G',
          condDistrib Prod.fst Prod.snd (lastLaw P) ω B ∂P =
          P.map (fun ω => (samplePrefix k ω, ω k)) (G' ×ˢ B) := by
        rw [← Measure.compProd_apply_prod hGm hB, h2, ← map_lastLaw h1 k,
          Measure.map_apply (measurable_snd.prodMk measurable_fst) (hGm.prod hB),
          Measure.map_apply (measurable_prefix_fst k) (hG'.prod hB)]
        rfl
      have h4 : Measurable fun ω : ℕ → E => Q k (samplePrefix k ω) B :=
        ((Q k).measurable_coe hB).comp (measurable_samplePrefix k)
      simp_rw [measureReal_def]
      rw [integral_toReal h4.aemeasurable (ae_of_all _ fun ω => measure_lt_top _ _),
        integral_toReal (Kernel.measurable_coe _ hB).aemeasurable
          (ae_of_all _ fun ω => measure_lt_top _ _)]
      exact congrArg ENNReal.toReal (e1.trans e2.symm)
  · have h3 : ⨆ n, prefixFiltration E n = (inferInstance : MeasurableSpace (ℕ → E)) :=
      Agreement.Probability.iSup_prefixFiltration E
    rw [h3]
    exact ((condDistrib Prod.fst Prod.snd (lastLaw P)).measurable_coe
      hB).ennreal_toReal.aestronglyMeasurable





theorem cid_absolutelyContinuous_iff
    (h : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P)
    (hc : ∀ n k, n ≤ k → P.map (fun ω => (samplePrefix n ω, ω k)) =
      P.map fun ω => (samplePrefix n ω, ω n)) (ν : Measure E) [SigmaFinite ν] :
    ∃ α : Kernel (ℕ → E) E, IsMarkovKernel α ∧
      PredictiveLimit P (prefixFiltration E) (fun k ω => Q k (samplePrefix k ω)) α ∧
      ((∀ᵐ ω ∂P, α ω ≪ ν) ↔
        (∀ᵐ ω ∂P, Tendsto (fun k => tvDist (Q k (samplePrefix k ω)) (α ω) / 2) atTop (𝓝 0)) ∧
          ∀ k, P.map (samplePrefix k) ≪ Measure.pi (fun _ : Fin k => ν)) := by
  obtain ⟨α, hα, h1⟩ := exists_directing_measure h hc
  exact ⟨α, hα, h1, ae_absolutelyContinuous_iff_finite_laws h ν h1⟩








theorem cid_densities_criterion [TopologicalSpace E] [PolishSpace E] [BorelSpace E]
    (h : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P)
    (hc : ∀ n k, n ≤ k → P.map (fun ω => (samplePrefix n ω, ω k)) =
      P.map fun ω => (samplePrefix n ω, ω n)) (ν : Measure E) [SigmaFinite ν]
    (hl : ∀ k, P.map (samplePrefix k) ≪ Measure.pi (fun _ : Fin k => ν)) :
    (∃ f, IsPredictiveDensity P (fun k ω => Q k (samplePrefix k ω)) ν f) ∧
    ∃ α : Kernel (ℕ → E) E, IsMarkovKernel α ∧
      PredictiveLimit P (prefixFiltration E) (fun k ω => Q k (samplePrefix k ω)) α ∧
      ∀ f, IsPredictiveDensity P (fun k ω => Q k (samplePrefix k ω)) ν f →
        ((∀ᵐ ω ∂P, α ω ≪ ν) ↔ ∀ K : Set E, IsCompact K → ν K < ∞ →
          ∀ᵐ ω ∂P, UniformIntegrable (fun k y => f (k + 1) (ω, y)) 1 (ν.restrict K)) ∧
        ((∀ K : Set E, IsCompact K → ν K < ∞ → ∃ r : ℝ, 1 < r ∧
          ∀ᵐ ω ∂P, ⨆ k, ∫⁻ y in K, ENNReal.ofReal (f (k + 1) (ω, y)) ^ r ∂ν < ∞) →
            ∀ᵐ ω ∂P, α ω ≪ ν) ∧
        ∀ K : Set E, IsCompact K → ν K < ∞ → ∀ r : ℝ, 1 < r →
          ⨆ k, ∫⁻ ω, ∫⁻ y in K, ENNReal.ofReal (f (k + 1) (ω, y)) ^ r ∂ν ∂P < ∞ →
            ∀ᵐ ω ∂P, ⨆ k, ∫⁻ y in K, ENNReal.ofReal (f (k + 1) (ω, y)) ^ r ∂ν < ∞ := by
  obtain ⟨α, hα, h1⟩ := exists_directing_measure h hc
  exact ⟨exists_predictive_densities h ν hl, α, hα, h1, fun f hf =>
    predictive_densities_criterion h1 hf⟩

end Existence

section Rules

 
theorem cid_of_succ {E : Type*} [MeasurableSpace E] {P : Measure (ℕ → E)}
    (h : ∀ n, P.map (fun ω => (samplePrefix n ω, ω (n + 1))) =
      P.map fun ω => (samplePrefix n ω, ω n)) (n k : ℕ) (hk : n ≤ k) :
    P.map (fun ω => (samplePrefix n ω, ω k)) = P.map fun ω => (samplePrefix n ω, ω n) := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hg : Measurable fun z : (Fin k → E) × E =>
        ((fun i : Fin n => z.1 (Fin.castLE hk i)), z.2) :=
      (Measurable.of_eval fun i => (measurable_pi_apply (Fin.castLE hk i)).comp
        measurable_fst).prodMk measurable_snd
    have h1 := congrArg (Measure.map fun z : (Fin k → E) × E =>
      ((fun i : Fin n => z.1 (Fin.castLE hk i)), z.2)) (h k)
    rw [Measure.map_map hg (measurable_prefix_apply k (k + 1)),
      Measure.map_map hg (measurable_prefix_apply k k)] at h1
    exact h1.trans ih

variable {H E : Type u} [MeasurableSpace H] [MeasurableSpace E]
  (q : (k : ℕ) → Kernel (History H E k) E) [∀ k, IsMarkovKernel (q k)] (h : H)

 
theorem lintegral_draw (k : ℕ) {f : History H E k × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (withStart h k ω, ω k) ∂(continuation q h) =
      ∫⁻ ω, ∫⁻ y, f (withStart h k ω, y) ∂(q k (withStart h k ω)) ∂(continuation q h) := by
  exact test_conditional (continuation_draw q h k) hf

 
theorem hasCondDistrib_continuation (k : ℕ) :
    HasCondDistrib (fun ω => ω k) (samplePrefix k)
      ((q k).comap (Prod.mk h) measurable_prodMk_left) (continuation q h) := by
  refine ⟨(measurable_prefix_apply k k).aemeasurable, Measure.ext_of_lintegral _ fun g hg => ?_⟩
  have h1 : Measurable fun z : History H E k × E => g (z.1.2, z.2) :=
    hg.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have h2 := lintegral_draw q h k h1
  rw [lintegral_map hg (measurable_prefix_apply k k), Measure.lintegral_compProd hg,
    lintegral_map hg.lintegral_kernel_prod_right' (measurable_samplePrefix k)]
  exact h2




theorem cid_of_harmonicSteps {r : (k : ℕ) → Kernel (History H E k × E) E}
    [∀ k, IsMarkovKernel (r k)] {s : ℝ} (hs : 0 ≤ s) (hq : HarmonicSteps q r s) (n k : ℕ)
    (hk : n ≤ k) : (continuation q h).map (fun ω => (samplePrefix n ω, ω k)) =
      (continuation q h).map fun ω => (samplePrefix n ω, ω n) := by
  refine cid_of_succ (fun k => ?_) n k hk
  have hc0 : 0 ≤ (s + k + 1)⁻¹ := by positivity
  have hc1 : (s + k + 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hstep (z : History H E k) {u : E → ℝ≥0∞} (hu : Measurable u) :
      ∫⁻ y, ∫⁻ y', u y' ∂(q (k + 1) (append (z, y))) ∂(q k z) = ∫⁻ y', u y' ∂(q k z) := by
    have h1 (y : E) : ∫⁻ y', u y' ∂(q (k + 1) (append (z, y))) =
        ENNReal.ofReal (1 - (s + k + 1)⁻¹) * ∫⁻ y', u y' ∂(q k z) +
          ENNReal.ofReal (s + k + 1)⁻¹ * ∫⁻ y', u y' ∂(r k (z, y)) := by
      rw [hq.update, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
      rfl
    have h2 : ∫⁻ y, ∫⁻ y', u y' ∂(r k (z, y)) ∂(q k z) = ∫⁻ y', u y' ∂(q k z) := by
      have h3 := congrArg (fun m : Measure E => ∫⁻ y', u y' ∂m) (hq.invariant k z)
      rw [Measure.lintegral_bind (Kernel.aemeasurable _) hu.aemeasurable] at h3
      exact h3
    have h4 : Measurable fun y => ∫⁻ y', u y' ∂(r k (z, y)) :=
      (hu.lintegral_kernel (κ := r k)).comp measurable_prodMk_left
    rw [lintegral_congr h1, lintegral_add_left measurable_const, lintegral_const, measure_univ,
      mul_one, lintegral_const_mul _ h4, h2, ← add_mul,
      ← ENNReal.ofReal_add (sub_nonneg.2 hc1) hc0, sub_add_cancel, ENNReal.ofReal_one, one_mul]
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg (measurable_prefix_apply k (k + 1)),
    lintegral_map hg (measurable_prefix_apply k k)]
  have hi : Measurable fun z : History H E (k + 1) => fun i : Fin k => z.2 i.castSucc :=
    Measurable.of_eval fun i => (measurable_pi_apply i.castSucc).comp measurable_snd
  have h1 : Measurable fun z : History H E (k + 1) × E => g ((fun i => z.1.2 i.castSucc), z.2) :=
    hg.comp ((hi.comp measurable_fst).prodMk measurable_snd)
  have h2 : Measurable fun z : History H E k × E => g (z.1.2, z.2) :=
    hg.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have h3 : Measurable fun z : History H E k × E =>
      ∫⁻ y', g (z.1.2, y') ∂(q (k + 1) (append z)) := by
    have h4 : Measurable fun w : (History H E k × E) × E => g (w.1.1.2, w.2) :=
      hg.comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
    exact h4.lintegral_kernel_prod_right' (κ := (q (k + 1)).comap append measurable_append)
  have e1 : ∫⁻ ω, g (samplePrefix k ω, ω (k + 1)) ∂(continuation q h) =
      ∫⁻ ω, ∫⁻ y', g (samplePrefix k ω, y') ∂(q (k + 1) (withStart h (k + 1) ω))
        ∂(continuation q h) := lintegral_draw q h (k + 1) h1
  have e2 : ∫⁻ ω, ∫⁻ y', g (samplePrefix k ω, y') ∂(q (k + 1) (append (withStart h k ω, ω k)))
      ∂(continuation q h) = ∫⁻ ω, ∫⁻ y, ∫⁻ y', g (samplePrefix k ω, y')
        ∂(q (k + 1) (append (withStart h k ω, y))) ∂(q k (withStart h k ω)) ∂(continuation q h) :=
    lintegral_draw q h k h3
  have e3 : ∫⁻ ω, g (samplePrefix k ω, ω k) ∂(continuation q h) =
      ∫⁻ ω, ∫⁻ y', g (samplePrefix k ω, y') ∂(q k (withStart h k ω)) ∂(continuation q h) :=
    lintegral_draw q h k h2
  have e4 (ω : ℕ → E) := hstep (withStart h k ω)
    (hg.comp (measurable_prodMk_left (x := samplePrefix k ω)))
  simp only [Function.comp_apply] at e4
  simp only [withStart_succ] at e1
  rw [e1, e2, e3]
  exact lintegral_congr e4

end Rules

end CovarianceLoss.Intervention

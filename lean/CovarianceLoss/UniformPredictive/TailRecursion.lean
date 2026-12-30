import CovarianceLoss.GeneralGains.DirectingMean
import CovarianceLoss.GeneralGains.Recursion
import CovarianceLoss.UniformPredictive.ConditionalRestart















namespace CovarianceLoss.UniformPredictive

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.StationaryPrediction
open CovarianceLoss.GeneralGains CovarianceLoss.Intervention
open CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E]




structure GainTail (μ : Measure (ℕ → E)) (Q : ∀ n, Kernel (Fin n → E) E)
    (K : ∀ n, Kernel ((Fin n → E) × E) E) (M : Kernel (ℕ → E) E) (γ : ℕ → ℝ) (n : ℕ)
    (p : Measure E) : Prop where
  start : ∀ᵐ ω ∂μ, Q n (samplePrefix n ω) = p
  predicts : ∀ k, HasCondDistrib (fun ω => ω (n + k)) (samplePrefix (n + k)) (Q (n + k)) μ
  update : ∀ k, ∀ᵐ ω ∂μ, Q (n + k + 1) (samplePrefix (n + k + 1) ω) =
    ENNReal.ofReal (1 - γ (n + k)) • Q (n + k) (samplePrefix (n + k) ω) +
      ENNReal.ofReal (γ (n + k)) • K (n + k) (samplePrefix (n + k) ω, ω (n + k))
  invariant : ∀ k, ∀ᵐ ω ∂μ, (K (n + k)).sectR (samplePrefix (n + k) ω) ∘ₘ
    Q (n + k) (samplePrefix (n + k) ω) = Q (n + k) (samplePrefix (n + k) ω)
  directs : ∀ k, HasCondDistrib (fun z : (ℕ → E) × E => z.2)
    (fun z : (ℕ → E) × E => samplePrefix (n + k) z.1) (Q (n + k)) (μ ⊗ₘ M)

variable {P μ : Measure (ℕ → E)} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
  {Q : ∀ n, Kernel (Fin n → E) E} {K : ∀ n, Kernel ((Fin n → E) × E) E} {M : Kernel (ℕ → E) E}
  {γ : ℕ → ℝ} {n : ℕ} {p : Measure E} [∀ n, IsMarkovKernel (Q n)] [IsMarkovKernel M]

section Restart

omit [IsProbabilityMeasure μ] in
 
theorem hasCondDistrib_directing (hM : IsDirectingMeasure P Q M) (m : ℕ) :
    HasCondDistrib (fun z : (ℕ → E) × E => z.2) (fun z : (ℕ → E) × E => samplePrefix m z.1) (Q m)
      (P ⊗ₘ M) := by
  have hm : Measurable fun z : (ℕ → E) × E => samplePrefix m z.1 :=
    (measurable_samplePrefix m).comp measurable_fst
  have hm2 : Measurable fun z : (ℕ → E) × E => (samplePrefix m z.1, z.2) :=
    hm.prodMk measurable_snd
  refine ⟨hm2.aemeasurable, ?_⟩
  have h0 : (P ⊗ₘ M).map (fun z : (ℕ → E) × E => samplePrefix m z.1) =
      P.map (samplePrefix m) := by
    have h1 := Measure.map_map (μ := P ⊗ₘ M) (measurable_samplePrefix (E := E) m) measurable_fst
    rw [← Measure.fst, Measure.fst_compProd] at h1
    exact h1.symm
  rw [h0]
  refine Measure.ext_prod fun {S B} hS hB => ?_
  have hS' : MeasurableSet[prefixFiltration E m] (samplePrefix m ⁻¹' S : Set (ℕ → E)) :=
    ⟨S, hS, rfl⟩
  have hS2 : MeasurableSet (samplePrefix m ⁻¹' S : Set (ℕ → E)) := measurable_samplePrefix m hS
  have h1 : (fun z : (ℕ → E) × E => (samplePrefix m z.1, z.2)) ⁻¹' S ×ˢ B =
      (samplePrefix m ⁻¹' S) ×ˢ B := rfl
  rw [Measure.map_apply hm2 (hS.prod hB), h1, Measure.compProd_apply_prod hS2 hB,
    Measure.compProd_apply_prod hS hB, setLIntegral_map hS ((Q m).measurable_coe hB)
      (measurable_samplePrefix m)]
  have h2 := setIntegral_condExp ((prefixFiltration E).le m)
    (integrable_kernel_real (P := P) (α := M) hB) hS'
  rw [← setIntegral_congr_ae hS2 ((hM.condExp m hB).mono fun ω hω _ => hω)] at h2
  have h3 {κ : Kernel (ℕ → E) E} [IsMarkovKernel κ] :
      ∫ ω in samplePrefix m ⁻¹' S, (κ ω).real B ∂P =
        (∫⁻ ω in samplePrefix m ⁻¹' S, κ ω B ∂P).toReal :=
    integral_toReal (κ.measurable_coe hB).aemeasurable (ae_of_all _ fun ω => measure_lt_top _ _)
  have h4 (κ : Kernel (ℕ → E) E) [IsMarkovKernel κ] :
      ∫⁻ ω in samplePrefix m ⁻¹' S, κ ω B ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top (measure_ne_top P Set.univ) ?_
    calc ∫⁻ ω in samplePrefix m ⁻¹' S, κ ω B ∂P ≤ ∫⁻ _ in samplePrefix m ⁻¹' S, 1 ∂P :=
          lintegral_mono fun ω => prob_le_one
      _ ≤ P Set.univ := by
          rw [setLIntegral_one]
          exact measure_mono (Set.subset_univ _)
  have h5 := h3 (κ := M)
  have h6 := h3 (κ := (Q m).comap (samplePrefix m) (measurable_samplePrefix m))
  simp only [Kernel.comap_apply] at h6
  rw [h6, h5] at h2
  exact ((ENNReal.toReal_eq_toReal_iff'
    (h4 ((Q m).comap (samplePrefix m) (measurable_samplePrefix m))) (h4 M)).1 h2).symm

variable [StandardBorelSpace E]

omit [IsProbabilityMeasure μ] in


theorem ae_gainTail (h : GainRecursion P Q K γ) (hM : IsDirectingMeasure P Q M) (n : ℕ)
    {κ : Kernel (Fin n → E) (ℕ → E)} [IsMarkovKernel κ]
    (hκ : HasCondDistrib id (samplePrefix n) κ P) :
    ∀ᵐ x ∂P.map (samplePrefix n), GainTail (κ x) Q K M γ n (Q n x) := by
  have hn : Measurable (samplePrefix n : (ℕ → E) → Fin n → E) := measurable_samplePrefix n
  have hg (k : ℕ) : Measurable fun (y : Fin (n + k) → E) (i : Fin n) =>
      y (Fin.castLE (Nat.le_add_right n k) i) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have h1 : ∀ᵐ x ∂P.map (samplePrefix n), ∀ᵐ ω ∂κ x, samplePrefix n ω = x := ae_eq_restart hn hκ
  have h2 : ∀ᵐ x ∂P.map (samplePrefix n), ∀ k,
      HasCondDistrib (fun ω => ω (n + k)) (samplePrefix (n + k)) (Q (n + k)) (κ x) :=
    ae_all_iff.2 fun k => ae_hasCondDistrib_restart (hg k) (fun ω => rfl)
      (measurable_samplePrefix _) (measurable_pi_apply _) (h.predicts _) hκ
  have h3 : ∀ᵐ x ∂P.map (samplePrefix n), ∀ k, ∀ᵐ ω ∂κ x,
      Q (n + k + 1) (samplePrefix (n + k + 1) ω) =
        ENNReal.ofReal (1 - γ (n + k)) • Q (n + k) (samplePrefix (n + k) ω) +
          ENNReal.ofReal (γ (n + k)) • K (n + k) (samplePrefix (n + k) ω, ω (n + k)) :=
    ae_all_iff.2 fun k => ae_ae_restart hκ (h.update (n + k))
  have h4 : ∀ᵐ x ∂P.map (samplePrefix n), ∀ k, ∀ᵐ ω ∂κ x,
      (K (n + k)).sectR (samplePrefix (n + k) ω) ∘ₘ Q (n + k) (samplePrefix (n + k) ω) =
        Q (n + k) (samplePrefix (n + k) ω) :=
    ae_all_iff.2 fun k => ae_ae_restart hκ (h.invariant (n + k))
  have hU : Measurable fun z : (ℕ → E) × E => samplePrefix n z.1 := hn.comp measurable_fst
  have h5 : (P ⊗ₘ M).map (fun z : (ℕ → E) × E => samplePrefix n z.1) = P.map (samplePrefix n) := by
    have h6 := Measure.map_map (μ := P ⊗ₘ M) hn measurable_fst
    rw [← Measure.fst, Measure.fst_compProd] at h6
    exact h6.symm
  have h6 : HasCondDistrib id (fun z : (ℕ → E) × E => samplePrefix n z.1)
      (κ ⊗ₖ Kernel.prodMkLeft (Fin n → E) M) (P ⊗ₘ M) := by
    refine ⟨(hU.prodMk measurable_id).aemeasurable, ?_⟩
    rw [h5]
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    have hF2 : Measurable fun q : ((Fin n → E) × (ℕ → E)) × E => F (q.1.1, (q.1.2, q.2)) := by
      fun_prop
    have hF3 : Measurable fun q : (Fin n → E) × (ℕ → E) => ∫⁻ y, F (q.1, (q.2, y)) ∂M q.2 :=
      hF2.lintegral_kernel_prod_right' (κ := Kernel.prodMkLeft (Fin n → E) M)
    have e1 (x : Fin n → E) : ∫⁻ z, F (x, z) ∂(κ ⊗ₖ Kernel.prodMkLeft (Fin n → E) M) x =
        ∫⁻ ω, ∫⁻ y, F (x, (ω, y)) ∂M ω ∂κ x := by
      rw [Kernel.lintegral_compProd _ _ _ (by fun_prop)]
      rfl
    rw [Measure.lintegral_compProd hF, lintegral_map hF (hU.prodMk measurable_id)]
    simp only [e1]
    rw [lintegral_restart hn hκ (G := fun q => ∫⁻ y, F (q.1, (q.2, y)) ∂M q.2) hF3]
    exact Measure.lintegral_compProd (by
      exact hF.comp (hU.prodMk measurable_id))
  have h7 : ∀ᵐ x ∂P.map (samplePrefix n), ∀ k, HasCondDistrib (fun z : (ℕ → E) × E => z.2)
      (fun z : (ℕ → E) × E => samplePrefix (n + k) z.1) (Q (n + k)) (κ x ⊗ₘ M) := by
    refine ae_all_iff.2 fun k => ?_
    have h8 := ae_hasCondDistrib_restart (hg k) (U := fun z : (ℕ → E) × E => samplePrefix n z.1)
      (W := fun z : (ℕ → E) × E => samplePrefix (n + k) z.1) (fun ω => rfl)
        ((measurable_samplePrefix _).comp measurable_fst) measurable_snd
          (hasCondDistrib_directing hM (n + k)) h6
    rw [h5] at h8
    filter_upwards [h8] with x hx
    rwa [Kernel.compProd_apply_eq_compProd_sectR] at hx
  filter_upwards [h1, h2, h3, h4, h7] with x e1 e2 e3 e4 e5
  exact ⟨e1.mono fun ω hω => by rw [hω], e2, e3, e4, e5⟩

end Restart

namespace GainTail

variable {g : E → ℝ} {C : ℝ}

omit [IsProbabilityMeasure P] in
 
theorem forecast_ae_eq_condExp (h : GainTail μ Q K M γ n p) (hg : Measurable g)
    (hC : ∀ y, |g y| ≤ C) (k : ℕ) : forecast Q g (n + k) =ᵐ[μ]
      μ[fun ω => ∫ y, g y ∂M ω | prefixFiltration E (n + k)] := by
  have hle := (prefixFiltration E).le (n + k)
  have hm : Measurable fun z : (ℕ → E) × E => samplePrefix (n + k) z.1 :=
    (measurable_samplePrefix (n + k)).comp measurable_fst
  have h0 : (μ ⊗ₘ M).map (fun z : (ℕ → E) × E => samplePrefix (n + k) z.1) =
      μ.map (samplePrefix (n + k)) := by
    have h1 := Measure.map_map (μ := μ ⊗ₘ M) (measurable_samplePrefix (E := E) (n + k))
      measurable_fst
    rw [← Measure.fst, Measure.fst_compProd] at h1
    exact h1.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hle
    (GeneralGains.integrable_integral_directing hg hC)
    (fun _ _ _ => (integrable_forecast hg hC (n + k)).integrableOn) (fun A hA _ => ?_)
      (stronglyMeasurable_forecast hg (n + k)).aestronglyMeasurable
  obtain ⟨S, hS, rfl⟩ := hA
  have hA2 : MeasurableSet (samplePrefix (n + k) ⁻¹' S : Set (ℕ → E)) :=
    measurable_samplePrefix (n + k) hS
  let F : (Fin (n + k) → E) × E → ℝ := fun z => S.indicator (fun _ => g z.2) z.1
  have hF : Measurable F := (hg.comp measurable_snd).indicator (measurable_fst hS)
  have hFb (z : (Fin (n + k) → E) × E) : |F z| ≤ C := by
    by_cases hz : z.1 ∈ S
    · rw [show F z = g z.2 from Set.indicator_of_mem hz _]
      exact hC _
    · rw [show F z = 0 from Set.indicator_of_notMem hz _, abs_zero]
      exact (abs_nonneg _).trans (hC z.2)
  have h1 := integral_map (μ := μ ⊗ₘ M) (h.directs k).aemeasurable
    (f := F) hF.aestronglyMeasurable
  rw [(h.directs k).map_eq, h0, Measure.integral_compProd
    (Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ hFb))] at h1
  have hF2 : Measurable fun z : (ℕ → E) × E => F (samplePrefix (n + k) z.1, z.2) :=
    hF.comp (hm.prodMk measurable_snd)
  rw [Measure.integral_compProd (f := fun z : (ℕ → E) × E => F (samplePrefix (n + k) z.1, z.2))
    (Integrable.of_bound hF2.aestronglyMeasurable C (ae_of_all _ fun z => hFb _))] at h1
  have hF3 : StronglyMeasurable fun x : Fin (n + k) → E => ∫ y, F (x, y) ∂Q (n + k) x :=
    hF.stronglyMeasurable.integral_kernel_prod_right' (κ := Q (n + k))
  rw [integral_map (measurable_samplePrefix (n + k)).aemeasurable
    hF3.aestronglyMeasurable] at h1
  have e1 (m : Measure E) (ω : ℕ → E) : ∫ y, F (samplePrefix (n + k) ω, y) ∂m =
      (samplePrefix (n + k) ⁻¹' S).indicator (fun _ => ∫ y, g y ∂m) ω := by
    by_cases hω : samplePrefix (n + k) ω ∈ S
    · rw [Set.indicator_of_mem (show ω ∈ samplePrefix (n + k) ⁻¹' S from hω)]
      exact integral_congr_ae (ae_of_all _ fun y => Set.indicator_of_mem hω _)
    · rw [Set.indicator_of_notMem (show ω ∉ samplePrefix (n + k) ⁻¹' S from hω)]
      have h2 : (fun y => F (samplePrefix (n + k) ω, y)) = fun _ => 0 :=
        funext fun y => Set.indicator_of_notMem hω _
      rw [h2, integral_zero]
  simp only [e1] at h1
  change ∫ ω in (samplePrefix (n + k) ⁻¹' S : Set (ℕ → E)), forecast Q g (n + k) ω ∂μ =
    ∫ ω in (samplePrefix (n + k) ⁻¹' S : Set (ℕ → E)), ∫ y, g y ∂M ω ∂μ
  rw [← integral_indicator hA2, ← integral_indicator hA2]
  exact h1

 
theorem ae_tendsto_forecast (h : GainTail μ Q K M γ n p) (hg : Measurable g)
    (hC : ∀ y, |g y| ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun k => forecast Q g (n + k) ω) atTop (𝓝 (∫ y, g y ∂M ω)) := by
  have h0 : ⨆ n, prefixFiltration E n = (inferInstance : MeasurableSpace (ℕ → E)) :=
    Agreement.Probability.iSup_prefixFiltration E
  have h1 : μ[fun ω => ∫ y, g y ∂M ω | ⨆ n, prefixFiltration E n] = fun ω => ∫ y, g y ∂M ω := by
    rw [h0]
    exact condExp_of_stronglyMeasurable le_rfl
      (GeneralGains.stronglyMeasurable_integral_directing hg)
        (GeneralGains.integrable_integral_directing hg hC)
  filter_upwards [tendsto_ae_condExp (μ := μ) (ℱ := prefixFiltration E) fun ω => ∫ y, g y ∂M ω,
    ae_all_iff.2 fun k => h.forecast_ae_eq_condExp hg hC k] with ω h2 h3
  rw [h1] at h2
  exact (h2.comp (tendsto_atTop_mono (fun k => Nat.le_add_left k n) tendsto_id)).congr
    fun k => (h3 k).symm

end GainTail

end CovarianceLoss.UniformPredictive

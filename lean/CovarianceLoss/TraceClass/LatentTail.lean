import CovarianceLoss.JointPath.Coupling
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.Independence.Conditional
import Mathlib.Probability.Martingale.Convergence

















namespace CovarianceLoss.TraceClass

open MeasureTheory ProbabilityTheory Filter Preorder
open CovarianceLoss.JointPath
open scoped ENNReal Topology

universe u v

section Tail

variable {H E : Type u} {S : Type v} [MeasurableSpace H] [MeasurableSpace E] [MeasurableSpace S]



def prefixTail (k m : ℕ) (z : Prefix H E S (k + m)) : History H E (k + m) × (Fin (m + 1) → S) :=
  ((summary (k + m) z).1.1, fun i => (z ⟨k + i, Finset.mem_Iic.mpr (by omega)⟩).2)

theorem measurable_prefixTail (k m : ℕ) :
    Measurable (prefixTail k m : Prefix H E S (k + m) → _) :=
  (measurable_summary (k + m)).fst.fst.prodMk
    (Measurable.of_eval fun _ => (measurable_pi_apply _).snd)

 
def tailObs (k m : ℕ) (ω : Path H E S) : History H E (k + m) × (Fin (m + 1) → S) :=
  (history (k + m) ω, fun i => latent (k + i) ω)

theorem measurable_tailObs (k m : ℕ) : Measurable (tailObs k m : Path H E S → _) :=
  (measurable_history (k + m)).prodMk (Measurable.of_eval fun i => measurable_latent (k + i))

 
def tailHead (k m : ℕ) (x : History H E (k + m) × (Fin (m + 1) → S)) : History H E k × S :=
  ((x.1.1, fun i => x.1.2 (Fin.castAdd m i)), x.2 0)

theorem measurable_tailHead (k m : ℕ) :
    Measurable (tailHead k m : History H E (k + m) × (Fin (m + 1) → S) → _) :=
  (measurable_fst.fst.prodMk (Measurable.of_eval fun i =>
    (measurable_pi_apply (Fin.castAdd m i)).comp measurable_fst.snd)).prodMk
      ((measurable_pi_apply 0).comp measurable_snd)

omit [MeasurableSpace H] [MeasurableSpace E] [MeasurableSpace S] in
theorem tailHead_tailObs (k m : ℕ) (ω : Path H E S) :
    tailHead k m (tailObs k m ω) = (history k ω, latent k ω) := rfl

 
def tailAppend (k m : ℕ) (p : (History H E (k + m) × (Fin (m + 1) → S)) × (E × S)) :
    History H E (k + (m + 1)) × (Fin (m + 1 + 1) → S) :=
  (append (p.1.1, p.2.1), Fin.snoc (α := fun _ => S) p.1.2 p.2.2)

theorem measurable_tailAppend (k m : ℕ) :
    Measurable (tailAppend k m : (History H E (k + m) × (Fin (m + 1) → S)) × (E × S) → _) := by
  refine (measurable_append.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
    (Measurable.of_eval fun i => ?_)
  cases i using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact measurable_snd.snd
  | cast i =>
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply i).comp measurable_fst.snd

omit [MeasurableSpace H] [MeasurableSpace E] [MeasurableSpace S] in
theorem tailObs_succ (k m : ℕ) (ω : Path H E S) :
    tailObs k (m + 1) ω =
      tailAppend k m (tailObs k m ω, (draw (k + m) ω, latent (k + m + 1) ω)) := by
  refine Prod.ext (history_succ (k + m) ω) (funext fun i => ?_)
  cases i using Fin.lastCases with
  | last => simp only [tailAppend, Fin.snoc_last]; rfl
  | cast i => simp only [tailAppend, Fin.snoc_castSucc]; rfl

variable (H E S)

 
@[instance_reducible] def tailField (k : ℕ) : MeasurableSpace (Path H E S) :=
  (⨆ N, observed H E S N) ⊔ ⨆ i, MeasurableSpace.comap (latent (k + i)) inferInstance

 
def tailFiltration (k : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (Path H E S)) where
  seq m := MeasurableSpace.comap (tailObs k m) inferInstance
  le' m := (measurable_tailObs k m).comap_le
  mono' := by
    refine monotone_nat_of_le_succ fun m => ?_
    let f : History H E (k + (m + 1)) × (Fin (m + 1 + 1) → S) →
        History H E (k + m) × (Fin (m + 1) → S) :=
      fun x => ((x.1.1, fun i => x.1.2 i.castSucc), fun i => x.2 i.castSucc)
    have hf : Measurable f :=
      (measurable_fst.fst.prodMk (Measurable.of_eval fun i =>
        (measurable_pi_apply i.castSucc).comp measurable_fst.snd)).prodMk
          (Measurable.of_eval fun i => (measurable_pi_apply i.castSucc).comp measurable_snd)
    exact (hf.comp (show Measurable[MeasurableSpace.comap (tailObs k (m + 1)) inferInstance]
      (tailObs k (m + 1) : Path H E S → _) from Measurable.of_comap_le le_rfl)).comap_le

theorem tailField_le (k : ℕ) :
    tailField H E S k ≤ (inferInstance : MeasurableSpace (Path H E S)) :=
  sup_le (iSup_le (observed H E S).le) (iSup_le fun i => (measurable_latent (k + i)).comap_le)

 
theorem observed_le_tailField (k : ℕ) : ⨆ N, observed H E S N ≤ tailField H E S k := le_sup_left

theorem antitone_tailField : Antitone (tailField H E S) := by
  refine antitone_nat_of_succ_le fun k => sup_le_sup le_rfl (iSup_le fun i => ?_)
  have h : k + 1 + i = k + (i + 1) := by omega
  rw [h]
  exact le_iSup (fun j => MeasurableSpace.comap (latent (H := H) (E := E) (S := S) (k + j))
    inferInstance) (i + 1)

variable {H E S}

theorem measurable_latent_tailField {k j : ℕ} (h : k ≤ j) :
    Measurable[tailField H E S k] (latent j : Path H E S → S) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  exact Measurable.of_comap_le ((le_iSup (fun j => MeasurableSpace.comap
    (latent (H := H) (E := E) (S := S) (k + j)) inferInstance) i).trans le_sup_right)

 
theorem measurable_observations_tailField (k : ℕ) :
    Measurable[tailField H E S k] (observations : Path H E S → ℕ → E) := by
  have h1 : ∀ i, Measurable[tailField H E S k] (draw i : Path H E S → E) := fun i => by
    have h2 : Measurable[observed H E S (i + 1)] (draw i : Path H E S → E) :=
      ((measurable_pi_apply (Fin.last i)).comp measurable_snd).comp (adapted_history (i + 1))
    exact h2.mono ((le_iSup (fun N => observed H E S N) (i + 1)).trans le_sup_left) le_rfl
  let := tailField H E S k
  exact Measurable.of_eval h1

variable (H E S) in
theorem iSup_tailFiltration (k : ℕ) : ⨆ m, tailFiltration H E S k m = tailField H E S k := by
  refine le_antisymm (iSup_le fun m => ?_) (sup_le (iSup_le fun N => ?_) (iSup_le fun i => ?_))
  · have h1 : Measurable[tailField H E S k] (history (k + m) : Path H E S → _) :=
      (adapted_history (k + m)).mono
        ((le_iSup (fun N => observed H E S N) (k + m)).trans le_sup_left) le_rfl
    have h2 : Measurable[tailField H E S k]
        fun (ω : Path H E S) (i : Fin (m + 1)) => latent (k + i) ω := by
      let := tailField H E S k
      exact Measurable.of_eval fun i => measurable_latent_tailField (Nat.le_add_right k i)
    exact (h1.prodMk h2).comap_le
  · refine ((observed H E S).mono (Nat.le_add_left N k)).trans
      (le_trans ?_ (le_iSup (fun m => tailFiltration H E S k m) N))
    have h1 : Measurable[MeasurableSpace.comap (tailObs k N) inferInstance]
        (tailObs k N : Path H E S → _) := Measurable.of_comap_le le_rfl
    exact (measurable_fst.comp h1).comap_le
  · refine le_trans ?_ (le_iSup (fun m => tailFiltration H E S k m) i)
    have h1 : Measurable[MeasurableSpace.comap (tailObs k i) inferInstance]
        (tailObs k i : Path H E S → _) := Measurable.of_comap_le le_rfl
    exact (((measurable_pi_apply (Fin.last i)).comp measurable_snd).comp h1).comap_le

variable [StandardBorelSpace E] [Nonempty E] [StandardBorelSpace S] [Nonempty S]
  (ρ : (k : ℕ) → Kernel (History H E k) (S × E × S)) [∀ k, IsMarkovKernel (ρ k)]
  (ν₀ : Kernel (History H E 0) S) [IsMarkovKernel ν₀]



theorem hasCondDistrib_step (h : H) (N : ℕ) {T : Type*} [MeasurableSpace T]
    {f : Prefix H E S N → T} (hf : Measurable f) {κ : Kernel T (E × S)} [IsMarkovKernel κ]
    (hκ : ∀ z, κ (f z) = (ρ N).condKernel (summary N z).1) :
    HasCondDistrib (fun ω => (draw N ω, latent (N + 1) ω)) (fun ω => f (frestrictLe N ω)) κ
      (pathLaw ρ ν₀ h) := by
  have h1 : κ.comap f hf = step ρ N := Kernel.ext fun z => hκ z
  have hs : HasCondDistrib (fun ω => ω (N + 1)) (frestrictLe N) (κ.comap f hf)
      (pathLaw ρ ν₀ h) := by
    rw [h1, pathLaw_apply]
    exact ⟨((measurable_frestrictLe N).prodMk (measurable_pi_apply _)).aemeasurable,
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm⟩
  exact HasCondDistrib.comp_right hs



theorem projects_tailObs (h : H) (k : ℕ) {u : Prefix H E S k → ℝ≥0∞} (hu : Measurable u)
    {v : History H E k × S → ℝ≥0∞} (hv : Measurable v)
    (hp : Projects (pathLaw ρ ν₀ h) (fun ω => (history k ω, latent k ω))
      (u ∘ frestrictLe k) (fun ω => v (history k ω, latent k ω))) (m : ℕ) :
    Projects (pathLaw ρ ν₀ h) (tailObs k m) (u ∘ frestrictLe k)
      ((v ∘ tailHead k m) ∘ tailObs k m) := by
  induction m with
  | zero =>
    intro f hf
    have h1 : ∀ ω : Path H E S, tailObs k 0 ω = (history k ω, fun _ => latent k ω) := fun ω =>
      Prod.ext rfl (funext fun i => Fin.cases rfl (fun j => j.elim0) i)
    have h2 := hp (fun x => f (x.1, fun _ => x.2))
      (hf.comp (measurable_fst.prodMk (Measurable.of_eval fun _ => measurable_snd)))
    simp only [← h1] at h2
    exact h2
  | succ m ih =>
    let κ : Kernel (History H E (k + m) × (Fin (m + 1) → S)) (E × S) :=
      (ρ (k + m)).condKernel.comap (fun x => (x.1, x.2 (Fin.last m)))
        (measurable_fst.prodMk ((measurable_pi_apply (Fin.last m)).comp measurable_snd))
    have hz : HasCondDistrib (fun ω => (draw (k + m) ω, latent (k + m + 1) ω))
        (fun ω => (tailObs k m ω, frestrictLe k ω)) (κ.comap Prod.fst measurable_fst)
        (pathLaw ρ ν₀ h) :=
      hasCondDistrib_step ρ ν₀ h (k + m)
        (f := fun z => (prefixTail k m z, frestrictLe₂ (Nat.le_add_right k m) z))
        ((measurable_prefixTail k m).prodMk (measurable_frestrictLe₂ _)) fun z => rfl
    have h1 := project_after_draw hz hu (hv.comp (measurable_tailHead k m)) ih
    intro f hf
    have h2 := h1 (fun p => f (tailAppend k m p)) (hf.comp (measurable_tailAppend k m))
    simp only [← tailObs_succ] at h2
    exact h2

 
theorem condExp_tailField_of_projects (h : H) (k : ℕ) {u : Prefix H E S k → ℝ≥0∞}
    (hu : Measurable u) (hu1 : ∀ z, u z ≤ 1) {v : History H E k × S → ℝ≥0∞} (hv : Measurable v)
    (hv1 : ∀ x, v x ≤ 1)
    (hp : Projects (pathLaw ρ ν₀ h) (fun ω => (history k ω, latent k ω))
      (u ∘ frestrictLe k) (fun ω => v (history k ω, latent k ω))) :
    (fun ω => (v (history k ω, latent k ω)).toReal) =ᵐ[pathLaw ρ ν₀ h]
      (pathLaw ρ ν₀ h)[fun ω => (u (frestrictLe k ω)).toReal | tailField H E S k] := by
  have h1 : ∀ m, (fun ω => (v (history k ω, latent k ω)).toReal) =ᵐ[pathLaw ρ ν₀ h]
      (pathLaw ρ ν₀ h)[fun ω => (u (frestrictLe k ω)).toReal | tailFiltration H E S k m] :=
    fun m => (projects_tailObs ρ ν₀ h k hu hv hp m).condExp (measurable_tailObs k m)
      (hu.comp (measurable_frestrictLe k)) (hv.comp (measurable_tailHead k m))
      (fun ω => hu1 _) fun x => hv1 _
  have h2 := tendsto_ae_condExp (μ := pathLaw ρ ν₀ h) (ℱ := tailFiltration H E S k)
    fun ω => (u (frestrictLe k ω)).toReal
  rw [iSup_tailFiltration] at h2
  filter_upwards [h2, ae_all_iff.2 h1] with ω h3 h4
  exact tendsto_nhds_unique (tendsto_const_nhds.congr h4) h3



theorem condExp_tailField (h : H) (k : ℕ) {u : Prefix H E S k → ℝ≥0∞} (hu : Measurable u)
    (hu1 : ∀ z, u z ≤ 1) :
    (pathLaw ρ ν₀ h)[fun ω => (u (frestrictLe k ω)).toReal | tailField H E S k]
      =ᵐ[pathLaw ρ ν₀ h] (pathLaw ρ ν₀ h)[fun ω => (u (frestrictLe k ω)).toReal |
        MeasurableSpace.comap (fun ω : Path H E S => (history k ω, latent k ω)) inferInstance] := by
  let X : Path H E S → History H E k × S := fun ω => (history k ω, latent k ω)
  have hX : Measurable X := (measurable_history k).prodMk (measurable_latent k)
  let U : Path H E S → ℝ := fun ω => (u (frestrictLe k ω)).toReal
  have hU : Measurable fun ω : Path H E S => u (frestrictLe k ω) :=
    hu.comp (measurable_frestrictLe k)
  have hi : Integrable U (pathLaw ρ ν₀ h) := integrable_toReal hU fun ω => hu1 _
  obtain ⟨g, hg, hgX⟩ := (stronglyMeasurable_condExp (m := MeasurableSpace.comap X inferInstance)
    (μ := pathLaw ρ ν₀ h) (f := U)).measurable.exists_eq_measurable_comp
  have h1 : 0 ≤ᵐ[pathLaw ρ ν₀ h] (pathLaw ρ ν₀ h)[U | MeasurableSpace.comap X inferInstance] :=
    condExp_nonneg (ae_of_all _ fun ω => ENNReal.toReal_nonneg)
  have h2 : (pathLaw ρ ν₀ h)[U | MeasurableSpace.comap X inferInstance]
      ≤ᵐ[pathLaw ρ ν₀ h] fun _ => 1 := by
    have h3 := condExp_mono (m := MeasurableSpace.comap X inferInstance) hi (integrable_const 1)
      (ae_of_all (pathLaw ρ ν₀ h) fun ω => ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using hu1 (frestrictLe k ω)))
    rwa [condExp_const hX.comap_le] at h3
  let v : History H E k × S → ℝ≥0∞ := fun x => min (ENNReal.ofReal (g x)) 1
  have hv : Measurable v := hg.ennreal_ofReal.min measurable_const
  have h3 : (fun ω => (v (X ω)).toReal) =ᵐ[pathLaw ρ ν₀ h]
      (pathLaw ρ ν₀ h)[U | MeasurableSpace.comap X inferInstance] := by
    filter_upwards [h1, h2] with ω h4 h5
    have h6 : ((pathLaw ρ ν₀ h)[U | MeasurableSpace.comap X inferInstance]) ω = g (X ω) :=
      congrFun hgX ω
    rw [h6] at h4 h5 ⊢
    simp only [v]
    rw [min_eq_left (ENNReal.ofReal_le_one.2 h5), ENNReal.toReal_ofReal h4]
  have h4 : Projects (pathLaw ρ ν₀ h) X (u ∘ frestrictLe k) fun ω => v (X ω) :=
    projects_of_condExp hX hU (hv.comp hX) (fun ω => hu1 _) (fun ω => min_le_right _ _) h3
  exact (condExp_tailField_of_projects ρ ν₀ h k hu hu1 hv (fun x => min_le_right _ _) h4).symm.trans
    h3

end Tail

section CondIndep




theorem condIndep_of_condExp {Ω : Type*} {m' m₁ m₂ m₀ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (h12 : m' ≤ m₂) (hm₁ : m₁ ≤ m₀) (hm₂ : m₂ ≤ m₀)
    (h : ∀ t, MeasurableSet[m₁] t → μ⟦t | m₂⟧ =ᵐ[μ] μ⟦t | m'⟧) :
    CondIndep m' m₁ m₂ (h12.trans hm₂) μ := by
  rw [condIndep_iff _ _ _ _ hm₁ hm₂]
  intro t1 t2 ht1 ht2
  have h1 : Integrable (t1.indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const 1).indicator (hm₁ _ ht1)
  have h2 : Integrable (t2.indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const 1).indicator (hm₂ _ ht2)
  have h3 : (t1 ∩ t2).indicator (fun _ => (1 : ℝ)) =
      t2.indicator (t1.indicator fun _ => (1 : ℝ)) := by
    rw [Set.indicator_indicator, Set.inter_comm]
  have h4 : t2.indicator (μ⟦t1 | m'⟧) = μ⟦t1 | m'⟧ * t2.indicator fun _ => (1 : ℝ) := by
    funext ω
    by_cases hω : ω ∈ t2 <;> simp [hω]
  have h5 : μ[t2.indicator (t1.indicator fun _ => (1 : ℝ)) | m₂] =ᵐ[μ]
      t2.indicator (μ⟦t1 | m'⟧) := by
    refine (condExp_indicator h1 ht2).trans ?_
    filter_upwards [h t1 ht1] with ω hω
    by_cases hω2 : ω ∈ t2 <;> simp [hω2, hω]
  rw [h3]
  refine (condExp_condExp_of_le h12 hm₂).symm.trans ((condExp_congr_ae h5).trans ?_)
  rw [h4]
  refine condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp ?_ h2
  rw [← h4]
  exact integrable_condExp.indicator (hm₂ _ ht2)

variable {H E : Type u} {S : Type v} [MeasurableSpace H] [MeasurableSpace E] [MeasurableSpace S]
  [StandardBorelSpace H] [StandardBorelSpace E]

instance standardBorel_label (k : ℕ) : StandardBorelSpace (Label H E k) := by
  cases k
  · exact inferInstanceAs (StandardBorelSpace H)
  · exact inferInstanceAs (StandardBorelSpace E)

variable [Nonempty E] [StandardBorelSpace S] [Nonempty S]
  (ρ : (k : ℕ) → Kernel (History H E k) (S × E × S)) [∀ k, IsMarkovKernel (ρ k)]
  (ν₀ : Kernel (History H E 0) S) [IsMarkovKernel ν₀]



theorem condIndep_tailField (h : H) (k : ℕ) :
    CondIndep
      (MeasurableSpace.comap (fun ω : Path H E S => (history k ω, latent k ω)) inferInstance)
      (MeasurableSpace.comap (frestrictLe k) inferInstance) (tailField H E S k)
      ((measurable_history k).prodMk (measurable_latent k)).comap_le (pathLaw ρ ν₀ h) := by
  have h1 : MeasurableSpace.comap (fun ω : Path H E S => (history k ω, latent k ω)) inferInstance ≤
      tailField H E S k :=
    (((adapted_history k).mono ((le_iSup (fun N => observed H E S N) k).trans le_sup_left)
      le_rfl).prodMk (measurable_latent_tailField le_rfl)).comap_le
  refine condIndep_of_condExp h1 (measurable_frestrictLe k).comap_le (tailField_le H E S k) ?_
  rintro t ⟨s, hs, rfl⟩
  have h2 := condExp_tailField ρ ν₀ h k (u := s.indicator fun _ => 1)
    (measurable_const.indicator hs) fun z => by by_cases hz : z ∈ s <;> simp [hz]
  have h3 : (fun ω : Path H E S => (s.indicator (fun _ => (1 : ℝ≥0∞)) (frestrictLe k ω)).toReal) =
      (frestrictLe k ⁻¹' s).indicator fun _ => (1 : ℝ) := by
    funext ω
    by_cases hω : frestrictLe k ω ∈ s
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (Set.mem_preimage.2 hω), ENNReal.toReal_one]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (s := frestrictLe k ⁻¹' s) hω,
        ENNReal.toReal_zero]
  rw [h3] at h2
  exact h2



theorem condIndepFun_latent (h : H) (k : ℕ) :
    CondIndepFun
      (MeasurableSpace.comap
        (fun ω : Path H E S => (history (k + 1) ω, latent (k + 1) ω)) inferInstance)
      ((measurable_history (k + 1)).prodMk (measurable_latent (k + 1))).comap_le (latent k)
      (fun ω (i : ℕ) => (draw (k + 1 + i) ω, latent (k + 1 + i + 1) ω)) (pathLaw ρ ν₀ h) := by
  rw [condIndepFun_iff_condIndep]
  refine condIndep_of_condIndep_of_le_right (condIndep_of_condIndep_of_le_left
    (condIndep_tailField ρ ν₀ h (k + 1)) ?_) ?_
  · have h1 : Measurable[MeasurableSpace.comap (frestrictLe (k + 1)) inferInstance]
        (frestrictLe (k + 1) : Path H E S → _) := Measurable.of_comap_le le_rfl
    have h2 : Measurable fun z : Prefix H E S (k + 1) =>
        (z ⟨k, Finset.mem_Iic.mpr (Nat.le_succ k)⟩).2 := (measurable_pi_apply _).snd
    exact (h2.comp h1).comap_le
  · have h1 : ∀ i, Measurable[tailField H E S (k + 1)]
        fun ω : Path H E S => (draw (k + 1 + i) ω, latent (k + 1 + i + 1) ω) := fun i =>
      ((measurable_pi_apply (k + 1 + i)).comp (measurable_observations_tailField (k + 1))).prodMk
        (measurable_latent_tailField (by omega))
    let := tailField H E S (k + 1)
    exact (Measurable.of_eval h1).comap_le

end CondIndep

section Reverse

variable {H E : Type u} {S : Type v} [MeasurableSpace H] [MeasurableSpace E] [MeasurableSpace S]
  [StandardBorelSpace E] [Nonempty E] [StandardBorelSpace S] [Nonempty S]
  {ρ : (k : ℕ) → Kernel (History H E k) (S × E × S)} [∀ k, IsMarkovKernel (ρ k)]
  {ν : (k : ℕ) → Kernel (History H E k) S} [∀ k, IsMarkovKernel (ν k)]
  {q : (k : ℕ) → Kernel (History H E k) E} [∀ k, IsMarkovKernel (q k)]
  (hν : ∀ k, (ρ k).fst = ν k)
  (hq : ∀ k, (ρ k).snd = q k ⊗ₖ (ν (k + 1)).comap append measurable_append)

include hν hq

 
theorem condExp_latent_tailField (h : H) (k : ℕ) (D : Kernel S E) [IsMarkovKernel D]
    {A : Set E} (hA : MeasurableSet A) (hb : Barycentric (ρ k) fun s => D s A) :
    (fun ω => (D (latent (k + 1) ω) A).toReal) =ᵐ[pathLaw ρ (ν 0) h]
      (pathLaw ρ (ν 0) h)[fun ω => (D (latent k ω) A).toReal | tailField H E S (k + 1)] := by
  have hu := D.measurable_coe hA
  have hs : HasCondDistrib (fun ω => (draw k ω, latent (k + 1) ω))
      (fun ω => ((history k ω, latent k ω), latent k ω))
      ((ρ k).condKernel.comap (Prod.fst : (History H E k × S) × S → History H E k × S)
        (by fun_prop)) (pathLaw ρ (ν 0) h) :=
    hasCondDistrib_step ρ (ν 0) h k (f := fun z => ((summary k z).1, (summary k z).1.2))
      ((measurable_summary k).fst.prodMk (measurable_summary k).fst.snd) fun z => rfl
  have hp := transition_project measurable_append hu hb (fun _ _ => rfl) hs
    (path_triple hν hq h k)
  have he : (fun ω : Path H E S => (append (history k ω, draw k ω), latent (k + 1) ω)) =
      fun ω => (history (k + 1) ω, latent (k + 1) ω) :=
    funext fun ω => by rw [history_succ]
  rw [he] at hp
  exact condExp_tailField_of_projects ρ (ν 0) h (k + 1)
    (u := fun z => D (z ⟨k, Finset.mem_Iic.mpr (Nat.le_succ k)⟩).2 A)
    (hu.comp (measurable_pi_apply _).snd) (fun z => prob_le_one D A _)
    (v := fun x => D x.2 A) (hu.comp measurable_snd) (fun x => prob_le_one D A _) hp

end Reverse

end CovarianceLoss.TraceClass

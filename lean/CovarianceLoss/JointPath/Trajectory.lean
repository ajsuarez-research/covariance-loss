import CovarianceLoss.JointPath.Transition
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

open MeasureTheory ProbabilityTheory Preorder
open scoped ENNReal

namespace CovarianceLoss.JointPath

universe u v

abbrev History (H E : Type u) (k : ℕ) := H × (Fin k → E)

abbrev Label (H E : Type u) (k : ℕ) : Type u := Nat.casesOn k H (fun _ ↦ E)

instance labelSpace (H E : Type u) [mH : MeasurableSpace H] [mE : MeasurableSpace E] (k : ℕ) :
    MeasurableSpace (Label H E k) :=
  Nat.casesOn (motive := fun n ↦ MeasurableSpace (Label H E n)) k mH (fun _ ↦ mE)

abbrev State (H E : Type u) (S : Type v) (i : ℕ) := Label H E i × S
abbrev Path (H E : Type u) (S : Type v) := (i : ℕ) → State H E S i
abbrev Prefix (H E : Type u) (S : Type v) (k : ℕ) := (i : Finset.Iic k) → State H E S i

variable {H E : Type u} {S : Type v} [MeasurableSpace H] [MeasurableSpace E] [MeasurableSpace S]

def start (h : H) : History H E 0 := (h, Fin.elim0)

def append {k : ℕ} (z : History H E k × E) : History H E (k + 1) :=
  (z.1.1, Fin.snoc (α := fun _ ↦ E) z.1.2 z.2)

def history (k : ℕ) (ω : Path H E S) : History H E k :=
  ((ω 0).1, fun i ↦ (ω (i.val + 1)).1)

def latent (k : ℕ) (ω : Path H E S) : S := (ω k).2

def draw (k : ℕ) (ω : Path H E S) : E := (ω (k + 1)).1

def summary (k : ℕ) (z : Prefix H E S k) : (History H E k × S) × S :=
  let z₀ := z ⟨0, Finset.mem_Iic.mpr (Nat.zero_le k)⟩
  let h : History H E k := (z₀.1, fun i ↦ (z ⟨i.val + 1, Finset.mem_Iic.mpr i.isLt⟩).1)
  ((h, (z ⟨k, Finset.mem_Iic.mpr le_rfl⟩).2), z₀.2)

@[fun_prop] theorem measurable_start : Measurable (start : H → History H E 0) :=
  measurable_id.prodMk measurable_const

@[fun_prop] theorem measurable_append {k : ℕ} :
    Measurable (append : History H E k × E → History H E (k + 1)) := by
  refine measurable_fst.fst.prodMk (Measurable.of_eval fun i ↦ ?_)
  cases i using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact measurable_snd
  | cast i => simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply i).comp measurable_fst.snd

@[fun_prop] theorem measurable_history (k : ℕ) :
    Measurable (history k : Path H E S → _) :=
  (measurable_pi_apply 0).fst.prodMk (Measurable.of_eval fun i ↦
    (measurable_pi_apply (i.val + 1)).fst)

@[fun_prop] theorem measurable_latent (k : ℕ) : Measurable (latent k : Path H E S → _) :=
  (measurable_pi_apply k).snd

@[fun_prop] theorem measurable_draw (k : ℕ) : Measurable (draw k : Path H E S → _) :=
  (measurable_pi_apply (k + 1)).fst

@[fun_prop] theorem measurable_summary (k : ℕ) :
    Measurable (summary k : Prefix H E S k → _) := by
  unfold summary
  dsimp only
  fun_prop

omit [MeasurableSpace H] [MeasurableSpace E] [MeasurableSpace S] in
theorem history_succ (k : ℕ) (ω : Path H E S) :
    history (k + 1) ω = append (history k ω, draw k ω) := by
  refine Prod.ext rfl (funext fun i ↦ ?_)
  cases i using Fin.lastCases with
  | last => simp only [append, Fin.snoc_last]; rfl
  | cast i => simp only [append, Fin.snoc_castSucc]; rfl

theorem initial_marginal {T : ℕ → Type*} [∀ n, MeasurableSpace (T n)]
    (p : Measure (T 0)) (κ : (k : ℕ) → Kernel ((i : Finset.Iic k) → T i) (T (k + 1)))
    [∀ k, IsMarkovKernel (κ k)] :
    (Kernel.trajMeasure p κ).map (fun ω ↦ ω 0) = p := by
  let e := MeasurableEquiv.piUnique (fun i : Finset.Iic (0 : ℕ) ↦ T i)
  change (Kernel.trajMeasure p κ).map (e ∘ frestrictLe 0) = p
  rw [← Measure.map_map e.measurable (measurable_frestrictLe 0), Kernel.trajMeasure,
    Measure.map_comp _ _ (measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self, Measure.id_comp, e.map_map_symm]

variable [StandardBorelSpace E] [Nonempty E] [StandardBorelSpace S] [Nonempty S]
  (ρ : (k : ℕ) → Kernel (History H E k) (S × E × S)) [∀ k, IsMarkovKernel (ρ k)]

noncomputable def step (k : ℕ) : Kernel (Prefix H E S k) (State H E S (k + 1)) :=
  ((ρ k).condKernel.comap (Prod.fst : (History H E k × S) × S → History H E k × S)
    (by fun_prop)).comap (summary k) (measurable_summary k)

instance step_markov (k) : IsMarkovKernel (step ρ k) := by
  unfold step
  infer_instance

variable (ν₀ : Kernel (History H E 0) S)

noncomputable def initial : Kernel H (State H E S 0) :=
  Kernel.id ×ₖ ν₀.comap start measurable_start

variable [IsMarkovKernel ν₀]

instance initial_markov : IsMarkovKernel (initial ν₀) := by
  unfold initial
  infer_instance

noncomputable def pathLaw : Kernel H (Path H E S) :=
  Kernel.traj (X := State H E S) (step ρ) 0 ∘ₖ
    (initial ν₀).map (MeasurableEquiv.piUnique (fun i : Finset.Iic (0 : ℕ) ↦ State H E S i)).symm

instance pathLaw_markov : IsMarkovKernel (pathLaw ρ ν₀) := by
  unfold pathLaw
  have := Kernel.IsMarkovKernel.map (initial ν₀)
    (MeasurableEquiv.piUnique (fun i : Finset.Iic (0 : ℕ) ↦ State H E S i)).symm.measurable
  infer_instance

omit [IsMarkovKernel ν₀] in
theorem pathLaw_apply (h : H) :
    pathLaw ρ ν₀ h = Kernel.trajMeasure (X := State H E S) (initial ν₀ h) (step ρ) := by
  rw [pathLaw, Kernel.comp_apply, Kernel.map_apply _
    (MeasurableEquiv.piUnique (fun i : Finset.Iic (0 : ℕ) ↦ State H E S i)).symm.measurable,
    Kernel.trajMeasure]

theorem path_initial (h : H) :
    (pathLaw ρ ν₀ h).map (fun ω ↦ ω 0) = (ν₀ (start h)).map (Prod.mk h) := by
  rw [pathLaw_apply, initial_marginal, initial, Kernel.prod_apply, Kernel.id_apply,
    Kernel.comap_apply, Measure.dirac_prod]

theorem path_step (h : H) (k : ℕ) :
    HasCondDistrib (fun ω ↦ (draw k ω, latent (k + 1) ω))
      (fun ω ↦ ((history k ω, latent k ω), latent 0 ω))
      ((ρ k).condKernel.comap (Prod.fst : (History H E k × S) × S → History H E k × S)
        (by fun_prop)) (pathLaw ρ ν₀ h) := by
  have hs : HasCondDistrib (fun ω ↦ ω (k + 1)) (frestrictLe k) (step ρ k) (pathLaw ρ ν₀ h) := by
    rw [pathLaw_apply]
    exact ⟨((measurable_frestrictLe k).prodMk (measurable_pi_apply _)).aemeasurable,
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm⟩
  unfold step at hs
  exact HasCondDistrib.comp_right hs

theorem path_initial_history (h : H) :
    (pathLaw ρ ν₀ h).map (history 0) = Measure.dirac (start h) := by
  have he : (history 0 : Path H E S → _) =
      (start ∘ (Prod.fst : H × S → H)) ∘ (fun ω ↦ ω 0) := by
    funext ω
    exact Prod.ext rfl (Subsingleton.elim _ _)
  rw [he, ← Measure.map_map (measurable_start.comp measurable_fst) (measurable_pi_apply 0),
    path_initial, Measure.map_map (measurable_start.comp measurable_fst) measurable_prodMk_left]
  simp [Function.comp_def]

theorem path_initial_latent (h : H) :
    (pathLaw ρ ν₀ h).map (latent 0) = ν₀ (start h) := by
  change (pathLaw ρ ν₀ h).map (Prod.snd ∘ (fun ω ↦ ω 0)) = _
  rw [← Measure.map_map measurable_snd (measurable_pi_apply 0),
    path_initial, Measure.map_map measurable_snd measurable_prodMk_left]
  exact Measure.map_id

theorem initial_conditional (h : H) :
    HasCondDistrib (latent 0) (history 0) ν₀ (pathLaw ρ ν₀ h) := by
  refine ⟨((measurable_history 0).prodMk (measurable_latent 0)).aemeasurable, ?_⟩
  let g : H × S → History H E 0 × S := fun p ↦ (start p.1, p.2)
  have hg : Measurable g := (measurable_start.comp measurable_fst).prodMk measurable_snd
  have he : (fun ω : Path H E S ↦ (history 0 ω, latent 0 ω)) = g ∘ (fun ω ↦ ω 0) := by
    funext ω
    exact Prod.ext (Prod.ext rfl (Subsingleton.elim _ _)) rfl
  rw [he, ← Measure.map_map hg (measurable_pi_apply 0), path_initial,
    Measure.map_map hg measurable_prodMk_left, path_initial_history, Measure.dirac_compProd]
  rfl

end CovarianceLoss.JointPath

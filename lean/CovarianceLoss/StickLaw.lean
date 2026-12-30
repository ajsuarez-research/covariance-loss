import CovarianceLoss.StickMeasure
import Mathlib.Probability.Kernel.Representation

open MeasureTheory ProbabilityTheory Filter Topology Function
open scoped ENNReal unitInterval

namespace CovarianceLoss.Dirichlet

variable {E : Type*} [MeasurableSpace E]

theorem iid_shift (ν : Measure (ℝ × E)) [IsProbabilityMeasure ν] :
    (Measure.infinitePi (fun _ : ℕ ↦ ν)).map shiftDraws =
      Measure.infinitePi (fun _ : ℕ ↦ ν) :=
  (Agreement.Probability.measurePreserving_leftShift ν).map_eq

theorem iid_first_tail (ν : Measure (ℝ × E)) [IsProbabilityMeasure ν] :
    let P := Measure.infinitePi (fun _ : ℕ ↦ ν)
    P.map (fun ω ↦ (ω 0, stick (shiftDraws ω))) = ν.prod (P.map stick) := by
  intro P
  have hi : iIndepFun (fun i (ω : ℕ → ℝ × E) ↦ ω i) P :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) (P := fun _ : ℕ ↦ ν) (by fun_prop)
  have hd : Disjoint ({0} : Set ℕ) (Set.Ioi 0) := by simp
  have ht := hi.indepFun_set _ _ hd (fun i ↦ measurable_pi_apply i)
  let a := fun u : ({0} : Set ℕ) → ℝ × E ↦ u ⟨0, rfl⟩
  let b := fun v : Set.Ioi (0 : ℕ) → ℝ × E ↦ stick (fun i ↦ v ⟨i + 1, Nat.succ_pos i⟩)
  have ha : Measurable a := measurable_pi_apply _
  have hb : Measurable b := by
    unfold b
    apply measurable_stick.comp
    exact Measurable.of_eval fun i ↦ measurable_pi_apply (⟨i + 1, Nat.succ_pos i⟩ : Set.Ioi (0 : ℕ))
  have hind : IndepFun (fun ω ↦ ω 0) (fun ω ↦ stick (shiftDraws ω)) P := ht.comp ha hb
  have h₀ : P.map (fun ω ↦ ω 0) = ν :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) 0
  have hs : P.map shiftDraws = P := iid_shift ν
  have he : P.map (fun ω ↦ stick (shiftDraws ω)) = P.map stick := by
    exact (Measure.map_map measurable_stick measurable_shiftDraws (μ := P)).symm.trans
      (congrArg (Measure.map stick) hs)
  refine (hind.map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
    (measurable_stick.comp measurable_shiftDraws).aemeasurable).trans ?_
  rw [h₀]
  exact congrArg (Measure.prod ν) he

theorem beta_open_interval (s t : ℝ) : ∀ᵐ r ∂betaMeasure s t, 0 < r ∧ r < 1 := by
  have hm : Measurable (betaPDF s t) := (measurable_betaPDFReal _ _).ennreal_ofReal
  rw [betaMeasure, ae_withDensity_iff hm]
  filter_upwards with r hr
  exact ⟨lt_of_not_ge fun h ↦ hr (betaPDF_eq_zero_of_nonpos h),
    lt_of_not_ge fun h ↦ hr (betaPDF_eq_zero_of_one_le h)⟩

noncomputable def refresh (p : (ℝ × E) × ProbabilityMeasure E) : ProbabilityMeasure E :=
  combine p.1.1 p.2 (atom p.1.2)

theorem measurable_refresh : Measurable (refresh (E := E)) :=
  measurable_combine measurable_fst.fst measurable_snd (measurable_atom.comp measurable_fst.snd)

noncomputable def stickLaw (s : ℝ) (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q] :
    Measure (ProbabilityMeasure E) :=
  let := isProbabilityMeasureBeta hs (by norm_num : (0 : ℝ) < 1)
  (Measure.infinitePi (fun _ : ℕ ↦ (betaMeasure s 1).prod q)).map stick

instance stickLaw_probability (s : ℝ) (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q] :
    IsProbabilityMeasure (stickLaw s hs q) := by
  let := isProbabilityMeasureBeta hs (by norm_num : (0 : ℝ) < 1)
  refine ⟨?_⟩
  unfold stickLaw
  rw [Measure.map_apply measurable_stick MeasurableSet.univ, Set.preimage_univ, measure_univ]

theorem stickLaw_refresh {s : ℝ} (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q] :
    (((betaMeasure s 1).prod q).prod (stickLaw s hs q)).map refresh = stickLaw s hs q := by
  let := isProbabilityMeasureBeta hs (by norm_num : (0 : ℝ) < 1)
  let ν := (betaMeasure s 1).prod q
  let P := Measure.infinitePi (fun _ : ℕ ↦ ν)
  have hm : P.map (fun ω ↦ (ω 0).1) = betaMeasure s 1 := by
    have h₀ : P.map (fun ω ↦ ω 0) = ν := Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) 0
    refine (Measure.map_map measurable_fst (show Measurable (fun ω : ℕ → ℝ × E ↦ ω 0)
      from measurable_pi_apply 0) (μ := P)).symm.trans ?_
    rw [h₀]
    exact Measure.fst_prod
  have hw : ∀ᵐ ω ∂P, (ω 0).1 < 1 := by
    have h : ∀ᵐ r ∂P.map (fun ω ↦ (ω 0).1), r < 1 := by
      rw [hm]
      exact (beta_open_interval _ _).mono fun _ hx ↦ hx.2
    exact ae_of_ae_map (measurable_pi_apply 0).fst.aemeasurable h
  change (ν.prod (P.map stick)).map refresh = P.map stick
  have hm' : Measurable (fun ω : ℕ → ℝ × E ↦ (ω 0, stick (shiftDraws ω))) :=
    (measurable_pi_apply 0).prodMk (measurable_stick.comp measurable_shiftDraws)
  rw [← iid_first_tail ν, Measure.map_map measurable_refresh hm']
  apply Measure.map_congr
  filter_upwards [stick_recursion (iid_shift ν) hw] with ω hω
  exact hω.symm

theorem measurable_iid {A F : Type*} [MeasurableSpace A] [MeasurableSpace F]
    [StandardBorelSpace F] [Nonempty F] (κ : Kernel A F) [IsMarkovKernel κ] :
    Measurable fun a ↦ Measure.infinitePi (fun _ : ℕ ↦ κ a) := by
  obtain ⟨f, hf, hl⟩ := κ.exists_measurable_map_eq_unitInterval
  let P₀ := Measure.infinitePi (fun _ : ℕ ↦ (volume : Measure I))
  let g : A × (ℕ → I) → ℕ → F := fun p i ↦ f p.1 (p.2 i)
  have hg : Measurable g := Measurable.of_eval fun i ↦ hf.comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  let K := (Kernel.id ×ₖ Kernel.const A P₀).map g
  have he (a : A) : K a = Measure.infinitePi (fun _ : ℕ ↦ κ a) := by
    have hm : Measurable (f a) := hf.comp measurable_prodMk_left
    simp only [K, Kernel.map_apply _ hg, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod]
    rw [Measure.map_map hg measurable_prodMk_left]
    change P₀.map (fun x i ↦ f a (x i)) = _
    exact (Measure.infinitePi_map_pi (fun _ : ℕ ↦ (volume : Measure I))
      (f := fun _ ↦ f a) (fun _ ↦ hm)).trans (by simp only [hl])
  simp_rw [← he]
  exact K.measurable

theorem measurable_stickLaw [StandardBorelSpace E] [Nonempty E] {s : ℝ} (hs : 0 < s) :
    Measurable fun q : ProbabilityMeasure E ↦ stickLaw s hs (q : Measure E) := by
  let := isProbabilityMeasureBeta hs (by norm_num : (0 : ℝ) < 1)
  let κ := Kernel.const (ProbabilityMeasure E) (betaMeasure s 1) ×ₖ evaluation E
  have hm := (Measure.measurable_map stick measurable_stick).comp (measurable_iid κ)
  simpa only [Function.comp_def, κ, Kernel.prod_apply, Kernel.const_apply, evaluation_apply,
    stickLaw] using hm

end CovarianceLoss.Dirichlet

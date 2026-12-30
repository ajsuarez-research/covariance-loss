import CovarianceLoss.FixedKernel.RowDirichlet









namespace CovarianceLoss.FixedKernel

open MeasureTheory ProbabilityTheory
open CovarianceLoss.Dirichlet
open scoped ENNReal

section Draw

variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

 
theorem compProd_eq_map_prod (μ : Measure A) [IsProbabilityMeasure μ] (κ : Kernel A C)
    [IsMarkovKernel κ] (ν : Measure B) [IsProbabilityMeasure ν] {g : A × B → C}
    (hg : Measurable g) (h : ∀ a, ν.map (fun b => g (a, b)) = κ a) :
    μ ⊗ₘ κ = (μ.prod ν).map fun p => (p.1, g p) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hm : Measurable fun p : A × B => (p.1, g p) := measurable_fst.prodMk hg
  have hfm : Measurable fun p : A × B => f (p.1, g p) := hf.comp hm
  rw [Measure.lintegral_compProd hf, lintegral_map hf hm, lintegral_prod _ hfm.aemeasurable]
  refine lintegral_congr fun a => ?_
  have h1 : Measurable fun c : C => f (a, c) := hf.comp measurable_prodMk_left
  have h2 : Measurable fun b : B => g (a, b) := hg.comp measurable_prodMk_left
  rw [← h a, lintegral_map h1 h2]

 
theorem map_pair_infinitePi (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure B)
    [IsProbabilityMeasure ν] :
    ((Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => ν)).map
        (fun p j => (p.1 j, p.2 j)) = Measure.infinitePi fun _ : ℕ => μ.prod ν := by
  have hm : Measurable fun (p : (ℕ → A) × (ℕ → B)) (j : ℕ) => (p.1 j, p.2 j) :=
    Measurable.of_eval fun j => ((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd)
  refine Measure.eq_infinitePi_generateFrom
    (C := fun _ => Set.image2 (· ×ˢ ·) {s : Set A | MeasurableSet s} {s : Set B | MeasurableSet s})
    (fun _ => generateFrom_prod) (fun _ => isPiSystem_prod) fun s t ht => ?_
  choose! u hu v hv ht using ht
  have h1 : Set.pi (s : Set ℕ) t = Set.pi s fun i => u i ×ˢ v i :=
    Set.pi_congr rfl fun i hi => (ht i hi).symm
  have h2 : (fun (p : (ℕ → A) × (ℕ → B)) (j : ℕ) => (p.1 j, p.2 j)) ⁻¹'
      (Set.pi (s : Set ℕ) fun i => u i ×ˢ v i) = Set.pi (s : Set ℕ) u ×ˢ Set.pi (s : Set ℕ) v := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod]
    exact ⟨fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩,
      fun h i hi => ⟨h.1 i hi, h.2 i hi⟩⟩
  have h3 : MeasurableSet (Set.pi (s : Set ℕ) fun i => u i ×ˢ v i) :=
    .pi s.countable_toSet fun i hi => (hu i hi).prod (hv i hi)
  rw [h1, Measure.map_apply hm h3, h2, Measure.prod_prod, Measure.infinitePi_pi _ hu,
    Measure.infinitePi_pi _ hv, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [← ht i hi, ← Measure.prod_prod]

variable [StandardBorelSpace C] [Nonempty C] (κ : Kernel A C) [IsMarkovKernel κ]

omit [StandardBorelSpace C] [Nonempty C] [IsMarkovKernel κ] in
theorem map_sampler_rows {g : A → unitInterval → C} (hg : Measurable (Function.uncurry g))
    (hl : ∀ a, (volume : Measure unitInterval).map (g a) = κ a) (z : ℕ → A) :
    (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)).map
        (fun u j => g (z j) (u j)) = Measure.infinitePi fun j => κ (z j) := by
  have h := Measure.infinitePi_map_pi (fun _ : ℕ => (volume : Measure unitInterval))
    (f := fun j => g (z j)) fun j => hg.comp measurable_prodMk_left
  simpa only [hl] using h

omit [StandardBorelSpace C] [Nonempty C] in
theorem measurable_sampler_rows {g : A → unitInterval → C} (hg : Measurable (Function.uncurry g)) :
    Measurable fun p : (ℕ → A) × (ℕ → unitInterval) => fun j => g (p.1 j) (p.2 j) := by
  refine Measurable.of_eval fun j => ?_
  have h1 : Measurable fun p : (ℕ → A) × (ℕ → unitInterval) => (p.1 j, p.2 j) :=
    ((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd)
  exact hg.comp h1

theorem measurable_rows : Measurable fun z : ℕ → A => Measure.infinitePi fun j => κ (z j) := by
  obtain ⟨g, hg, hl⟩ := κ.exists_measurable_map_eq_unitInterval
  let P₀ := Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)
  let G : (ℕ → A) × (ℕ → unitInterval) → ℕ → C := fun p j => g (p.1 j) (p.2 j)
  have hG : Measurable G := measurable_sampler_rows hg
  let κ' := (Kernel.id ×ₖ Kernel.const (ℕ → A) P₀).map G
  have h (z : ℕ → A) : κ' z = Measure.infinitePi fun j => κ (z j) := by
    simp only [κ', Kernel.map_apply _ hG, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod]
    rw [Measure.map_map hG measurable_prodMk_left]
    exact map_sampler_rows κ hg hl z
  simp_rw [← h]
  exact κ'.measurable

 
noncomputable def drawRows : Kernel (ℕ → A) (ℕ → C) :=
  ⟨fun z => Measure.infinitePi fun j => κ (z j), measurable_rows κ⟩

theorem drawRows_apply (z : ℕ → A) : drawRows κ z = Measure.infinitePi fun j => κ (z j) := rfl

instance isMarkovKernel_drawRows : IsMarkovKernel (drawRows κ) :=
  ⟨fun z => by rw [drawRows_apply]; infer_instance⟩

 
theorem map_pair_drawRows (μ : Measure A) [IsProbabilityMeasure μ] :
    ((Measure.infinitePi fun _ : ℕ => μ) ⊗ₘ drawRows κ).map (fun p j => (p.1 j, p.2 j)) =
      Measure.infinitePi fun _ : ℕ => μ ⊗ₘ κ := by
  obtain ⟨g, hg, hl⟩ := κ.exists_measurable_map_eq_unitInterval
  set P₀ := Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval) with hP₀
  have hG := measurable_sampler_rows hg
  have h1 : (Measure.infinitePi fun _ : ℕ => μ) ⊗ₘ drawRows κ =
      ((Measure.infinitePi fun _ : ℕ => μ).prod P₀).map
        fun p => (p.1, fun j => g (p.1 j) (p.2 j)) :=
    compProd_eq_map_prod _ _ _ hG (map_sampler_rows κ hg hl)
  have h2 : μ ⊗ₘ κ = (μ.prod volume).map fun p => (p.1, g p.1 p.2) :=
    compProd_eq_map_prod _ _ _ hg hl
  have hpair : Measurable fun (p : (ℕ → A) × (ℕ → C)) (j : ℕ) => (p.1 j, p.2 j) :=
    Measurable.of_eval fun j => ((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd)
  have hpair' : Measurable fun (p : (ℕ → A) × (ℕ → unitInterval)) (j : ℕ) => (p.1 j, p.2 j) :=
    Measurable.of_eval fun j => ((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd)
  have hstep : Measurable fun p : A × unitInterval => (p.1, g p.1 p.2) := measurable_fst.prodMk hg
  have hstep' : Measurable fun (r : ℕ → A × unitInterval) (j : ℕ) => ((r j).1, g (r j).1 (r j).2) :=
    Measurable.of_eval fun j => hstep.comp (measurable_pi_apply j)
  have h3 := map_pair_infinitePi μ (volume : Measure unitInterval)
  have h4 := Measure.infinitePi_map_pi (fun _ : ℕ => μ.prod (volume : Measure unitInterval))
    (f := fun _ p => (p.1, g p.1 p.2)) fun _ => hstep
  rw [h1, h2, Measure.map_map hpair (measurable_fst.prodMk hG), ← h4, ← h3,
    Measure.map_map hstep' hpair']
  rfl

end Draw

section Push

variable {E S : Type*} [MeasurableSpace E] [MeasurableSpace S]

 
theorem stick_map {f : E → S} (hf : Measurable f) (ω : ℕ → ℝ × E) :
    stick (fun j => ((ω j).1, f (ω j).2)) = pushProbability hf (stick ω) := by
  have h1 : rawStick (fun j => ((ω j).1, f (ω j).2)) = (rawStick ω).map f := by
    ext s hs
    rw [Measure.map_apply hf hs, rawStick_apply _ hs, rawStick_apply _ (hf hs)]
    refine tsum_congr fun k => ?_
    rw [Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (hf hs)]
    rfl
  have h2 : rawStick (fun j => ((ω j).1, f (ω j).2)) Set.univ = rawStick ω Set.univ := by
    rw [h1, Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ]
  refine Subtype.ext ?_
  change (stick (fun j => ((ω j).1, f (ω j).2)) : Measure S) = (stick ω : Measure E).map f
  by_cases h : rawStick ω Set.univ = 1
  · rw [stick_eq h, stick_eq (h2.trans h), h1]
  · have h3 : (stick ω : Measure E) = Measure.dirac (ω 0).2 := by simp [stick, h]
    have h4 : (stick (fun j => ((ω j).1, f (ω j).2)) : Measure S) =
        Measure.dirac (f (ω 0).2) := by simp [stick, h2, h]
    rw [h3, h4, Measure.map_dirac' hf]

end Push

end CovarianceLoss.FixedKernel

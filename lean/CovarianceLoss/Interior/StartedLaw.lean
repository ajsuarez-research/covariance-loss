import CovarianceLoss.ContinuationPrefix
import CovarianceLoss.Interior.Occupation











namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath
open scoped ENNReal Topology

universe u

section Started

variable {E : Type u} [MeasurableSpace E] {n : ℕ}



noncomputable def startedLaw (x : Fin n → E) (μ : Measure (ℕ → E)) : Measure (ℕ → E) :=
  μ.map (joinedPath x)

variable (x : Fin n → E) (μ : Measure (ℕ → E)) [IsProbabilityMeasure μ]

instance isProbabilityMeasure_startedLaw : IsProbabilityMeasure (startedLaw x μ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_joinedPath_right x).aemeasurable).2
    inferInstance

theorem map_prefix_startedLaw : (startedLaw x μ).map (samplePrefix n) = Measure.dirac x := by
  rw [startedLaw, Measure.map_map (measurable_samplePrefix n) (measurable_joinedPath_right x),
    show samplePrefix n ∘ joinedPath x = fun _ => x from funext (samplePrefix_joinedPath_self x),
    Measure.map_const, measure_univ, one_smul]

omit [IsProbabilityMeasure μ] in
theorem integral_startedLaw {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : (ℕ → E) → F}
    (hg : StronglyMeasurable g) :
    ∫ ω, g ω ∂(startedLaw x μ) = ∫ y, g (joinedPath x y) ∂μ :=
  integral_map (measurable_joinedPath_right x).aemeasurable hg.aestronglyMeasurable

omit [IsProbabilityMeasure μ] in
theorem real_startedLaw {S : Set (ℕ → E)} (hS : MeasurableSet S) :
    (startedLaw x μ).real S = μ.real {y | joinedPath x y ∈ S} := by
  rw [measureReal_def, measureReal_def, startedLaw,
    Measure.map_apply (measurable_joinedPath_right x) hS]
  rfl

variable {x μ}

omit [IsProbabilityMeasure μ] in
 
theorem drawsFrom_startedLaw {κ : ∀ m, Kernel (Fin m → E) E}
    (h : ∀ k, HasCondDistrib (fun y : ℕ → E => y k)
      (fun y => samplePrefix (n + k) (joinedPath x y)) (κ (n + k)) μ) :
    DrawsFrom (startedLaw x μ) κ n := by
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨(measurable_prefix_pair (n + k)).aemeasurable, ?_⟩
  have h1 := (h k).map_eq
  have h2 : (fun ω : ℕ → E => (samplePrefix (n + k) ω, ω (n + k))) ∘ joinedPath x =
      fun y => (samplePrefix (n + k) (joinedPath x y), y k) := by
    funext y
    simp only [Function.comp_def, joinedPath_tail]
  rw [startedLaw, Measure.map_map (measurable_prefix_pair _) (measurable_joinedPath_right x),
    Measure.map_map (measurable_samplePrefix _) (measurable_joinedPath_right x), h2]
  exact h1

variable (x)

 
theorem drawsFrom_started_external (P : Measure E) [IsProbabilityMeasure P] :
    DrawsFrom (startedLaw x (Measure.infinitePi fun _ : ℕ => P))
      (fun m => Kernel.const (Fin m → E) P) n := by
  refine drawsFrom_startedLaw fun k => ?_
  have h1 : (fun y : ℕ → E => samplePrefix (n + k) (joinedPath x y)) =
      (fun z : Fin k → E => Fin.append x z) ∘ samplePrefix k :=
    funext (HarmonicRule.prefix_joinedPath n k x)
  have hm : Measurable fun z : Fin k → E => Fin.append x z :=
    (measurable_fin_append n k).comp measurable_prodMk_left
  have h2 : HasCondDistrib (fun y : ℕ → E => y k) (samplePrefix k)
      ((Kernel.const (Fin (n + k) → E) P).comap _ hm) (Measure.infinitePi fun _ : ℕ => P) :=
    hasCondDistrib_next P k
  rw [h1]
  exact h2.comp_right

 
theorem drawsFrom_started_continuation [StandardBorelSpace E] [Nonempty E] {a : ℝ}
    (R : HarmonicRule E a) :
    DrawsFrom (startedLaw x (continuation (R.future n) x)) R.opinion n := by
  refine drawsFrom_startedLaw fun k => ?_
  have h1 : (fun y : ℕ → E => samplePrefix (n + k) (joinedPath x y)) =
      (fun z : History (Fin n → E) E k => Fin.append z.1 z.2) ∘ withStart x k :=
    funext (HarmonicRule.prefix_joinedPath n k x)
  rw [h1]
  exact (continuation_draw (R.future n) x k).comp_right

end Started

section Conditional

variable {E : Type u} [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P] {n : ℕ}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem stronglyMeasurable_startedMean (N : ℕ) {F : (Fin N → E) → G} (hF : StronglyMeasurable F) :
    StronglyMeasurable fun x : Fin n → E =>
      ∫ y, F (samplePrefix N (joinedPath x y)) ∂(Measure.infinitePi fun _ : ℕ => P) :=
  StronglyMeasurable.integral_prod_right' (ν := Measure.infinitePi fun _ : ℕ => P)
    (f := fun p : (Fin n → E) × (ℕ → E) => F (samplePrefix N (joinedPath p.1 p.2)))
    (hF.comp_measurable ((measurable_samplePrefix N).comp (measurable_joinedPath n)))

variable [CompleteSpace G]

 
theorem integral_integral_started (k : ℕ) {C : ℝ} : ∀ F : (Fin (n + k) → E) → G,
    StronglyMeasurable F → (∀ z, ‖F z‖ ≤ C) →
      ∫ ω, ∫ y, F (samplePrefix (n + k) (joinedPath (samplePrefix n ω) y))
          ∂(Measure.infinitePi fun _ : ℕ => P) ∂(Measure.infinitePi fun _ : ℕ => P) =
        ∫ ω, F (samplePrefix (n + k) ω) ∂(Measure.infinitePi fun _ : ℕ => P) := by
  induction k with
  | zero =>
    intro F _ _
    simp only [Nat.add_zero, samplePrefix_joinedPath_self, integral_const, probReal_univ, one_smul]
  | succ k ih =>
    intro F hF hC
    set g : (Fin (n + k) → E) → G := fun z => ∫ y, F (Fin.snoc (α := fun _ => E) z y) ∂P with hg
    have hgm : StronglyMeasurable g :=
      StronglyMeasurable.integral_prod_right' (ν := P)
        (f := fun p : (Fin (n + k) → E) × E => F (Fin.snoc (α := fun _ => E) p.1 p.2))
        (hF.comp_measurable (measurable_snoc (n + k)))
    have hgC (z : Fin (n + k) → E) : ‖g z‖ ≤ C := by
      have h := norm_integral_le_of_norm_le_const (μ := P)
        (f := fun y => F (Fin.snoc (α := fun _ => E) z y)) (ae_of_all _ fun y => hC _)
      rwa [probReal_univ, mul_one] at h
    have h1 := (drawsFrom_infinitePi P n).integral_succ (Nat.le_add_right n k) hF hC
    refine Eq.trans ?_ ((ih g hgm hgC).trans h1.symm)
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have h2 := (drawsFrom_started_external (samplePrefix n ω) P).integral_succ
      (Nat.le_add_right n k) hF hC
    have h3 := integral_startedLaw (samplePrefix n ω) (Measure.infinitePi fun _ : ℕ => P)
      (g := fun ω => F (samplePrefix (n + (k + 1)) ω))
      (hF.comp_measurable (measurable_samplePrefix _))
    refine h3.symm.trans (h2.trans ?_)
    exact integral_startedLaw (samplePrefix n ω) (Measure.infinitePi fun _ : ℕ => P)
      (g := fun ω => g (samplePrefix (n + k) ω)) (hgm.comp_measurable (measurable_samplePrefix _))



theorem condExp_external (k : ℕ) {F : (Fin (n + k) → E) → G} {C : ℝ}
    (hF : StronglyMeasurable F) (hC : ∀ z, ‖F z‖ ≤ C) :
    (Measure.infinitePi fun _ : ℕ => P)[fun ω => F (samplePrefix (n + k) ω) |
        prefixFiltration E n] =ᵐ[Measure.infinitePi fun _ : ℕ => P]
      fun ω => ∫ y, F (samplePrefix (n + k) (joinedPath (samplePrefix n ω) y))
        ∂(Measure.infinitePi fun _ : ℕ => P) := by
  set μ := Measure.infinitePi fun _ : ℕ => P with hμ
  have hS := stronglyMeasurable_startedMean P (n := n) (n + k) hF
  have hb (x : Fin n → E) : ‖∫ y, F (samplePrefix (n + k) (joinedPath x y)) ∂μ‖ ≤ C := by
    have h := norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun y => F (samplePrefix (n + k) (joinedPath x y))) (ae_of_all _ fun y => hC _)
    rwa [probReal_univ, mul_one] at h
  have hi : Integrable (fun ω => F (samplePrefix (n + k) ω)) μ :=
    Integrable.of_bound (hF.comp_measurable (measurable_samplePrefix _)).aestronglyMeasurable C
      (ae_of_all _ fun ω => hC _)
  have hi2 : Integrable (fun ω => ∫ y, F (samplePrefix (n + k)
      (joinedPath (samplePrefix n ω) y)) ∂μ) μ :=
    Integrable.of_bound (hS.comp_measurable (measurable_samplePrefix n)).aestronglyMeasurable C
      (ae_of_all _ fun ω => hb _)
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((prefixFiltration E).le n) hi
    (fun s _ _ => hi2.integrableOn) (fun s hs _ => ?_)
    (hS.comp_measurable (comap_measurable (samplePrefix n))).aestronglyMeasurable).symm
  obtain ⟨B, hB, rfl⟩ := hs
  have hr : Measurable fun z : Fin (n + k) → E => fun i : Fin n => z (Fin.castAdd k i) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have hBm : MeasurableSet ((fun z : Fin (n + k) → E => fun i : Fin n => z (Fin.castAdd k i)) ⁻¹'
      B) := hr hB
  have h1 := integral_integral_started P k (C := C)
    (((fun z : Fin (n + k) → E => fun i : Fin n => z (Fin.castAdd k i)) ⁻¹' B).indicator F)
    (hF.indicator hBm) fun z => (norm_indicator_le_norm_self _ _).trans (hC z)
  change ∫ ω in samplePrefix n ⁻¹' B, _ ∂μ = ∫ ω in samplePrefix n ⁻¹' B, _ ∂μ
  rw [← integral_indicator (measurable_samplePrefix n hB),
    ← integral_indicator (measurable_samplePrefix n hB)]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_)) (h1.trans
    (integral_congr_ae (ae_of_all _ fun ω => ?_)))
  · have h2 (y : ℕ → E) : (fun i : Fin n => samplePrefix (n + k)
        (joinedPath (samplePrefix n ω) y) (Fin.castAdd k i)) = samplePrefix n ω :=
      samplePrefix_joinedPath_self (samplePrefix n ω) y
    by_cases h : samplePrefix n ω ∈ B
    · have h3 (y : ℕ → E) : samplePrefix (n + k) (joinedPath (samplePrefix n ω) y) ∈
          (fun z : Fin (n + k) → E => fun i : Fin n => z (Fin.castAdd k i)) ⁻¹' B := by
        rw [Set.mem_preimage, h2]
        exact h
      simp only [Set.indicator_of_mem (h3 _)]
      rw [Set.indicator_of_mem (by exact h)]
    · have h3 (y : ℕ → E) : samplePrefix (n + k) (joinedPath (samplePrefix n ω) y) ∉
          (fun z : Fin (n + k) → E => fun i : Fin n => z (Fin.castAdd k i)) ⁻¹' B := by
        rw [Set.mem_preimage, h2]
        exact h
      simp only [Set.indicator_of_notMem (h3 _), integral_zero]
      rw [Set.indicator_of_notMem (by exact h)]
  · beta_reduce
    by_cases h : samplePrefix n ω ∈ B
    · rw [Set.indicator_of_mem (by exact h), Set.indicator_of_mem (by exact h)]
    · rw [Set.indicator_of_notMem (by exact h), Set.indicator_of_notMem (by exact h)]

end Conditional

end CovarianceLoss.Interior

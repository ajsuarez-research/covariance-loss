import CovarianceLoss.EmpiricalContinuation
import CovarianceLoss.GaussianInterval.PastOccupation









namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

universe u

section Draws

variable {E : Type*} [MeasurableSpace E]

 
def DrawsFrom (ν : Measure (ℕ → E)) (κ : ∀ m, Kernel (Fin m → E) E) (n : ℕ) : Prop :=
  ∀ m, n ≤ m → HasCondDistrib (fun ω : ℕ → E => ω m) (samplePrefix m) (κ m) ν

variable {ν : Measure (ℕ → E)} [IsProbabilityMeasure ν] {κ : ∀ m, Kernel (Fin m → E) E}
  [∀ m, IsMarkovKernel (κ m)] {n m : ℕ}

theorem measurable_prefix_pair (m : ℕ) :
    Measurable fun ω : ℕ → E => (samplePrefix m ω, ω m) :=
  (measurable_samplePrefix m).prodMk (measurable_pi_apply m)

theorem measurable_snoc (m : ℕ) :
    Measurable fun z : (Fin m → E) × E => Fin.snoc (α := fun _ => E) z.1 z.2 := by
  refine Measurable.of_eval fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using measurable_snd
  · simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

 
theorem DrawsFrom.integral_next {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : DrawsFrom ν κ n) (hm : n ≤ m) {g : (Fin m → E) × E → F} (hg : StronglyMeasurable g)
    {C : ℝ} (hC : ∀ z, ‖g z‖ ≤ C) :
    ∫ ω, g (samplePrefix m ω, ω m) ∂ν =
      ∫ ω, ∫ y, g (samplePrefix m ω, y) ∂(κ m (samplePrefix m ω)) ∂ν := by
  have h1 := integral_map (μ := ν) (measurable_prefix_pair m).aemeasurable (f := g)
    hg.aestronglyMeasurable
  have h2 := integral_map (μ := ν) (measurable_samplePrefix m).aemeasurable
    (f := fun x => ∫ y, g (x, y) ∂(κ m x)) hg.integral_kernel_prod_right'.aestronglyMeasurable
  have hi : Integrable g (ν.map (samplePrefix m) ⊗ₘ κ m) :=
    Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)
  rw [← h1, ← h2, (h m hm).map_eq, Measure.integral_compProd hi]

 
theorem DrawsFrom.integral_succ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : DrawsFrom ν κ n) (hm : n ≤ m) {g : (Fin (m + 1) → E) → F} (hg : StronglyMeasurable g)
    {C : ℝ} (hC : ∀ z, ‖g z‖ ≤ C) :
    ∫ ω, g (samplePrefix (m + 1) ω) ∂ν = ∫ ω, ∫ y, g (Fin.snoc (α := fun _ => E)
      (samplePrefix m ω) y) ∂(κ m (samplePrefix m ω)) ∂ν := by
  have h1 := h.integral_next hm (hg.comp_measurable (measurable_snoc m)) fun z => hC _
  simpa only [Function.comp_def, ← samplePrefix_succ] using h1

 
theorem drawsFrom_infinitePi (P : Measure E) [IsProbabilityMeasure P] (n : ℕ) :
    DrawsFrom (Measure.infinitePi fun _ : ℕ => P) (fun m => Kernel.const (Fin m → E) P) n :=
  fun m _ => hasCondDistrib_next P m

end Draws

section Hybrid

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)

omit [MeasurableSpace E] in
theorem samplePrefix_joinedPath {n : ℕ} (x : Fin n → E) (y : ℕ → E) (k : ℕ) :
    samplePrefix (n + k) (joinedPath x y) = Fin.append x fun i : Fin k => y i := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [samplePrefix, joinedPath]
  · simp [samplePrefix, joinedPath]

omit [MeasurableSpace E] in
theorem samplePrefix_joinedPath_self {n : ℕ} (x : Fin n → E) (y : ℕ → E) :
    samplePrefix n (joinedPath x y) = x := by
  funext i
  simp [samplePrefix, joinedPath]

variable [StandardBorelSpace E] [Nonempty E]



noncomputable def hybridLaw (P : Measure E) (n : ℕ) : Measure (ℕ → E) :=
  ((Measure.pi fun _ : Fin n => P) ⊗ₘ continuationKernel (R.future n)).map fun p =>
    joinedPath p.1 p.2

variable (P : Measure E) [IsProbabilityMeasure P]

instance isProbabilityMeasure_hybridLaw (n : ℕ) : IsProbabilityMeasure (hybridLaw R P n) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_joinedPath n).aemeasurable).mpr inferInstance

theorem lintegral_hybridLaw (n : ℕ) {g : (ℕ → E) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g ω ∂(hybridLaw R P n) = ∫⁻ x, ∫⁻ y, g (joinedPath x y)
      ∂(continuation (R.future n) x) ∂(Measure.pi fun _ : Fin n => P) := by
  have h1 : Measurable fun p : (Fin n → E) × (ℕ → E) => g (joinedPath p.1 p.2) :=
    hg.comp (measurable_joinedPath n)
  rw [hybridLaw, lintegral_map hg (measurable_joinedPath n), Measure.lintegral_compProd h1]
  simp only [continuationKernel_apply]

 
theorem integral_hybridLaw {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ)
    {g : (ℕ → E) → F} (hg : StronglyMeasurable g) {C : ℝ} (hC : ∀ ω, ‖g ω‖ ≤ C) :
    ∫ ω, g ω ∂(hybridLaw R P n) = ∫ ω, ∫ y, g (joinedPath (samplePrefix n ω) y)
      ∂(continuation (R.future n) (samplePrefix n ω)) ∂(Measure.infinitePi fun _ : ℕ => P) := by
  have h1 : StronglyMeasurable fun p : (Fin n → E) × (ℕ → E) => g (joinedPath p.1 p.2) :=
    hg.comp_measurable (measurable_joinedPath n)
  have hi : Integrable (fun p : (Fin n → E) × (ℕ → E) => g (joinedPath p.1 p.2))
      ((Measure.pi fun _ : Fin n => P) ⊗ₘ continuationKernel (R.future n)) :=
    Integrable.of_bound h1.aestronglyMeasurable C (ae_of_all _ fun p => hC _)
  have h2 := integral_map (μ := Measure.infinitePi fun _ : ℕ => P)
    (measurable_samplePrefix n).aemeasurable
    (f := fun x => ∫ y, g (joinedPath x y) ∂(continuationKernel (R.future n) x))
    h1.integral_kernel_prod_right'.aestronglyMeasurable
  simp only [continuationKernel_apply] at h2
  rw [hybridLaw, integral_map (measurable_joinedPath n).aemeasurable hg.aestronglyMeasurable,
    Measure.integral_compProd hi, ← h2, map_samplePrefix]
  simp only [continuationKernel_apply]

 
theorem map_prefix_hybridLaw (n : ℕ) :
    (hybridLaw R P n).map (samplePrefix n) =
      (Measure.infinitePi fun _ : ℕ => P).map (samplePrefix n) := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have h1 : Measurable fun ω : ℕ → E => g (samplePrefix n ω) :=
    hg.comp (measurable_samplePrefix n)
  rw [lintegral_map hg (measurable_samplePrefix n), lintegral_hybridLaw R P n h1,
    map_samplePrefix]
  simp only [samplePrefix_joinedPath_self, lintegral_const, measure_univ, mul_one]

 
theorem drawsFrom_hybridLaw (n : ℕ) : DrawsFrom (hybridLaw R P n) R.opinion n := by
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨(measurable_prefix_pair (n + k)).aemeasurable, ?_⟩
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hq : Measurable fun z : Fin (n + k) → E => ∫⁻ y, g (z, y) ∂(R.opinion (n + k) z) :=
    hg.lintegral_kernel_prod_right'
  have h2 : Measurable fun ω : ℕ → E => g (samplePrefix (n + k) ω, ω (n + k)) :=
    hg.comp (measurable_prefix_pair _)
  have h3 : Measurable fun ω : ℕ → E =>
      ∫⁻ y, g (samplePrefix (n + k) ω, y) ∂(R.opinion (n + k) (samplePrefix (n + k) ω)) :=
    hq.comp (measurable_samplePrefix _)
  rw [lintegral_map hg (measurable_prefix_pair _), Measure.lintegral_compProd hg,
    lintegral_map hq (measurable_samplePrefix _), lintegral_hybridLaw R P n h2,
    lintegral_hybridLaw R P n h3]
  refine lintegral_congr fun x => ?_
  simp only [samplePrefix_joinedPath, joinedPath_tail]
  have ha : Measurable fun z : History (Fin n → E) E k × E => (Fin.append z.1.1 z.1.2, z.2) :=
    ((measurable_fin_append n k).comp measurable_fst).prodMk measurable_snd
  have hga : Measurable fun z : History (Fin n → E) E k × E =>
      g (Fin.append z.1.1 z.1.2, z.2) := hg.comp ha
  exact test_conditional (continuation_draw (R.future n) x k) hga

end Hybrid

end CovarianceLoss.Interior

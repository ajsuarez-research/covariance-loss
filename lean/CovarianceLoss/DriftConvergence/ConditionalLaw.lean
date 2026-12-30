import CovarianceLoss.DriftConvergence.RobbinsSiegmund
import Mathlib.Probability.HasCondDistrib










namespace CovarianceLoss.DriftConvergence

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

variable {Ω 𝓧 𝓨 : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
  {μ : Measure Ω}



theorem condLExp_comap_ae_eq [IsFiniteMeasure μ] {X : Ω → 𝓧} {Y : Ω → 𝓨} {κ : Kernel 𝓧 𝓨}
    [IsSFiniteKernel κ] (h : HasCondDistrib Y X κ μ) (hX : Measurable X) {F : 𝓧 × 𝓨 → ℝ≥0∞}
    (hF : Measurable F) :
    μ⁻[fun ω => F (X ω, Y ω) | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω => ∫⁻ q, F (X ω, q) ∂(κ (X ω)) := by
  have hm : MeasurableSpace.comap X inferInstance ≤ m₀ := hX.comap_le
  have hG : Measurable fun p => ∫⁻ q, F (p, q) ∂(κ p) := hF.lintegral_kernel_prod_right'
  refine (ae_eq_condLExp hm μ _ (hG.comp (comap_measurable X)) ?_).symm
  rintro _ ⟨B, hB, rfl⟩
  have h1 : ∫⁻ ω in X ⁻¹' B, F (X ω, Y ω) ∂μ =
      ∫⁻ p in B ×ˢ Set.univ, F p ∂(μ.map X ⊗ₘ κ) := by
    rw [← h.map_eq, ← lintegral_indicator (hB.prod MeasurableSet.univ),
      lintegral_map' (hF.indicator (hB.prod MeasurableSet.univ)).aemeasurable h.aemeasurable,
      ← lintegral_indicator (hX hB)]
    refine lintegral_congr fun ω => ?_
    by_cases h2 : X ω ∈ B
    · rw [Set.indicator_of_mem (show ω ∈ X ⁻¹' B from h2),
        Set.indicator_of_mem (show (X ω, Y ω) ∈ B ×ˢ Set.univ from ⟨h2, Set.mem_univ _⟩)]
    · rw [Set.indicator_of_notMem (show ω ∉ X ⁻¹' B from h2),
        Set.indicator_of_notMem (show (X ω, Y ω) ∉ B ×ˢ Set.univ from fun h3 => h2 h3.1)]
  rw [h1, Measure.setLIntegral_compProd hF hB MeasurableSet.univ,
    setLIntegral_map hB (by simpa only [Measure.restrict_univ] using hG) hX]
  simp only [Measure.restrict_univ]
  rfl

theorem measurable_iterates {x : ℕ → Ω → 𝓧} (hx : ∀ n, Measurable (x n)) (n : ℕ) :
    Measurable fun ω (i : Fin (n + 1)) => x i ω :=
  Measurable.of_eval fun i => hx i

 
def iterateFiltration (x : ℕ → Ω → 𝓧) (hx : ∀ n, Measurable (x n)) : Filtration ℕ m₀ where
  seq n := MeasurableSpace.comap (fun ω (i : Fin (n + 1)) => x i ω) inferInstance
  mono' := fun n m hnm => by
    have h1 : Measurable fun (p : Fin (m + 1) → 𝓧) (i : Fin (n + 1)) =>
        p (Fin.castLE (Nat.succ_le_succ hnm) i) := Measurable.of_eval fun i => measurable_pi_apply _
    rintro _ ⟨B, hB, rfl⟩
    exact ⟨_, h1 hB, rfl⟩
  le' := fun n => (measurable_iterates hx n).comap_le

variable {x : ℕ → Ω → 𝓧} {hx : ∀ n, Measurable (x n)}

theorem measurable_iterate (n : ℕ) : Measurable[iterateFiltration x hx n] (x n) :=
  (measurable_pi_apply (Fin.last n)).comp (comap_measurable fun ω (i : Fin (n + 1)) => x i ω)

 
theorem measurable_lastEntry (n : ℕ) : Measurable fun p : Fin (n + 1) → 𝓧 => p (Fin.last n) :=
  measurable_pi_apply _

 
def HasResponseLaw (x : ℕ → Ω → 𝓧) (y : ℕ → Ω → 𝓨) (κ : ℕ → Kernel 𝓧 𝓨) (μ : Measure Ω) : Prop :=
  ∀ n, HasCondDistrib (y n) (fun ω (i : Fin (n + 1)) => x i ω)
    ((κ n).comap (fun p => p (Fin.last n)) (measurable_lastEntry n)) μ

 
theorem isAlmostSupermartingale_of_kernel [IsFiniteMeasure μ] {y : ℕ → Ω → 𝓨}
    {κ : ℕ → Kernel 𝓧 𝓨} [∀ n, IsSFiniteKernel (κ n)] (hy : HasResponseLaw x y κ μ)
    {T : ℕ → 𝓧 × 𝓨 → 𝓧} (hT : ∀ n, Measurable (T n))
    (hrec : ∀ n, ∀ᵐ ω ∂μ, x (n + 1) ω = T n (x n ω, y n ω)) {f : 𝓧 → ℝ≥0} (hf : Measurable f)
    {β ξ ζ : ℕ → 𝓧 → ℝ≥0} (hβ : ∀ n, Measurable (β n)) (hξ : ∀ n, Measurable (ξ n))
    (hζ : ∀ n, Measurable (ζ n))
    (h : ∀ n p, ∫⁻ q, f (T n (p, q)) ∂(κ n p) + ζ n p ≤ ((1 + β n p) * f p + ξ n p : ℝ≥0)) :
    IsAlmostSupermartingale μ (iterateFiltration x hx) (fun n ω => f (x n ω))
      (fun n ω => β n (x n ω)) (fun n ω => ξ n (x n ω)) fun n ω => ζ n (x n ω) where
  measurable_z := fun n => hf.comp (measurable_iterate n)
  measurable_β := fun n => (hβ n).comp (measurable_iterate n)
  measurable_ξ := fun n => (hξ n).comp (measurable_iterate n)
  measurable_ζ := fun n => (hζ n).comp (measurable_iterate n)
  condLExp_add_le := fun n => by
    set F : (Fin (n + 1) → 𝓧) × 𝓨 → ℝ≥0∞ := fun p => f (T n (p.1 (Fin.last n), p.2)) with hF
    have hFm : Measurable F := (hf.comp ((hT n).comp
      (((measurable_lastEntry n).comp measurable_fst).prodMk measurable_snd))).coe_nnreal_ennreal
    have h1 := condLExp_comap_ae_eq (hy n) (measurable_iterates hx n) hFm
    have h2 : (fun ω => (f (x (n + 1) ω) : ℝ≥0∞)) =ᵐ[μ]
        fun ω => F (fun i : Fin (n + 1) => x i ω, y n ω) := by
      filter_upwards [hrec n] with ω h3
      rw [h3]
      rfl
    filter_upwards [(condLExp_congr_ae (mΩ := iterateFiltration x hx n) h2).trans h1] with ω h3
    rw [h3]
    exact h n (x n ω)

section Mean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

 
noncomputable def meanResponse (κ : Kernel E E) (x : E) : E := ∫ y, y ∂(κ x)

theorem measurable_meanResponse (κ : Kernel E E) [IsSFiniteKernel κ] :
    Measurable (meanResponse κ) :=
  (measurable_id.stronglyMeasurable.integral_kernel (κ := κ)).measurable

end Mean

end CovarianceLoss.DriftConvergence

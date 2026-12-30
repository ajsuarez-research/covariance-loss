import CovarianceLoss.ContinuationPrefix
import CovarianceLoss.FixedKernel.Exchangeability

















namespace CovarianceLoss.StationaryPrediction

open MeasureTheory ProbabilityTheory
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.HarmonicRule
open CovarianceLoss.FixedKernel
open scoped ENNReal

universe u

variable {E : Type u} [MeasurableSpace E]

 
noncomputable def nextOpinion (Q : ∀ n, Kernel (Fin n → E) E) (n : ℕ) (x : Fin n → E) :
    Kernel E E :=
  (Q (n + 1)).comap (fun y => prefixStep n (x, y))
    ((measurable_prefixStep n).comp measurable_prodMk_left)



def IsStationaryAt (Q : ∀ n, Kernel (Fin n → E) E) (n : ℕ) (x : Fin n → E) : Prop :=
  nextOpinion Q n x ∘ₘ Q n x = Q n x

 
noncomputable def meanNext (Q : ∀ n, Kernel (Fin n → E) E) (n : ℕ) : Kernel (Fin n → E) E :=
  (Q (n + 1)).comap (prefixStep n) (measurable_prefixStep n) ∘ₖ (Kernel.id ×ₖ Q n)

variable {Q : ∀ n, Kernel (Fin n → E) E} [∀ n, IsMarkovKernel (Q n)]

instance (n : ℕ) (x : Fin n → E) : IsMarkovKernel (nextOpinion Q n x) := by
  unfold nextOpinion
  infer_instance

instance (n : ℕ) : IsMarkovKernel (meanNext Q n) := by
  unfold meanNext
  infer_instance

theorem meanNext_apply (n : ℕ) (x : Fin n → E) : meanNext Q n x = nextOpinion Q n x ∘ₘ Q n x := by
  ext A hA
  have h1 : Measurable fun p : (Fin n → E) × E => Q (n + 1) (prefixStep n p) A :=
    ((Q (n + 1)).measurable_coe hA).comp (measurable_prefixStep n)
  rw [meanNext, Kernel.comp_apply' _ _ _ hA, Measure.bind_apply hA (Kernel.aemeasurable _)]
  simp only [Kernel.comap_apply, nextOpinion]
  rw [Kernel.lintegral_id_prod h1]

section Law

variable {P : Measure (ℕ → E)} [IsProbabilityMeasure P]



theorem map_prefix_succ (h : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P) (n : ℕ) :
    P.map (fun ω => (samplePrefix n ω, ω (n + 1))) = P.map (samplePrefix n) ⊗ₘ meanNext Q n := by
  have hpre := measurable_samplePrefix (E := E) n
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf (hpre.prodMk (measurable_pi_apply (n + 1))), Measure.lintegral_compProd hf,
    lintegral_map hf.lintegral_kernel_prod_right' hpre]
  have hcs : Measurable fun (z : Fin (n + 1) → E) (i : Fin n) => z i.castSucc :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have h1 := lintegral_next (h (n + 1)) (f := fun z y => f (fun i : Fin n => z i.castSucc, y))
    (hf.comp ((hcs.comp measurable_fst).prodMk measurable_snd))
  have h2 : Measurable fun p : (Fin n → E) × E => ∫⁻ y, f (p.1, y) ∂Q (n + 1) (prefixStep n p) := by
    have h3 : Measurable fun q : ((Fin n → E) × E) × E => f (q.1.1, q.2) :=
      hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact h3.lintegral_kernel_prod_right'
      (κ := (Q (n + 1)).comap (prefixStep n) (measurable_prefixStep n))
  have h3 := lintegral_next (h n)
    (f := fun x y => ∫⁻ z, f (x, z) ∂Q (n + 1) (prefixStep n (x, y))) h2
  calc ∫⁻ ω, f (samplePrefix n ω, ω (n + 1)) ∂P
      = ∫⁻ ω, ∫⁻ y, f (samplePrefix n ω, y) ∂Q (n + 1) (samplePrefix (n + 1) ω) ∂P := h1
    _ = ∫⁻ ω, ∫⁻ y, f (samplePrefix n ω, y)
          ∂Q (n + 1) (prefixStep n (samplePrefix n ω, ω n)) ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [samplePrefix_succ]
        rfl
    _ = ∫⁻ ω, ∫⁻ w, ∫⁻ y, f (samplePrefix n ω, y) ∂Q (n + 1) (prefixStep n (samplePrefix n ω, w))
          ∂Q n (samplePrefix n ω) ∂P := h3
    _ = ∫⁻ ω, ∫⁻ y, f (samplePrefix n ω, y) ∂meanNext Q n (samplePrefix n ω) ∂P := by
        refine lintegral_congr fun ω => ?_
        have h4 : Measurable fun y => f (samplePrefix n ω, y) := hf.comp measurable_prodMk_left
        rw [meanNext_apply, Measure.lintegral_bind (Kernel.aemeasurable _) h4.aemeasurable]
        rfl

omit [∀ n, IsMarkovKernel (Q n)] [IsProbabilityMeasure P] in
 
theorem isCid_iff_adjacent : IsCid P ↔ ∀ n, P.map (fun ω => (samplePrefix n ω, ω (n + 1))) =
    P.map fun ω => (samplePrefix n ω, ω n) := by
  refine ⟨fun h n => h n (n + 1) n.le_succ, fun h n k hk => ?_⟩
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hg : Measurable fun p : (Fin k → E) × E => (fun i : Fin n => p.1 (Fin.castLE hk i), p.2) :=
      (Measurable.of_eval fun i => (measurable_pi_apply _).comp measurable_fst).prodMk
        measurable_snd
    have hpre := measurable_samplePrefix (E := E) k
    have h1 := congrArg (Measure.map fun p : (Fin k → E) × E =>
      (fun i : Fin n => p.1 (Fin.castLE hk i), p.2)) (h k)
    rw [Measure.map_map hg (hpre.prodMk (measurable_pi_apply _)),
      Measure.map_map hg (hpre.prodMk (measurable_pi_apply _))] at h1
    exact h1.trans ih

 
theorem adjacent_iff_stationary [MeasurableSpace.CountablyGenerated E]
    (h : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P) (n : ℕ) :
    (P.map (fun ω => (samplePrefix n ω, ω (n + 1))) = P.map fun ω => (samplePrefix n ω, ω n)) ↔
      ∀ᵐ x ∂P.map (samplePrefix n), IsStationaryAt Q n x := by
  have h1 := (h n).map_eq
  rw [map_prefix_succ h n, h1]
  constructor
  · intro h2
    filter_upwards [Kernel.ae_eq_of_compProd_eq h2] with x h3
    rw [IsStationaryAt, ← meanNext_apply, h3]
  · intro h2
    refine Measure.compProd_congr ?_
    filter_upwards [h2] with x h3
    rw [meanNext_apply]
    exact h3

omit [∀ n, IsMarkovKernel (Q n)] in
 
theorem ae_prefix_zero_iff {p : (Fin 0 → E) → Prop} :
    (∀ᵐ x ∂P.map (samplePrefix 0), p x) ↔ p Fin.elim0 := by
  have h1 : (samplePrefix 0 : (ℕ → E) → Fin 0 → E) = fun _ => Fin.elim0 :=
    funext fun _ => Subsingleton.elim _ _
  have h2 : MeasurableSet {x : Fin 0 → E | p x} := Set.Subsingleton.measurableSet
    fun x _ y _ => Subsingleton.elim x y
  rw [h1, Measure.map_const, measure_univ, one_smul]
  exact ae_dirac_iff h2




theorem isCid_iff_stationary [MeasurableSpace.CountablyGenerated E]
    (h : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P) :
    IsCid P ↔ IsStationaryAt Q 0 Fin.elim0 ∧
      ∀ n, ∀ᵐ x ∂P.map (samplePrefix (n + 1)), IsStationaryAt Q (n + 1) x := by
  rw [isCid_iff_adjacent]
  constructor
  · intro h1
    exact ⟨ae_prefix_zero_iff.1 ((adjacent_iff_stationary h 0).1 (h1 0)),
      fun n => (adjacent_iff_stationary h (n + 1)).1 (h1 (n + 1))⟩
  · rintro ⟨h1, h2⟩ (_ | n)
    · exact (adjacent_iff_stationary h 0).2 (ae_prefix_zero_iff.2 h1)
    · exact (adjacent_iff_stationary h (n + 1)).2 (h2 n)

end Law

section Update

variable {K : ∀ n, Kernel ((Fin n → E) × E) E} {γ : ∀ n, (Fin n → E) → ℝ}




theorem isStationaryAt_iff_invariant [∀ n, IsMarkovKernel (K n)] {n : ℕ} {x : Fin n → E}
    (hγ0 : 0 < γ n x) (hγ1 : γ n x ≤ 1)
    (hu : ∀ y, Q (n + 1) (prefixStep n (x, y)) =
      ENNReal.ofReal (1 - γ n x) • Q n x + ENNReal.ofReal (γ n x) • K n (x, y)) :
    IsStationaryAt Q n x ↔ (K n).sectR x ∘ₘ Q n x = Q n x := by
  have hg0 : ENNReal.ofReal (γ n x) ≠ 0 := (ENNReal.ofReal_pos.2 hγ0).ne'
  have hsum : ENNReal.ofReal (1 - γ n x) + ENNReal.ofReal (γ n x) = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.2 hγ1) hγ0.le, sub_add_cancel, ENNReal.ofReal_one]
  have key {A : Set E} (hA : MeasurableSet A) : (nextOpinion Q n x ∘ₘ Q n x) A =
      ENNReal.ofReal (1 - γ n x) * Q n x A +
        ENNReal.ofReal (γ n x) * ((K n).sectR x ∘ₘ Q n x) A := by
    have h1 : Measurable fun y => K n (x, y) A :=
      ((K n).measurable_coe hA).comp measurable_prodMk_left
    rw [Measure.bind_apply hA (Kernel.aemeasurable _),
      Measure.bind_apply hA (Kernel.aemeasurable _)]
    simp only [nextOpinion, Kernel.comap_apply, hu, add_apply, smul_apply,
      smul_eq_mul, Kernel.sectR_apply]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ h1]
  constructor
  · intro h
    ext A hA
    have h1 := (key hA).symm.trans (congrArg (fun m : Measure E => m A) h)
    have h2 : Q n x A =
        ENNReal.ofReal (1 - γ n x) * Q n x A + ENNReal.ofReal (γ n x) * Q n x A := by
      rw [← add_mul, hsum, one_mul]
    have h3 : ENNReal.ofReal (1 - γ n x) * Q n x A ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    have h4 := (ENNReal.add_right_inj h3).1 (h1.trans h2)
    exact (ENNReal.mul_right_inj hg0 ENNReal.ofReal_ne_top).1 h4
  · intro h
    ext A hA
    rw [key hA, h, ← add_mul, hsum, one_mul]




theorem isCid_iff_invariant [MeasurableSpace.CountablyGenerated E] {P : Measure (ℕ → E)}
    [IsProbabilityMeasure P] [∀ n, IsMarkovKernel (K n)]
    (h : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P)
    (hγ0 : ∀ n x, 0 < γ n x) (hγ1 : ∀ n x, γ n x ≤ 1)
    (hu : ∀ n x y, Q (n + 1) (prefixStep n (x, y)) =
      ENNReal.ofReal (1 - γ n x) • Q n x + ENNReal.ofReal (γ n x) • K n (x, y)) :
    IsCid P ↔ ∀ n, ∀ᵐ x ∂P.map (samplePrefix n), (K n).sectR x ∘ₘ Q n x = Q n x := by
  rw [isCid_iff_adjacent]
  refine forall_congr' fun n => ?_
  rw [adjacent_iff_stationary h n]
  refine Filter.eventually_congr (ae_of_all _ fun x => ?_)
  exact isStationaryAt_iff_invariant (hγ0 n x) (hγ1 n x) (hu n x)



theorem isCid_workingLaw [StandardBorelSpace E] [Nonempty E] {a : ℝ} (ha : 0 ≤ a)
    (R : HarmonicRule E a) : IsCid R.workingLaw :=
  (isCid_iff_invariant (K := R.smoothing) (γ := fun n _ => (a + n + 1)⁻¹) R.workingLaw_predicts
    (fun n _ => by positivity)
    (fun n _ => inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
    R.update).2 fun n => ae_of_all _ fun x => R.invariant n x

end Update

end CovarianceLoss.StationaryPrediction

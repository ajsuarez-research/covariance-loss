import CovarianceLoss.Intervention.PolicyRule











namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory
open CovarianceLoss.GaussianInterval CovarianceLoss.Intervention
open scoped ENNReal

universe u

variable {E : Type u} [MeasurableSpace E]

open Classical in


noncomputable def switchKernel (K : Kernel E E) {S : ∀ n, Set (Fin n → E)}
    (hS : ∀ n, MeasurableSet (S n)) (n : ℕ) (Q : Kernel (Fin n → E) E) :
    Kernel ((Fin n → E) × E) E :=
  Kernel.piecewise (measurable_fst (hS n)) (Q.comap Prod.fst measurable_fst)
    (K.comap Prod.snd measurable_snd)

variable {K : Kernel E E} {S : ∀ n, Set (Fin n → E)} (hS : ∀ n, MeasurableSet (S n)) {n : ℕ}
  {Q : Kernel (Fin n → E) E} {x : Fin n → E}

open Classical in
theorem switchKernel_of_mem (hx : x ∈ S n) (y : E) : switchKernel K hS n Q (x, y) = Q x := by
  rw [switchKernel, Kernel.piecewise_apply, ite_eq_left (show (x, y) ∈ Prod.fst ⁻¹' S n from hx)]
  rfl

open Classical in
theorem switchKernel_of_notMem (hx : x ∉ S n) (y : E) : switchKernel K hS n Q (x, y) = K y := by
  rw [switchKernel, Kernel.piecewise_apply, ite_eq_right (show (x, y) ∉ Prod.fst ⁻¹' S n from hx)]
  rfl

instance [IsMarkovKernel K] [IsMarkovKernel Q] : IsMarkovKernel (switchKernel K hS n Q) := by
  rw [switchKernel]
  infer_instance

 
theorem comp_switchKernel [IsMarkovKernel Q] (h : K ∘ₘ Q x = Q x) :
    (switchKernel K hS n Q).sectR x ∘ₘ Q x = Q x := by
  by_cases hx : x ∈ S n
  · have h1 : (switchKernel K hS n Q).sectR x = Kernel.const E (Q x) := by
      ext y : 1
      rw [Kernel.sectR_apply, switchKernel_of_mem hS hx, Kernel.const_apply]
    rw [h1, Measure.const_comp, measure_univ, one_smul]
  · have h1 : (switchKernel K hS n Q).sectR x = K := by
      ext y : 1
      rw [Kernel.sectR_apply, switchKernel_of_notMem hS hx]
    rw [h1, h]

variable (Q₀ : Measure E) (K) (a : ℝ)

 
noncomputable def switchOpinion : ∀ n, Kernel (Fin n → E) E
  | 0 => Kernel.const _ Q₀
  | n + 1 => blend (fun _ => (a + n + 1)⁻¹) measurable_const
      ((switchOpinion n).comap (fun x => (Fin.init x : Fin n → E)) (Policy.measurable_init n))
      ((switchKernel K hS n (switchOpinion n)).comap
        (fun x => ((Fin.init x : Fin n → E), x (Fin.last n)))
        ((Policy.measurable_init n).prodMk (measurable_pi_apply _)))

variable {a} [IsProbabilityMeasure Q₀] [IsMarkovKernel K]

theorem isMarkovKernel_switchOpinion (ha : 0 ≤ a) :
    ∀ n, IsMarkovKernel (switchOpinion K hS Q₀ a n)
  | 0 => by
    rw [switchOpinion]
    infer_instance
  | n + 1 => by
    have := isMarkovKernel_switchOpinion ha n
    rw [switchOpinion]
    exact isMarkovKernel_blend _ (fun _ => (Policy.gain_mem ha n).1)
      (fun _ => (Policy.gain_mem ha n).2) _ _

variable {K Q₀}

omit [IsProbabilityMeasure Q₀] [IsMarkovKernel K] in
 
theorem comp_switchOpinion (h0 : K ∘ₘ Q₀ = Q₀) (hK : ∀ y, K ∘ₘ K y = K y) :
    ∀ n (x : Fin n → E), K ∘ₘ switchOpinion K hS Q₀ a n x = switchOpinion K hS Q₀ a n x
  | 0, x => by
    rw [switchOpinion, Kernel.const_apply, h0]
  | n + 1, x => by
    have h1 : K ∘ₘ switchKernel K hS n (switchOpinion K hS Q₀ a n)
        ((Fin.init x : Fin n → E), x (Fin.last n)) =
          switchKernel K hS n (switchOpinion K hS Q₀ a n)
            ((Fin.init x : Fin n → E), x (Fin.last n)) := by
      by_cases hx : (Fin.init x : Fin n → E) ∈ S n
      · rw [switchKernel_of_mem hS hx, comp_switchOpinion h0 hK n]
      · rw [switchKernel_of_notMem hS hx, hK]
    rw [switchOpinion, blend_apply, Kernel.comap_apply, Kernel.comap_apply, Measure.comp_add,
      Measure.comp_smul, Measure.comp_smul, h1, comp_switchOpinion h0 hK n]



noncomputable def switchRule (h0 : K ∘ₘ Q₀ = Q₀) (hK : ∀ y, K ∘ₘ K y = K y) (ha : 0 ≤ a) :
    HarmonicRule E a where
  opinion := switchOpinion K hS Q₀ a
  smoothing n := switchKernel K hS n (switchOpinion K hS Q₀ a n)
  markov_opinion := isMarkovKernel_switchOpinion K hS Q₀ ha
  markov_smoothing n := by
    have := isMarkovKernel_switchOpinion K hS Q₀ ha n
    infer_instance
  invariant n x := by
    have := isMarkovKernel_switchOpinion K hS Q₀ ha n
    exact comp_switchKernel hS (comp_switchOpinion hS h0 hK n x)
  update n x y := by
    rw [switchOpinion, blend_apply, Kernel.comap_apply, Kernel.comap_apply, Fin.init_snoc,
      Fin.snoc_last]

variable (h0 : K ∘ₘ Q₀ = Q₀) (hK : ∀ y, K ∘ₘ K y = K y) (ha : 0 ≤ a)

theorem switchRule_opinion_zero (x : Fin 0 → E) :
    (switchRule hS h0 hK ha).opinion 0 x = Q₀ :=
  rfl

theorem switchRule_smoothing_of_mem (hx : x ∈ S n) (y : E) :
    (switchRule hS h0 hK ha).smoothing n (x, y) = (switchRule hS h0 hK ha).opinion n x :=
  switchKernel_of_mem hS hx y

theorem switchRule_smoothing_of_notMem (hx : x ∉ S n) (y : E) :
    (switchRule hS h0 hK ha).smoothing n (x, y) = K y :=
  switchKernel_of_notMem hS hx y

theorem comp_switchRule_opinion (n : ℕ) (x : Fin n → E) :
    K ∘ₘ (switchRule hS h0 hK ha).opinion n x = (switchRule hS h0 hK ha).opinion n x :=
  comp_switchOpinion hS h0 hK n x

end CovarianceLoss.Interior

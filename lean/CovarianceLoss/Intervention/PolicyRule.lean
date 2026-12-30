import CovarianceLoss.Intervention.Budget













namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E]

 
theorem ofReal_one_sub_add {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    ENNReal.ofReal (1 - c) + ENNReal.ofReal c = 1 := by
  rw [← ENNReal.ofReal_add (by linarith) h0, sub_add_cancel, ENNReal.ofReal_one]

section Blend

variable {X : Type*} [MeasurableSpace X]

 
noncomputable def blend (c : X → ℝ) (hc : Measurable c) (κ η : Kernel X E) : Kernel X E where
  toFun x := ENNReal.ofReal (1 - c x) • κ x + ENNReal.ofReal (c x) • η x
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [add_apply, smul_apply, smul_eq_mul]
    exact ((ENNReal.measurable_ofReal.comp (measurable_const.sub hc)).mul
      (κ.measurable_coe hs)).add ((ENNReal.measurable_ofReal.comp hc).mul (η.measurable_coe hs))

theorem blend_apply (c : X → ℝ) (hc : Measurable c) (κ η : Kernel X E) (x : X) :
    blend c hc κ η x = ENNReal.ofReal (1 - c x) • κ x + ENNReal.ofReal (c x) • η x :=
  rfl

theorem isMarkovKernel_blend {c : X → ℝ} (hc : Measurable c) (h0 : ∀ x, 0 ≤ c x)
    (h1 : ∀ x, c x ≤ 1) (κ η : Kernel X E) [IsMarkovKernel κ] [IsMarkovKernel η] :
    IsMarkovKernel (blend c hc κ η) := by
  refine ⟨fun x => ⟨?_⟩⟩
  rw [blend_apply, add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one, ofReal_one_sub_add (h0 x) (h1 x)]

end Blend

 
theorem comp_eq_of_mixture {q : Measure E} (M : Kernel E E) {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1)
    (hM : M ∘ₘ q = q) {K : Kernel E E}
    (hK : ∀ y, K y = ENNReal.ofReal (1 - c) • Measure.dirac y + ENNReal.ofReal c • M y) :
    K ∘ₘ q = q := by
  ext s hs
  have h2 : ∫⁻ y, M y s ∂q = q s := by rw [← Measure.bind_apply hs M.aemeasurable, hM]
  have h3 : ∫⁻ y, (Measure.dirac y : Measure E) s ∂q = q s := by
    simp only [Measure.dirac_apply' _ hs]
    exact lintegral_indicator_one hs
  have h4 : Measurable fun y : E => (Measure.dirac y : Measure E) s :=
    (Measure.measurable_coe hs).comp Measure.measurable_dirac
  rw [Measure.bind_apply hs K.aemeasurable]
  simp only [hK, add_apply, smul_apply, smul_eq_mul]
  rw [lintegral_add_left (h4.const_mul _), lintegral_const_mul _ h4,
    lintegral_const_mul _ (M.measurable_coe hs), h2, h3, ← add_mul, ofReal_one_sub_add h0 h1,
    one_mul]



structure Policy (E : Type u) [MeasurableSpace E] where
   
  kernel : ∀ n, Kernel (Fin n → E) E → Kernel ((Fin n → E) × E) E
  markov : ∀ n Q, IsMarkovKernel Q → IsMarkovKernel (kernel n Q)
  invariant : ∀ n Q, IsMarkovKernel Q → ∀ x, (kernel n Q).sectR x ∘ₘ Q x = Q x

namespace Policy

theorem measurable_init (n : ℕ) :
    Measurable fun x : Fin (n + 1) → E => (Fin.init x : Fin n → E) :=
  Measurable.of_eval fun i => measurable_pi_apply i.castSucc

variable (p : Policy E) (Q₀ : Measure E) (a : ℝ)



noncomputable def opinion : ∀ n, Kernel (Fin n → E) E
  | 0 => Kernel.const _ Q₀
  | n + 1 => blend (fun _ => (a + n + 1)⁻¹) measurable_const
      ((opinion n).comap (fun x => (Fin.init x : Fin n → E)) (measurable_init n))
      ((p.kernel n (opinion n)).comap (fun x => ((Fin.init x : Fin n → E), x (Fin.last n)))
        ((measurable_init n).prodMk (measurable_pi_apply _)))

variable {a} [IsProbabilityMeasure Q₀]

theorem gain_mem (ha : 0 ≤ a) (n : ℕ) : 0 ≤ (a + n + 1)⁻¹ ∧ (a + n + 1)⁻¹ ≤ 1 :=
  ⟨by positivity, inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity))⟩

theorem isMarkovKernel_opinion (ha : 0 ≤ a) : ∀ n, IsMarkovKernel (p.opinion Q₀ a n)
  | 0 => by
    rw [opinion]
    infer_instance
  | n + 1 => by
    have := isMarkovKernel_opinion ha n
    have := p.markov n _ this
    rw [opinion]
    exact isMarkovKernel_blend _ (fun _ => (gain_mem ha n).1) (fun _ => (gain_mem ha n).2) _ _

 
noncomputable def rule (ha : 0 ≤ a) : HarmonicRule E a where
  opinion := p.opinion Q₀ a
  smoothing n := p.kernel n (p.opinion Q₀ a n)
  markov_opinion := p.isMarkovKernel_opinion Q₀ ha
  markov_smoothing n := p.markov n _ (p.isMarkovKernel_opinion Q₀ ha n)
  invariant n x := p.invariant n _ (p.isMarkovKernel_opinion Q₀ ha n) x
  update n x y := by
    rw [opinion, blend_apply, Kernel.comap_apply, Kernel.comap_apply, Fin.init_snoc,
      Fin.snoc_last]

theorem rule_opinion (ha : 0 ≤ a) (n : ℕ) : (p.rule Q₀ ha).opinion n = p.opinion Q₀ a n :=
  rfl

theorem rule_opinion_zero (ha : 0 ≤ a) (x : Fin 0 → E) : (p.rule Q₀ ha).opinion 0 x = Q₀ :=
  rfl

theorem rule_smoothing (ha : 0 ≤ a) (n : ℕ) :
    (p.rule Q₀ ha).smoothing n = p.kernel n (p.opinion Q₀ a n) :=
  rfl

end Policy

 
structure Weights (E : Type u) [MeasurableSpace E] where
   
  toFun : ∀ i, (Fin i → E) → ℝ
  measurable : ∀ i, Measurable (toFun i)
  nonneg : ∀ i x, 0 ≤ toFun i x
  le_one : ∀ i x, toFun i x ≤ 1

namespace Weights

theorem measurable_next (w : Weights E) (n : ℕ) :
    Measurable fun z : (Fin n → E) × E => w.toFun n z.1 := by
  have h1 : Measurable (Prod.fst : (Fin n → E) × E → Fin n → E) := measurable_fst
  exact (w.measurable n).comp h1

 
def const (v : ℕ → ℝ) (h0 : ∀ i, 0 ≤ v i) (h1 : ∀ i, v i ≤ 1) : Weights E where
  toFun i _ := v i
  measurable _ := measurable_const
  nonneg i _ := h0 i
  le_one i _ := h1 i

 
def used (w : Weights E) (n : ℕ) (x : Fin n → E) : ℝ :=
  ∑ i : Fin n, w.toFun i (Fin.take (i : ℕ) i.isLt.le x)

theorem used_succ (w : Weights E) (n : ℕ) (x : Fin (n + 1) → E) :
    w.used (n + 1) x = w.used n (Fin.init x) + w.toFun n (Fin.init x) := by
  rw [used, Fin.sum_univ_castSucc]
  rfl

 
noncomputable def clipUsed (w : Weights E) (m : ℕ → ℝ) : ∀ n, (Fin n → E) → ℝ
  | 0, _ => 0
  | n + 1, x => clipUsed w m n (Fin.init x) +
      min (w.toFun n (Fin.init x)) (max (m (n + 1) - clipUsed w m n (Fin.init x)) 0)

theorem measurable_clipUsed (w : Weights E) (m : ℕ → ℝ) : ∀ n, Measurable (w.clipUsed m n)
  | 0 => measurable_const
  | n + 1 => by
    have h1 : Measurable fun x : Fin (n + 1) → E => (Fin.init x : Fin n → E) :=
      Measurable.of_eval fun i => measurable_pi_apply i.castSucc
    have h2 : Measurable fun x : Fin (n + 1) → E => w.clipUsed m n (Fin.init x) :=
      (measurable_clipUsed w m n).comp h1
    have h3 : Measurable fun x : Fin (n + 1) → E => w.toFun n (Fin.init x) :=
      (w.measurable n).comp h1
    exact h2.add (h3.min ((measurable_const.sub h2).max measurable_const))



noncomputable def clip (w : Weights E) (m : ℕ → ℝ) : Weights E where
  toFun n x := min (w.toFun n x) (max (m (n + 1) - w.clipUsed m n x) 0)
  measurable n :=
    (w.measurable n).min ((measurable_const.sub (w.measurable_clipUsed m n)).max measurable_const)
  nonneg n x := le_min (w.nonneg n x) (le_max_right _ _)
  le_one n x := (min_le_left _ _).trans (w.le_one n x)

theorem used_clip (w : Weights E) (m : ℕ → ℝ) :
    ∀ n (x : Fin n → E), (w.clip m).used n x = w.clipUsed m n x
  | 0, x => by simp [used, clipUsed]
  | n + 1, x => by
    rw [used_succ, used_clip w m n, clipUsed]
    rfl

theorem clip_apply (w : Weights E) (m : ℕ → ℝ) (n : ℕ) (x : Fin n → E) :
    (w.clip m).toFun n x = min (w.toFun n x) (max (m (n + 1) - (w.clip m).used n x) 0) := by
  rw [used_clip]
  rfl



theorem used_clip_le (w : Weights E) {m : ℕ → ℝ} (h0 : 0 ≤ m 0) (hm : Monotone m) :
    ∀ n (x : Fin n → E), (w.clip m).used n x ≤ m n
  | 0, x => by simpa [used] using h0
  | n + 1, x => by
    have h1 := used_clip_le w h0 hm n (Fin.init x)
    have h2 := h1.trans (hm n.le_succ)
    rw [used_succ, clip_apply, max_eq_left (sub_nonneg.2 h2)]
    linarith [min_le_right (w.toFun n (Fin.init x)) (m (n + 1) - (w.clip m).used n (Fin.init x))]

 
theorem clip_eq_self [Nonempty E] (w : Weights E) {m : ℕ → ℝ} (h : ∀ n x, w.used n x ≤ m n)
    (n : ℕ) (x : Fin n → E) : (w.clip m).toFun n x = w.toFun n x := by
  have h1 (n : ℕ) (x : Fin n → E) (hx : (w.clip m).used n x = w.used n x) :
      (w.clip m).toFun n x = w.toFun n x := by
    obtain ⟨y⟩ := (inferInstance : Nonempty E)
    have h2 := h (n + 1) (Fin.snoc (α := fun _ => E) x y)
    rw [used_succ, Fin.init_snoc] at h2
    rw [clip_apply, hx, min_eq_left]
    exact (le_sub_iff_add_le'.2 h2).trans (le_max_left _ _)
  refine h1 n x ?_
  induction n with
  | zero => simp [used]
  | succ n ih => rw [used_succ, used_succ, ih, h1 n _ (ih _)]

end Weights

 
noncomputable def keepNext (E : Type u) [MeasurableSpace E] (n : ℕ) :
    Kernel ((Fin n → E) × E) E :=
  Kernel.deterministic Prod.snd measurable_snd

instance (n : ℕ) : IsMarkovKernel (keepNext E n) := by
  rw [keepNext]
  infer_instance

theorem keepNext_apply (n : ℕ) (z : (Fin n → E) × E) : keepNext E n z = Measure.dirac z.2 :=
  Kernel.deterministic_apply _ _

namespace Policy

variable (w : Weights E) (p : Policy E)

 
noncomputable def mixKernel (n : ℕ) (Q : Kernel (Fin n → E) E) : Kernel ((Fin n → E) × E) E :=
  blend (fun z => w.toFun n z.1) (w.measurable_next n) (keepNext E n) (p.kernel n Q)

theorem isMarkovKernel_mixKernel (n : ℕ) (Q : Kernel (Fin n → E) E) (hQ : IsMarkovKernel Q) :
    IsMarkovKernel (mixKernel w p n Q) := by
  have h1 : IsMarkovKernel (p.kernel n Q) := p.markov n Q hQ
  have h2 (z : (Fin n → E) × E) : 0 ≤ w.toFun n z.1 := w.nonneg n z.1
  have h3 (z : (Fin n → E) × E) : w.toFun n z.1 ≤ 1 := w.le_one n z.1
  exact isMarkovKernel_blend (w.measurable_next n) h2 h3 (keepNext E n) (p.kernel n Q)

theorem mixKernel_apply (n : ℕ) (Q : Kernel (Fin n → E) E) (x : Fin n → E) (y : E) :
    mixKernel w p n Q (x, y) = ENNReal.ofReal (1 - w.toFun n x) • Measure.dirac y +
      ENNReal.ofReal (w.toFun n x) • p.kernel n Q (x, y) := by
  rw [mixKernel, blend_apply, keepNext_apply]

theorem invariant_mixKernel (n : ℕ) (Q : Kernel (Fin n → E) E) (hQ : IsMarkovKernel Q)
    (x : Fin n → E) : (mixKernel w p n Q).sectR x ∘ₘ Q x = Q x := by
  refine comp_eq_of_mixture ((p.kernel n Q).sectR x) (w.nonneg n x) (w.le_one n x)
    (p.invariant n Q hQ x) (K := (mixKernel w p n Q).sectR x) fun y => ?_
  rw [Kernel.sectR_apply, mixKernel_apply, Kernel.sectR_apply]

 
noncomputable def mix : Policy E where
  kernel := mixKernel w p
  markov := isMarkovKernel_mixKernel w p
  invariant := invariant_mixKernel w p

variable (Q₀ : Measure E) [IsProbabilityMeasure Q₀] {a : ℝ} (ha : 0 ≤ a)

 
noncomputable def mixture : Mixture ((mix w p).rule Q₀ ha) where
  weight := w.toFun
  kernel n := p.kernel n ((mix w p).opinion Q₀ a n)
  markov_kernel n := p.markov n _ ((mix w p).isMarkovKernel_opinion Q₀ ha n)
  measurable_weight := w.measurable
  weight_nonneg := w.nonneg
  weight_le_one := w.le_one
  invariant n x := p.invariant n _ ((mix w p).isMarkovKernel_opinion Q₀ ha n) x
  smoothing_eq n x y := by
    exact mixKernel_apply w p n _ x y

theorem mixture_weight (n : ℕ) (x : Fin n → E) : (mixture w p Q₀ ha).weight n x = w.toFun n x :=
  rfl

theorem used_mixture (n : ℕ) (x : Fin n → E) : (mixture w p Q₀ ha).used n x = w.used n x :=
  rfl

 
theorem withinBudget_clip {m : ℕ → ℝ} (h0 : 0 ≤ m 0) (hm : Monotone m) :
    (mixture (w.clip m) p Q₀ ha).WithinBudget m :=
  w.used_clip_le h0 hm

 
noncomputable def refresh : Policy E where
  kernel _ Q := Q.comap Prod.fst measurable_fst
  markov _ Q hQ := inferInstance
  invariant n Q hQ x := by
    have h : (Q.comap Prod.fst measurable_fst : Kernel ((Fin n → E) × E) E).sectR x =
        Kernel.const E (Q x) := by
      ext y : 1
      rw [Kernel.sectR_apply, Kernel.comap_apply, Kernel.const_apply]
    rw [h, Measure.const_comp, measure_univ, one_smul]

theorem mixture_refresh_kernel (n : ℕ) (x : Fin n → E) (y : E) :
    (mixture w refresh Q₀ ha).kernel n (x, y) = ((mix w refresh).rule Q₀ ha).opinion n x :=
  rfl



noncomputable def refresh_boundedOperators {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Ψ : E → H} {B : ℝ} (hΨ : StronglyMeasurable Ψ)
    (hB : ∀ y, ‖Ψ y‖ ≤ B) : (mixture w refresh Q₀ ha).BoundedOperators Ψ 0 where
  op _ _ := 0
  norm_op_le _ _ := by simp
  criterion n x := by
    refine (operatorCriterion_iff hΨ hB
      ((mixture w refresh Q₀ ha).stronglyMeasurable_kernel_average hΨ n x)).2 fun y z => ?_
    simp only [mixture_refresh_kernel, sub_self]
    rfl

end Policy

end CovarianceLoss.Intervention

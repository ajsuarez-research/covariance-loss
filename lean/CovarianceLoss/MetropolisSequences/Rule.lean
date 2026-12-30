import CovarianceLoss.GeneralGains.KernelRuleCases
import CovarianceLoss.MetropolisSequences.HastingsLimit
import CovarianceLoss.MetropolisSequences.Standardized



















namespace CovarianceLoss.MetropolisSequences

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.Intervention CovarianceLoss.FixedKernel
open CovarianceLoss.StationaryPrediction CovarianceLoss.GeneralGains
open scoped ENNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]
  {p₀ : Measure E} {H : Kernel E E} [IsMarkovKernel H] {w : ℕ → ℝ}




noncomputable def madRule (p₀ : Measure E) (H : Kernel E E) [IsMarkovKernel H] (w : ℕ → ℝ) :
    ∀ n, Kernel (Fin n → E) E
  | 0 => Kernel.const _ p₀
  | n + 1 =>
    { toFun := fun x => ENNReal.ofReal (1 - w n) • madRule p₀ H w n (fun i => x i.castSucc) +
        ENNReal.ofReal (w n) •
          metropolisKernel H (madRule p₀ H w n fun i => x i.castSucc) (x (Fin.last n))
      measurable' := measurable_of_countable _ }

theorem madRule_zero (x : Fin 0 → E) : madRule p₀ H w 0 x = p₀ := by
  rw [madRule, Kernel.const_apply]

theorem madRule_succ (n : ℕ) (x : Fin (n + 1) → E) : madRule p₀ H w (n + 1) x =
    ENNReal.ofReal (1 - w n) • madRule p₀ H w n (fun i => x i.castSucc) + ENNReal.ofReal (w n) •
      metropolisKernel H (madRule p₀ H w n fun i => x i.castSucc) (x (Fin.last n)) := by
  rw [madRule]
  rfl

theorem isMarkovKernel_madRule [IsProbabilityMeasure p₀] (h0 : ∀ n, 0 ≤ w n) (h1 : ∀ n, w n ≤ 1)
    (n : ℕ) : IsMarkovKernel (madRule p₀ H w n) := by
  induction n with
  | zero =>
    rw [madRule]
    infer_instance
  | succ n ih =>
    refine ⟨fun x => ⟨?_⟩⟩
    rw [madRule_succ, add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (sub_nonneg.2 (h1 n)) (h0 n),
      sub_add_cancel, ENNReal.ofReal_one]



theorem madRule_harmonic [IsProbabilityMeasure p₀] {a : ℝ} (ha : 0 ≤ a) (n : ℕ)
    (x : Fin n → E) : madRule p₀ H (fun n => (a + n + 1)⁻¹) n x =
      ((Policy.hastings fun n => constProposal H (Fin n → E)).rule p₀ ha).opinion n x := by
  set R := (Policy.hastings fun n => constProposal H (Fin n → E)).rule p₀ ha
  induction n with
  | zero =>
    rw [madRule_zero]
    rfl
  | succ n ih =>
    have h1 := R.update n (Fin.init x) (x (Fin.last n))
    have h2 : R.smoothing n (Fin.init x, x (Fin.last n)) =
        metropolisKernel H (R.opinion n (Fin.init x)) (x (Fin.last n)) :=
      hastings_constProposal H _ _ _
    rw [Fin.snoc_init_self, h2] at h1
    rw [madRule_succ, h1]
    have h3 := ih fun i => x i.castSucc
    rw [h3]
    rfl

 
noncomputable def madKernel (p₀ : Measure E) (H : Kernel E E) [IsMarkovKernel H] (w : ℕ → ℝ)
    (n : ℕ) : Kernel ((Fin n → E) × E) E :=
  hastings (constProposal H (Fin n → E)) (madRule p₀ H w n)

instance (n : ℕ) : IsMarkovKernel (madKernel p₀ H w n) := by
  rw [madKernel]
  infer_instance

theorem madKernel_apply (n : ℕ) (x : Fin n → E) (y : E) :
    madKernel p₀ H w n (x, y) = metropolisKernel H (madRule p₀ H w n x) y :=
  hastings_constProposal H _ x y

theorem sectR_madKernel (n : ℕ) (x : Fin n → E) :
    (madKernel p₀ H w n).sectR x = metropolisKernel H (madRule p₀ H w n x) := by
  ext y : 1
  rw [Kernel.sectR_apply, madKernel_apply]



def IsMadSequence (P : Measure (ℕ → E)) (p₀ : Measure E) (H : Kernel E E) [IsMarkovKernel H]
    (w : ℕ → ℝ) : Prop :=
  ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (madRule p₀ H w n) P

 
theorem exists_isMadSequence [IsProbabilityMeasure p₀] (h0 : ∀ n, 0 ≤ w n) (h1 : ∀ n, w n ≤ 1) :
    ∃ P : Measure (ℕ → E), IsProbabilityMeasure P ∧ IsMadSequence P p₀ H w :=
  have := isMarkovKernel_madRule (p₀ := p₀) (H := H) h0 h1
  exists_hasCondDistrib (madRule p₀ H w)

namespace IsMadSequence

variable {P P' : Measure (ℕ → E)} [IsProbabilityMeasure P]

 
theorem law_eq [IsProbabilityMeasure p₀] [IsProbabilityMeasure P'] (h : IsMadSequence P p₀ H w)
    (h' : IsMadSequence P' p₀ H w) (h0 : ∀ n, 0 ≤ w n) (h1 : ∀ n, w n ≤ 1) : P = P' :=
  have := isMarkovKernel_madRule (p₀ := p₀) (H := H) h0 h1
  eq_of_predictions h h'

 
theorem map_zero [IsProbabilityMeasure p₀] (h : IsMadSequence P p₀ H w) :
    P.map (fun ω => ω 0) = p₀ := by
  have h1 := h 0
  rw [madRule] at h1
  exact h1.hasLaw_of_const.map_eq

variable [IsProbabilityMeasure p₀]

omit [IsProbabilityMeasure P] in


theorem gainRecursion (h : IsMadSequence P p₀ H w) (h0 : ∀ n, 0 ≤ w n) (h1 : ∀ n, w n ≤ 1) :
    GainRecursion P (madRule p₀ H w) (madKernel p₀ H w) w where
  nonneg := h0
  le_one := h1
  predicts := h
  update n := ae_of_all _ fun ω => by
    rw [madRule_succ, madKernel_apply]
    rfl
  invariant n := ae_of_all _ fun ω => by
    have := isMarkovKernel_madRule (p₀ := p₀) (H := H) h0 h1 n
    exact comp_hastings (constProposal H (Fin n → E)) (madRule p₀ H w n) (samplePrefix n ω)

variable [Nonempty E]

 
theorem isCid (h : IsMadSequence P p₀ H w) (h0 : ∀ n, 0 ≤ w n) (h1 : ∀ n, w n ≤ 1) : IsCid P :=
  have := isMarkovKernel_madRule (p₀ := p₀) (H := H) h0 h1
  (h.gainRecursion h0 h1).isCid




theorem exists_directing (h : IsMadSequence P p₀ H w) (h0 : ∀ n, 0 ≤ w n) (h1 : ∀ n, w n ≤ 1) :
    ∃ (M : Kernel (ℕ → E) E) (_ : IsMarkovKernel M),
      IsDirectingMeasure P (madRule p₀ H w) M ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => tvDist (madRule p₀ H w n (samplePrefix n ω)) (M ω)) atTop
        (𝓝 0) := by
  have := isMarkovKernel_madRule (p₀ := p₀) (H := H) h0 h1
  obtain ⟨M, hM, h2⟩ := exists_directing_measure h (h.isCid h0 h1)
  exact ⟨M, hM, h2, ae_tendsto_tvDist h2⟩

end IsMadSequence

end CovarianceLoss.MetropolisSequences

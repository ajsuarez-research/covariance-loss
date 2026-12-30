import CovarianceLoss.GaussianInterval.CellKernel










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

universe u

variable {E : Type u}

 
def initHistory (n : ℕ) (x : Fin (n + 1) → E) : Fin n → E :=
  Fin.init (α := fun _ => E) x

theorem initHistory_snoc (n : ℕ) (x : Fin n → E) (y : E) :
    initHistory n (Fin.snoc (α := fun _ => E) x y) = x :=
  Fin.init_snoc (α := fun _ => E) y x

theorem snoc_initHistory (n : ℕ) (x : Fin (n + 1) → E) :
    Fin.snoc (α := fun _ => E) (initHistory n x) (x (Fin.last n)) = x :=
  Fin.snoc_init_self (α := fun _ => E) x

 
def restrictHistory {m n : ℕ} (h : m ≤ n) (x : Fin n → E) : Fin m → E :=
  fun i => x (Fin.castLE h i)

theorem restrictHistory_self {n : ℕ} (h : n ≤ n) (x : Fin n → E) : restrictHistory h x = x := rfl

theorem restrictHistory_initHistory {m n : ℕ} (h : m ≤ n) (x : Fin (n + 1) → E) :
    restrictHistory h (initHistory n x) = restrictHistory (h.trans n.le_succ) x := rfl

 
def stoppedBy (S : ∀ n, Set (Fin n → E)) : ∀ n, Set (Fin n → E)
  | 0 => S 0
  | n + 1 => initHistory n ⁻¹' stoppedBy S n ∪ S (n + 1)

theorem mem_stoppedBy_succ {S : ∀ n, Set (Fin n → E)} {n : ℕ} {x : Fin (n + 1) → E} :
    x ∈ stoppedBy S (n + 1) ↔ initHistory n x ∈ stoppedBy S n ∨ x ∈ S (n + 1) := Iff.rfl

 
theorem mem_stoppedBy_iff {S : ∀ n, Set (Fin n → E)} {n : ℕ} {x : Fin n → E} :
    x ∈ stoppedBy S n ↔ ∃ m, ∃ h : m ≤ n, restrictHistory h x ∈ S m := by
  induction n with
  | zero =>
    constructor
    · exact fun h => ⟨0, le_rfl, h⟩
    · rintro ⟨m, h, hm⟩
      obtain rfl := Nat.le_zero.1 h
      exact hm
  | succ n ih =>
    rw [mem_stoppedBy_succ, ih]
    constructor
    · rintro (⟨m, h, hm⟩ | h)
      · exact ⟨m, h.trans n.le_succ, hm⟩
      · exact ⟨n + 1, le_rfl, h⟩
    · rintro ⟨m, h, hm⟩
      rcases h.lt_or_eq with h1 | rfl
      · exact Or.inl ⟨m, Nat.lt_succ_iff.1 h1, hm⟩
      · exact Or.inr hm

variable [MeasurableSpace E]

theorem measurable_initHistory (n : ℕ) : Measurable (initHistory (E := E) n) :=
  Measurable.of_eval fun i => measurable_pi_apply i.castSucc

theorem measurable_restrictHistory {m n : ℕ} (h : m ≤ n) :
    Measurable (restrictHistory (E := E) h) :=
  Measurable.of_eval fun i => measurable_pi_apply (Fin.castLE h i)

theorem measurableSet_stoppedBy {S : ∀ n, Set (Fin n → E)} (hS : ∀ n, MeasurableSet (S n)) :
    ∀ n, MeasurableSet (stoppedBy S n)
  | 0 => hS 0
  | n + 1 => (measurable_initHistory n (measurableSet_stoppedBy hS n)).union (hS (n + 1))

namespace HarmonicRule

variable {a : ℝ} (R : HarmonicRule E a) {S : ∀ n, Set (Fin n → E)} (hS : ∀ n, MeasurableSet (S n))

open Classical in


noncomputable def frozenOpinion : ∀ n, Kernel (Fin n → E) E
  | 0 => R.opinion 0
  | n + 1 => Kernel.piecewise (measurable_initHistory n (measurableSet_stoppedBy hS n))
      ((frozenOpinion n).comap (initHistory n) (measurable_initHistory n)) (R.opinion (n + 1))

theorem frozenOpinion_succ_of_mem {n : ℕ} {x : Fin (n + 1) → E}
    (hx : initHistory n x ∈ stoppedBy S n) :
    R.frozenOpinion hS (n + 1) x = R.frozenOpinion hS n (initHistory n x) := by
  classical
  rw [frozenOpinion, Kernel.piecewise_apply]
  exact ite_eq_left hx

theorem frozenOpinion_succ_of_notMem {n : ℕ} {x : Fin (n + 1) → E}
    (hx : initHistory n x ∉ stoppedBy S n) :
    R.frozenOpinion hS (n + 1) x = R.opinion (n + 1) x := by
  classical
  rw [frozenOpinion, Kernel.piecewise_apply]
  exact ite_eq_right hx

 
theorem frozenOpinion_of_notMem {n : ℕ} {x : Fin n → E} (hx : x ∉ stoppedBy S n) :
    R.frozenOpinion hS n x = R.opinion n x := by
  cases n with
  | zero => rfl
  | succ n => exact R.frozenOpinion_succ_of_notMem hS fun h => hx (Or.inl h)

theorem isMarkovKernel_frozenOpinion : ∀ n, IsMarkovKernel (R.frozenOpinion hS n)
  | 0 => R.markov_opinion 0
  | n + 1 => by
    have := isMarkovKernel_frozenOpinion n
    have := R.markov_opinion (n + 1)
    rw [frozenOpinion]
    infer_instance

open Classical in


noncomputable def frozenSmoothing (n : ℕ) : Kernel ((Fin n → E) × E) E :=
  Kernel.piecewise (measurable_fst (measurableSet_stoppedBy hS n))
    ((R.frozenOpinion hS n).comap Prod.fst measurable_fst) (R.smoothing n)

theorem frozenSmoothing_of_mem {n : ℕ} {x : Fin n → E} (hx : x ∈ stoppedBy S n) (y : E) :
    R.frozenSmoothing hS n (x, y) = R.frozenOpinion hS n x := by
  classical
  rw [frozenSmoothing, Kernel.piecewise_apply]
  exact ite_eq_left hx

theorem frozenSmoothing_of_notMem {n : ℕ} {x : Fin n → E} (hx : x ∉ stoppedBy S n) (y : E) :
    R.frozenSmoothing hS n (x, y) = R.smoothing n (x, y) := by
  classical
  rw [frozenSmoothing, Kernel.piecewise_apply]
  exact ite_eq_right hx

theorem ofReal_smul_add_ofReal_smul {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (μ : Measure E) :
    ENNReal.ofReal (1 - γ) • μ + ENNReal.ofReal γ • μ = μ := by
  rw [← add_smul, ← ENNReal.ofReal_add (sub_nonneg.2 h1) h0, sub_add_cancel, ENNReal.ofReal_one,
    one_smul]

 
noncomputable def freeze (ha : 0 ≤ a) : HarmonicRule E a where
  opinion := R.frozenOpinion hS
  smoothing := R.frozenSmoothing hS
  markov_opinion := R.isMarkovKernel_frozenOpinion hS
  markov_smoothing n := by
    have := R.isMarkovKernel_frozenOpinion hS n
    have := R.markov_smoothing n
    rw [frozenSmoothing]
    infer_instance
  invariant n x := by
    have := R.isMarkovKernel_frozenOpinion hS n
    by_cases hx : x ∈ stoppedBy S n
    · have h : (R.frozenSmoothing hS n).sectR x = Kernel.const E (R.frozenOpinion hS n x) := by
        ext y : 1
        rw [Kernel.sectR_apply, Kernel.const_apply, R.frozenSmoothing_of_mem hS hx]
      rw [h, Measure.const_comp, measure_univ, one_smul]
    · have h : (R.frozenSmoothing hS n).sectR x = (R.smoothing n).sectR x := by
        ext y : 1
        rw [Kernel.sectR_apply, Kernel.sectR_apply, R.frozenSmoothing_of_notMem hS hx]
      rw [h, R.frozenOpinion_of_notMem hS hx]
      exact R.invariant n x
  update n x y := by
    by_cases hx : x ∈ stoppedBy S n
    · have h1 : (1 : ℝ) ≤ a + n + 1 := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      rw [R.frozenOpinion_succ_of_mem hS (by rwa [initHistory_snoc]), initHistory_snoc,
        R.frozenSmoothing_of_mem hS hx,
        ofReal_smul_add_ofReal_smul (by positivity) (inv_le_one_of_one_le₀ h1)]
    · rw [R.frozenOpinion_succ_of_notMem hS (by rwa [initHistory_snoc]),
        R.frozenOpinion_of_notMem hS hx, R.frozenSmoothing_of_notMem hS hx]
      exact R.update n x y

theorem freeze_opinion (ha : 0 ≤ a) (n : ℕ) : (R.freeze hS ha).opinion n = R.frozenOpinion hS n :=
  rfl

theorem freeze_smoothing (ha : 0 ≤ a) (n : ℕ) :
    (R.freeze hS ha).smoothing n = R.frozenSmoothing hS n := rfl

end HarmonicRule

end CovarianceLoss.GaussianInterval

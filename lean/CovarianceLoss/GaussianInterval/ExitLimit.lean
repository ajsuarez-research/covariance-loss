import CovarianceLoss.GaussianInterval.HarmonicCoverage
import CovarianceLoss.GaussianInterval.PolyaExit










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath
open scoped ENNReal NNReal Topology

universe u

section Chain

variable {H E : Type u} [MeasurableSpace H] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  (q : (k : ℕ) → Kernel (History H E k) E) [∀ k, IsMarkovKernel (q k)] (h : H)

 
theorem integral_withStart_succ (k : ℕ) {Ψ : History H E (k + 1) → ℝ} (hΨ : Measurable Ψ) {C : ℝ}
    (hC : ∀ w, |Ψ w| ≤ C) :
    ∫ p, Ψ (withStart h (k + 1) p) ∂(continuation q h) =
      ∫ p, ∫ y, Ψ (append (withStart h k p, y)) ∂(q k (withStart h k p)) ∂(continuation q h) := by
  have hm : Measurable fun p : History H E k × E => Ψ (append p) := hΨ.comp measurable_append
  have hi : Integrable (fun p => Ψ (append (withStart h k p, p k))) (continuation q h) :=
    Integrable.of_bound (hm.comp ((measurable_withStart h k).prodMk
      (measurable_pi_apply k))).aestronglyMeasurable C (ae_of_all _ fun p => hC _)
  have h1 := condExp_of_hasCondDistrib (measurable_withStart h k) (measurable_pi_apply k)
    (continuation_draw q h k) (g := fun p => Ψ (append p)) hm.stronglyMeasurable hi
  rw [← integral_congr_ae h1, integral_condExp (measurable_withStart h k).comap_le]
  simp only [withStart_succ]



theorem abs_integral_chain_le {Ψ : ∀ k, History H E k → ℝ} (hΨ : ∀ k, Measurable (Ψ k)) {C : ℝ}
    (hC : ∀ k w, |Ψ k w| ≤ C) {b : ℕ → ℝ}
    (hb : ∀ k p, |∫ y, Ψ (k + 1) (append (withStart h k p, y)) ∂(q k (withStart h k p)) -
      Ψ k (withStart h k p)| ≤ b k) (K : ℕ) :
    |∫ p, Ψ K (withStart h K p) ∂(continuation q h) - Ψ 0 (start h)| ≤
      ∑ k ∈ Finset.range K, b k := by
  induction K with
  | zero =>
    have h0 (p : ℕ → E) : withStart h 0 p = start h :=
      Prod.ext rfl (funext fun i => i.elim0)
    have h1 (c : ℝ) : ∫ _, c ∂(continuation q h) = c := by
      rw [integral_const, probReal_univ, one_smul]
    have h2 : ∫ p, Ψ 0 (withStart h 0 p) ∂(continuation q h) = Ψ 0 (start h) :=
      (integral_congr_ae (ae_of_all _ fun p => congrArg (Ψ 0) (h0 p))).trans (h1 _)
    rw [h2, sub_self, abs_zero, Finset.sum_range_zero]
  | succ K ih =>
    have hm (k : ℕ) : Measurable fun p : ℕ → E => Ψ k (withStart h k p) :=
      (hΨ k).comp (measurable_withStart h k)
    have hi : Integrable (fun p => Ψ K (withStart h K p)) (continuation q h) :=
      Integrable.of_bound (hm K).aestronglyMeasurable C (ae_of_all _ fun p => hC _ _)
    have hsm : StronglyMeasurable fun w : History H E K =>
        ∫ y, Ψ (K + 1) (append (w, y)) ∂(q K w) := by
      have h3 : Measurable fun p : History H E K × E => Ψ (K + 1) (append p) :=
        (hΨ (K + 1)).comp measurable_append
      have h4 := h3.stronglyMeasurable.integral_kernel_prod_right' (κ := q K)
      exact h4
    have hi2 : Integrable (fun p => ∫ y, Ψ (K + 1) (append (withStart h K p, y))
        ∂(q K (withStart h K p))) (continuation q h) :=
      Integrable.of_bound (hsm.comp_measurable (measurable_withStart h K)).aestronglyMeasurable C
        (ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le
          (abs_integral_le_of_abs_le fun y => hC _ _))
    have h1 : |∫ p, Ψ (K + 1) (withStart h (K + 1) p) ∂(continuation q h) -
        ∫ p, Ψ K (withStart h K p) ∂(continuation q h)| ≤ b K := by
      rw [integral_withStart_succ q h K (hΨ (K + 1)) (hC (K + 1)), ← integral_sub hi2 hi]
      exact abs_integral_le_of_abs_le (hb K)
    rw [Finset.sum_range_succ]
    calc |∫ p, Ψ (K + 1) (withStart h (K + 1) p) ∂(continuation q h) - Ψ 0 (start h)|
        ≤ |∫ p, Ψ (K + 1) (withStart h (K + 1) p) ∂(continuation q h) -
            ∫ p, Ψ K (withStart h K p) ∂(continuation q h)| +
          |∫ p, Ψ K (withStart h K p) ∂(continuation q h) - Ψ 0 (start h)| := abs_sub_le _ _ _
      _ ≤ ∑ k ∈ Finset.range K, b k + b K := by linarith

end Chain

section Repeat

variable {E : Type u}

 
def repeats (E : Type u) (n k : ℕ) : Set (History (Fin n → E) E (k + 1)) :=
  {w | ∃ i, w.1 i = w.2 0}

theorem restrictHistory_append {n k : ℕ} (h : n ≤ n + k) (x : Fin n → E) (y : Fin k → E) :
    restrictHistory h (Fin.append x y) = x :=
  funext fun i => Fin.append_left x y i

theorem firstRepeat_append {n k : ℕ} (h : n < n + (k + 1)) {w : History (Fin n → E) E (k + 1)}
    (hw : w ∈ repeats E n k) (hx : Function.Injective w.1) :
    FirstRepeat h (Fin.append w.1 w.2) := by
  obtain ⟨i, hi⟩ := hw
  refine ⟨by rwa [restrictHistory_append], i, ?_⟩
  rw [restrictHistory_append, hi]
  exact (Fin.append_right w.1 w.2 0).symm

theorem append_start_eq {n : ℕ} (x : Fin n → E) (y : E) :
    Fin.append x (append (start x, y)).2 = Fin.snoc (α := fun _ => E) x y := by
  have h : (append (start x, y)).2 = Fin.snoc (α := fun _ => E) Fin.elim0 y := rfl
  rw [h, Fin.append_snoc, Fin.append_elim0]
  rfl

variable [MeasurableSpace E]

theorem measurableSet_repeats [MeasurableEq E] (n k : ℕ) : MeasurableSet (repeats E n k) := by
  have h : repeats E n k = ⋃ i, {w : History (Fin n → E) E (k + 1) | w.1 i = w.2 0} := by
    ext w
    simp only [repeats, mem_ofPred_eq, mem_iUnion]
  rw [h]
  exact MeasurableSet.iUnion fun i => measurableSet_eq_fun
    ((measurable_pi_apply i).comp measurable_fst) ((measurable_pi_apply 0).comp measurable_snd)

end Repeat

theorem sum_clockStep_le {a : ℝ} (ha : 0 < a) (n K : ℕ) :
    ∑ k ∈ Finset.range K, clockStep a n ((n + (k + 1) : ℕ) : ℝ) ≤ 1 := by
  have h1 (K : ℕ) : ∑ k ∈ Finset.range K, clockStep a n ((n + (k + 1) : ℕ) : ℝ) =
      (a + n) / (a + (n + 1 : ℕ)) - (a + n) / (a + (n + (K + 1) : ℕ)) := by
    induction K with
    | zero => rw [Finset.sum_range_zero, zero_add, sub_self]
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, ← clockStep_eq ha (Nat.cast_nonneg n)
        (by exact_mod_cast Nat.le_add_right n (K + 1))]
      have h2 : a + ((n + (K + 1 + 1) : ℕ) : ℝ) = a + ((n + (K + 1) : ℕ) : ℝ) + 1 := by
        push_cast
        ring
      rw [h2]
      ring
  rw [h1]
  have h2 : (0 : ℝ) < a + n := by positivity
  have h3 : (a + n) / (a + (n + 1 : ℕ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    push_cast
    linarith
  have h4 : 0 ≤ (a + n) / (a + (n + (K + 1) : ℕ)) := by positivity
  linarith

end CovarianceLoss.GaussianInterval

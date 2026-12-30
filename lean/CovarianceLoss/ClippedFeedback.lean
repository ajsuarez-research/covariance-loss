import CovarianceLoss.ClippedRule
import CovarianceLoss.ClippedRestart
import CovarianceLoss.GaussianInterval.TriggerClock

open MeasureTheory ProbabilityTheory Set Filter Topology
open CovarianceLoss.JointPath
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

open HarmonicRule

universe u

variable {E : Type u} {a c m : ℝ} {g : E → ℝ} {k : ℕ} {x : Fin k → E}

def AtRepeat (x : Fin k → E) : Prop :=
  x ∈ repeated k ∧ ∀ j : ℕ, ∀ hj : j < k, Function.Injective (restrictHistory hj.le x)

theorem atRepeat_snoc (hx : Function.Injective x) {y : E} (hy : y ∈ range x) :
    AtRepeat (Fin.snoc (α := fun _ => E) x y) := by
  have h := joinedHistory_mem_repeated (x := x) (y := fun _ => y) hy (k := 1) le_rfl
  rw [joinedHistory_succ, joinedHistory_zero] at h
  refine ⟨h, fun j hj => ?_⟩
  have he : restrictHistory hj.le (Fin.snoc (α := fun _ => E) x y) =
      restrictHistory (Nat.le_of_lt_succ hj) x := by
    funext i
    exact Fin.snoc_castSucc (α := fun _ => E) y x (Fin.castLE (Nat.le_of_lt_succ hj) i)
  rw [he]
  exact injective_restrictHistory _ hx

theorem AtRepeat.memory_eq (hx : AtRepeat x) :
    (memory a c m g k x).mass = a + k ∧ (memory a c m g k x).score = 0 := by
  cases k with
  | zero => simp [memory]
  | succ n =>
    have h : initHistory n x ∉ repeated n := fun h => h (hx.2 n n.lt_succ_self)
    rw [← snoc_initHistory n x, memory_snoc]
    simp [advance, h, add_assoc]

theorem repeated_joined (hx : x ∈ repeated k) (i : ℕ) (ω : ℕ → E) :
    joinedHistory x i ω ∈ repeated (k+i) := by
  apply repeated_of_restrict (Nat.le_add_right k i)
  have h : restrictHistory (Nat.le_add_right k i) (joinedHistory x i ω) = x :=
    funext fun j => Fin.append_left x (fun l : Fin i => ω l) j
  rwa [h]

theorem AtRepeat.mass (hx : AtRepeat x) (i : ℕ) (ω : ℕ → E) :
    (memory a c m g (k+i) (joinedHistory x i ω)).mass = a + k := by
  induction i with
  | zero =>
    rw [joinedHistory_zero]
    exact hx.memory_eq.1
  | succ i ih =>
    rw [joinedHistory_succ]
    erw [memory_snoc (n := k+i)]
    simp only [advance, ite_eq_left (repeated_joined hx.1 i ω), ih]

noncomputable def pathScore (a c m : ℝ) (g : E → ℝ) (x : Fin k → E) (i : ℕ) (ω : ℕ → E) :
    ℝ := (memory a c m g (k+i) (joinedHistory x i ω)).score

variable [MeasurableSpace E] [MeasurableEq E]
  (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a) (hc : 0 ≤ c)
  (hg : Measurable g) (hg1 : ∀ z, g z ^ 2 = 1)

include hg1 in
theorem feedback_atRepeat (hx : AtRepeat x) :
    Feedback ((rule Q₀ ha hc hg).future k) ((rule Q₀ ha hc hg).futureSmoothing k) (a+k) c g x
      (pathScore a c (∫ z, g z ∂Q₀) g x) := by
  refine ⟨fun ω => ?_, fun i => ?_, fun i ω => ?_, fun i ω => ?_⟩
  · rw [pathScore, joinedHistory_zero]
    exact hx.memory_eq.2
  · have h : Measurable[futureFiltration E x i] (withStart x i : (ℕ → E) → _) :=
      Measurable.of_comap_le le_rfl
    have hm := (measurable_memory (a := a) (c := c) (m := ∫ z, g z ∂Q₀) hg (k+i)).2.2
    exact hm.stronglyMeasurable.comp_measurable ((measurable_fin_append k i).comp h)
  · rw [pathScore, pathScore, joinedHistory_succ]
    erw [memory_snoc (n := k+i)]
    simp only [advance, ite_eq_left (repeated_joined hx.1 i ω), hx.mass, memory_mean Q₀ ha hc hg hg1,
      add_sub_cancel_left, Nat.cast_add, ← add_assoc, drawDelta]
    rfl
  · have h := rule_smoothed_sign Q₀ ha hc hg hg1 (k+i) (joinedHistory x i ω) (ω i)
    rw [gain, ite_eq_left (repeated_joined hx.1 i ω), hx.mass, Nat.cast_add, ← add_assoc] at h
    exact h


variable [StandardBorelSpace E] [Nonempty E]

include hg1 in
theorem tendsto_rule_atRepeat {k : ℕ → ℕ} {x : ∀ n, Fin (k n) → E}
    (h : ∀ n, AtRepeat (x n)) (hk : Tendsto k atTop atTop)
    (hx : Tendsto (fun n => (rule Q₀ ha hc hg).predictiveMean g (k n) (x n)) atTop (𝓝 0)) :
    Tendsto (fun n => restartLaw (rule Q₀ ha hc hg) g (k n) (x n)) atTop (𝓝 (clippedNormal c)) ∧
    Tendsto (fun n => wassersteinTwo
      (restartLaw (rule Q₀ ha hc hg) g (k n) (x n) : Measure ℝ) (clippedNormal c))
      atTop (𝓝 0) :=
  tendsto_restart (fun n => feedback_atRepeat Q₀ ha hc hg hg1 (h n)) ha hc hg hg1 hk hx

end CovarianceLoss.GaussianInterval.Clipped

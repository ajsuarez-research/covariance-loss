import CovarianceLoss.ClippedInnovation
import CovarianceLoss.GaussianInterval.RepeatTrigger
import CovarianceLoss.Intervention.PolicyRule

open MeasureTheory ProbabilityTheory Set Filter Topology
open CovarianceLoss.Intervention
open scoped ENNReal NNReal Real Classical

namespace CovarianceLoss.GaussianInterval.Clipped

universe u

structure Memory where
  mean : ℝ
  mass : ℝ
  score : ℝ

variable {E : Type u} {a c m : ℝ} {g : E → ℝ}

noncomputable def gain (a c : ℝ) {n : ℕ} (x : Fin n → E) (u : Memory) : ℝ :=
  if x ∈ repeated n then slope c (u.mass / (a + n)) u.score else 1

noncomputable def advance (a c : ℝ) {n : ℕ} (x : Fin n → E) (u : Memory) (z : ℝ) : Memory :=
  ⟨u.mean + (a + n + 1)⁻¹ * (gain a c x u * (z - u.mean)),
   if x ∈ repeated n then u.mass else a + n + 1,
   if x ∈ repeated n then u.score + √u.mass / (a + n + 1) * (z - u.mean) else 0⟩

noncomputable def memory (a c m : ℝ) (g : E → ℝ) : ∀ n, (Fin n → E) → Memory
  | 0, _ => ⟨m, a, 0⟩
  | n+1, x => advance a c (Fin.init x : Fin n → E) (memory a c m g n (Fin.init x)) (g (x (Fin.last n)))

theorem memory_snoc {n : ℕ} (x : Fin n → E) (y : E) :
    memory a c m g (n+1) (Fin.snoc (α := fun _ => E) x y) =
      advance a c x (memory a c m g n x) (g y) := by
  simp only [memory, Fin.init_snoc, Fin.snoc_last]

theorem gain_mem (hc : 0 ≤ c) {n : ℕ} (x : Fin n → E) (u : Memory) :
    gain a c x u ∈ Icc 0 1 := by
  rw [gain]
  split
  · exact slope_mem hc _ _
  exact ⟨zero_le_one, le_rfl⟩

variable [MeasurableSpace E] [MeasurableEq E]

theorem measurable_gain {n : ℕ} {f : (Fin n → E) → Memory}
    (hb : Measurable fun x => (f x).mass) (hl : Measurable fun x => (f x).score) :
    Measurable fun x => gain a c x (f x) := by
  refine Measurable.ite (measurableSet_repeated n) ?_ measurable_const
  exact (continuous_stdCDF.measurable.comp
    ((hl.add measurable_const).div (hb.div measurable_const).sqrt)).sub
    (continuous_stdCDF.measurable.comp
      ((hl.sub measurable_const).div (hb.div measurable_const).sqrt))

theorem measurable_memory (hg : Measurable g) (n : ℕ) :
    Measurable (fun x => (memory a c m g n x).mean) ∧
    Measurable (fun x => (memory a c m g n x).mass) ∧
    Measurable (fun x => (memory a c m g n x).score) := by
  induction n with
  | zero => exact ⟨measurable_const, measurable_const, measurable_const⟩
  | succ n ih =>
    have hm := ih.1.comp (Policy.measurable_init n)
    have hb := ih.2.1.comp (Policy.measurable_init n)
    have hl := ih.2.2.comp (Policy.measurable_init n)
    have hr := (measurableSet_repeated (E := E) n).preimage (Policy.measurable_init n)
    have ht := (measurable_gain (a := a) (c := c) ih.2.1 ih.2.2).comp (Policy.measurable_init n)
    have hz : Measurable fun x : Fin (n+1) → E => g (x (Fin.last n)) :=
      hg.comp (measurable_pi_apply (Fin.last n))
    refine ⟨hm.add (measurable_const.mul (ht.mul (hz.sub hm))), hb.ite hr measurable_const, ?_⟩
    exact (hl.add ((hb.sqrt.div measurable_const).mul (hz.sub hm))).ite hr measurable_const

noncomputable def weights (a m : ℝ) (hc : 0 ≤ c) (hg : Measurable g) : Weights E where
  toFun n x := 1 - gain a c x (memory a c m g n x)
  measurable n := measurable_const.sub (measurable_gain (measurable_memory hg n).2.1
    (measurable_memory hg n).2.2)
  nonneg _ _ := sub_nonneg.mpr (gain_mem hc _ _).2
  le_one _ _ := sub_le_self _ (gain_mem hc _ _).1

end CovarianceLoss.GaussianInterval.Clipped

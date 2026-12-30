import CovarianceLoss.ClippedFeedback
import CovarianceLoss.GaussianInterval.ContinuationMoments
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

open MeasureTheory ProbabilityTheory Set Filter Topology
open CovarianceLoss.JointPath
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

open HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a c : ℝ}
  {R : HarmonicRule E a} {g : E → ℝ}

noncomputable def branchLaw (R : HarmonicRule E a) (hg : Measurable g) (n : ℕ) (x : Fin n → E) (y : E) :
    ProbabilityMeasure ℝ :=
  have := R.isMarkovKernel_terminalLaw hg
  ((R.terminalLaw g (n+1) (Fin.snoc (α := fun _ => E) x y)).map
    (fun z => √n * (z - R.predictiveMean g n x))).toProbabilityMeasure

theorem branchLaw_affine (ha : 0 < a) (hg : Measurable g) (n : ℕ) (x : Fin n → E) (y : E) :
    let u := Fin.snoc (α := fun _ => E) x y
    let b := a + ((n+1 : ℕ) : ℝ)
    let d := R.predictiveMean g (n+1) u - R.predictiveMean g n x
    (branchLaw R hg n x y : Measure ℝ) =
      (restartLaw R g (n+1) u : Measure ℝ).map (fun z => √n / √b * z + √n * d) := by
  intro u b d
  rw [branchLaw, Measure.coe_toProbabilityMeasure, restartLaw_eq hg,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  have hb : √b ≠ 0 := by unfold b; positivity
  change √n * (z - R.predictiveMean g n x) =
    √n / √b * (√b * (z - R.predictiveMean g (n+1) u)) + √n * d
  rw [← mul_assoc, div_mul_cancel₀ _ hb]
  unfold d
  ring

variable {n : ℕ → ℕ} {x : ∀ i, Fin (n i) → E} {y : ℕ → E}

omit [StandardBorelSpace E] [Nonempty E] in
theorem tendsto_branch_mean (ha : 0 < a) (hg : Measurable g) (hg1 : ∀ z, g z ^ 2 = 1)
    (hn : Tendsto n atTop atTop) (hx : Tendsto (fun i => R.predictiveMean g (n i) (x i)) atTop (𝓝 0))
    (y : ℕ → E) :
    let u := fun i => Fin.snoc (α := fun _ => E) (x i) (y i)
    let m := fun i => R.predictiveMean g (n i + 1) (u i)
    Tendsto m atTop (𝓝 0) ∧ Tendsto
      (fun i => √(n i) * (m i - R.predictiveMean g (n i) (x i))) atTop (𝓝 0) := by
  intro u m
  let D := fun i => m i - R.predictiveMean g (n i) (x i)
  have h (i : ℕ) : ‖D i‖ ≤ 2 / (a + 1 + n i) := by
    have hb (z : E) : ‖g z‖ ≤ 1 := (Real.norm_eq_abs _).le.trans (abs_le_one_of_sq_eq_one hg1 z)
    rw [add_right_comm]
    simpa only [mul_one] using! R.norm_meanFeature_snoc_sub_le ha.le hg.stronglyMeasurable hb (n i)
      (x i) (y i)
  have hD : Tendsto D atTop (𝓝 0) := squeeze_zero_norm h
    ((tendsto_const_div_add_nat (a := a+1) 2).comp hn)
  refine ⟨?_, squeeze_zero_norm (fun i => ?_)
    ((tendsto_const_mul_sqrt_div (a := a+1) (by positivity) 2).comp hn)⟩
  · simpa only [D, sub_add_cancel, zero_add] using hD.add hx
  · rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (h i) (Real.sqrt_nonneg _)).trans_eq (by
      simp only [Function.comp_apply]; ring)


theorem tendsto_branch [MeasurableEq E] (Q₀ : Measure E) [IsProbabilityMeasure Q₀]
    (ha : 0 < a) (hc : 0 ≤ c) (hg : Measurable g) (hg1 : ∀ z, g z ^ 2 = 1)
    (hn : Tendsto n atTop atTop) (hi : ∀ i, Function.Injective (x i)) (hy : ∀ i, y i ∈ range (x i))
    (hx : Tendsto (fun i => (rule Q₀ ha hc hg).predictiveMean g (n i) (x i)) atTop (𝓝 0)) :
    Tendsto (fun i => branchLaw (rule Q₀ ha hc hg) hg (n i) (x i) (y i)) atTop
      (𝓝 (clippedNormal c)) := by
  let A := rule Q₀ ha hc hg
  let u := fun i => Fin.snoc (α := fun _ => E) (x i) (y i)
  let L := fun i => restartLaw A g (n i + 1) (u i)
  let D := fun i => √(n i) * (A.predictiveMean g (n i + 1) (u i) - A.predictiveMean g (n i) (x i))
  let r := fun i => √(n i) / √(a + ((n i + 1 : ℕ) : ℝ))
  obtain ⟨hm, hd⟩ := tendsto_branch_mean ha hg hg1 hn hx y
  have hl : Tendsto L atTop (𝓝 (clippedNormal c)) :=
    (tendsto_rule_atRepeat Q₀ ha hc hg hg1 (fun i => atRepeat_snoc (hi i) (hy i))
      ((tendsto_add_atTop_nat 1).comp hn) hm).1
  have hr : Tendsto r atTop (𝓝 1) := by
    simpa only [r, Nat.cast_add, Nat.cast_one, ← add_assoc, Function.comp_apply,
      Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_one] using ((tendsto_nat_div_add ha).comp hn).sqrt
  have hp : Tendsto (fun i => diracProba (r i, D i)) atTop (𝓝 (diracProba (1, (0 : ℝ)))) :=
    (continuous_diracProba.tendsto _).comp (hr.prodMk_nhds hd)
  have hprod : Tendsto (fun i => (diracProba (r i, D i)).prod (L i)) atTop
      (𝓝 ((diracProba ((1 : ℝ), (0 : ℝ))).prod (clippedNormal c))) :=
    (ProbabilityMeasure.continuous_prod.tendsto _).comp (hp.prodMk_nhds hl)
  let T : (ℝ × ℝ) × ℝ → ℝ := fun z => z.1.1 * z.2 + z.1.2
  have ht : Continuous T := by unfold T; fun_prop
  have he (r d : ℝ) (μ : ProbabilityMeasure ℝ) :
      (((diracProba (r,d)).prod μ).map T : Measure ℝ) =
        (μ : Measure ℝ).map (fun z => r*z+d) := by
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
    change ((Measure.dirac _).prod _).map T = _
    rw [Measure.dirac_prod, Measure.map_map ht.measurable measurable_prodMk_left]
    rfl
  have hz : ((diracProba ((1 : ℝ), (0 : ℝ))).prod (clippedNormal c)).map T = clippedNormal c := by
    apply Subtype.ext
    refine (he 1 0 (clippedNormal c)).trans ?_
    simp
  rw [← hz]
  refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hprod ht).congr
    fun i => Subtype.ext ?_
  exact (he (r i) (D i) (L i)).trans (branchLaw_affine (R := A) ha hg (n i) (x i) (y i)).symm

end CovarianceLoss.GaussianInterval.Clipped

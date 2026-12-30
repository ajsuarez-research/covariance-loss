import CovarianceLoss.ClippedAffine
import CovarianceLoss.ClippedExample

open MeasureTheory ProbabilityTheory Set Filter Topology
open CovarianceLoss.JointPath
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

open HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] [MeasurableEq E]
  {a c : ℝ} {g : E → ℝ} (Q₀ : Measure E) [IsProbabilityMeasure Q₀]
  (ha : 0 < a) (hc : 0 ≤ c) (hg : Measurable g) (hg1 : ∀ y, g y ^ 2 = 1)
  {n : ℕ → ℕ} {x : ∀ j, Fin (n j) → E}

include hg1

theorem tendsto_repeat_distance {y : ℕ → E}
    (hn : Tendsto n atTop atTop) (hi : ∀ i, Function.Injective (x i)) (hy : ∀ i, y i ∈ range (x i))
    (hx : Tendsto (fun i => (rule Q₀ ha hc hg).predictiveMean g (n i) (x i)) atTop (𝓝 0)) :
    Tendsto (fun i => wassersteinTwo (branchLaw (rule Q₀ ha hc hg) hg (n i) (x i) (y i) : Measure ℝ)
      (clippedNormal c : Measure ℝ)) atTop (𝓝 0) := by
  let A := rule Q₀ ha hc hg
  let u := fun i => Fin.snoc (α := fun _ => E) (x i) (y i)
  let L := fun i => restartLaw A g (n i + 1) (u i)
  let r := fun i => √(n i) / √(a + ((n i + 1 : ℕ) : ℝ))
  obtain ⟨hm, hd⟩ := tendsto_branch_mean ha hg hg1 hn hx y
  have hl : Tendsto (fun i => wassersteinTwo (L i : Measure ℝ) (clippedNormal c : Measure ℝ)) atTop (𝓝 0) :=
    (tendsto_rule_atRepeat Q₀ ha hc hg hg1 (fun i => atRepeat_snoc (hi i) (hy i))
      ((tendsto_add_atTop_nat 1).comp hn) hm).2
  have hr : Tendsto r atTop (𝓝 1) := by
    simpa only [r, Nat.cast_add, Nat.cast_one, ← add_assoc, Function.comp_apply,
      Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_one] using ((tendsto_nat_div_add ha).comp hn).sqrt
  refine (tendsto_affine_distance (integrable_sq_clippedNormal hc) hl hr hd).congr fun i => ?_
  rw [branchLaw_affine (R := A) ha hg (n i) (x i) (y i)]

theorem tendsto_max_branch (hn : Tendsto n atTop atTop) (hi : ∀ i, Function.Injective (x i))
    (hx : Tendsto (fun i => (rule Q₀ ha hc hg).predictiveMean g (n i) (x i)) atTop (𝓝 0)) :
    let A := rule Q₀ ha hc hg
    Tendsto (fun i => ⨆ j, wassersteinTwo (branchLaw A hg (n i) (x i) (x i j) : Measure ℝ)
      (clippedNormal c : Measure ℝ)) atTop (𝓝 0) := by
  intro A
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hn.eventually_gt_atTop 0)
  let D (i : ℕ) (j : Fin (n i)) :=
    wassersteinTwo (branchLaw A hg (n i) (x i) (x i j) : Measure ℝ) (clippedNormal c : Measure ℝ)
  have hm (i : ℕ) : ∃ j, (⨆ k, D (i+N) k) = D (i+N) j := by
    have h : Nonempty (Fin (n (i+N))) := ⟨⟨0, hN _ (Nat.le_add_left N i)⟩⟩
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image _ (D (i+N)) (Finset.univ_nonempty_iff.mpr h)
    exact ⟨j, le_antisymm (iSup_le fun k => hj k (Finset.mem_univ _)) (le_iSup _ _)⟩
  choose j hj using hm
  rw [← tendsto_add_atTop_iff_nat N]
  exact (tendsto_repeat_distance Q₀ ha hc hg hg1 (hn.comp (tendsto_add_atTop_nat N))
    (x := fun i => x (i+N)) (fun i => hi (i+N)) (fun i => mem_range_self (j i))
    (hx.comp (tendsto_add_atTop_nat N))).congr fun i => (hj i).symm

theorem tendsto_by_branch_coupling (hn : Tendsto n atTop atTop) (hi : ∀ i, Function.Injective (x i))
    (hx : Tendsto (fun i => (rule Q₀ ha hc hg).predictiveMean g (n i) (x i)) atTop (𝓝 0)) :
    let A := rule Q₀ ha hc hg
    Tendsto (fun i => wassersteinTwo (centredErrorLaw (A.terminalLaw g) (n i) (x i))
      (clippedNormal c)) atTop (𝓝 0) := by
  intro A
  let w (i : ℕ) := ENNReal.ofReal (a / (a + n i))
  have hw : Tendsto w atTop (𝓝 0) := by
    simpa only [w, Function.comp_def, ENNReal.ofReal_zero] using!
      ENNReal.tendsto_ofReal ((tendsto_const_div_add_nat (a := a) a).comp hn)
  have hq : (∫⁻ y, ENNReal.ofReal (y ^ 2) ∂(clippedNormal c : Measure ℝ)) ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_sq_clippedNormal hc)
      (ae_of_all _ fun x => sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  have hr := ENNReal.Tendsto.const_mul (a := 3) hw (Or.inr (by simp))
  have hs := (ENNReal.continuous_rpow_const (y := 1 / 2)).continuousAt.tendsto.comp hr
  have hb := ENNReal.Tendsto.const_mul (a := 2)
    (hs.add (ENNReal.Tendsto.mul_const hw (Or.inr hq))) (Or.inr (by simp))
  let D (i : ℕ) (j : Fin (n i)) := wassersteinTwo (branchLaw A hg (n i) (x i) (x i j) : Measure ℝ)
    (clippedNormal c)
  have hmax : Tendsto (fun i => ⨆ j, D i j) atTop (𝓝 0) :=
    tendsto_max_branch Q₀ ha hc hg hg1 hn hi hx
  have hd := (ENNReal.continuous_rpow_const (y := 2)).continuousAt.tendsto.comp hmax
  have he := hb.add hd
  simp only [Function.comp_def, mul_zero, zero_mul,
    ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2), add_zero, ENNReal.rpow_ofNat,
    zero_pow (by decide : 2 ≠ 0)] at he
  have hsq : Tendsto (fun i => quadraticTransportSq
      (centredErrorLaw (A.terminalLaw g) (n i) (x i)) (clippedNormal c)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he (fun _ => bot_le)
      fun i => ?_
    rw [← wassersteinTwo_sq_eq_quadraticTransportSq]
    exact rule_cost_le Q₀ ha hc hg hg1 (hi i) (clippedNormal c) (fun j => le_iSup (D i) j)
  have h := (ENNReal.continuous_rpow_const (y := 1 / 2)).continuousAt.tendsto.comp hsq
  rw [ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)] at h
  exact h

end CovarianceLoss.GaussianInterval.Clipped

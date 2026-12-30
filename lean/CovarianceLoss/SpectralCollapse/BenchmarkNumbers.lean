import CovarianceLoss.GaussianInterval.SingleLevelNumbers
import CovarianceLoss.SpectralCollapse.RadiusMoment
import CovarianceLoss.SpectralCollapse.ScheduleCoverage











namespace CovarianceLoss.SpectralCollapse

open Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.SingleLevel
open scoped Topology

section FixedPoint

 
def fixedPoint (A B D : ℕ → ℕ) (c M : ℕ) : ℕ → ℕ
  | 0 => c
  | i + 1 => (A i * fixedPoint A B D c M i + B i * M) / D i

 
theorem fixedPoint_bounds {A B D : ℕ → ℕ} {c M : ℕ} {s : ℕ → ℝ} (hD : ∀ i, 0 < D i)
    (hA : ∀ i, A i ≤ D i) (h0 : (c : ℝ) ≤ M * s 0 ∧ M * s 0 ≤ c + 1)
    (hs : ∀ i, (D i : ℝ) * s (i + 1) = A i * s i + B i) (i : ℕ) :
    (fixedPoint A B D c M i : ℝ) ≤ M * s i ∧ M * s i ≤ fixedPoint A B D c M i + (i + 1) := by
  induction i with
  | zero => simpa [fixedPoint] using h0
  | succ i ih =>
    set F := fixedPoint A B D c M i with hF
    set X := A i * F + B i * M with hX
    have hD' : (0 : ℝ) < D i := by exact_mod_cast hD i
    have hX' : (X : ℝ) = A i * F + B i * M := by rw [hX]; push_cast; ring
    have h1 : ((X / D i : ℕ) : ℝ) * D i ≤ X := by exact_mod_cast Nat.div_mul_le_self X (D i)
    have h2 : (X : ℝ) ≤ ((X / D i : ℕ) + 1) * D i := by
      have h4 := Nat.div_add_mod X (D i)
      have h5 := Nat.mod_lt X (hD i)
      have h6 : X ≤ (X / D i + 1) * D i := by
        rw [add_mul, one_mul, mul_comm]
        lia
      exact_mod_cast h6
    have h3 : (D i : ℝ) * (M * s (i + 1)) = A i * (M * s i) + B i * M := by
      linear_combination (M : ℝ) * hs i
    have hA0 : (0 : ℝ) ≤ A i := Nat.cast_nonneg _
    have hA' : (A i : ℝ) ≤ D i := by exact_mod_cast hA i
    have hfix : fixedPoint A B D c M (i + 1) = X / D i := rfl
    rw [hfix]
    constructor
    · refine le_of_mul_le_mul_left ?_ hD'
      rw [h3]
      nlinarith [mul_le_mul_of_nonneg_left ih.1 hA0]
    · refine le_of_mul_le_mul_left ?_ hD'
      rw [h3]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left ih.2 hA0,
        mul_le_mul_of_nonneg_right hA' (by positivity : (0 : ℝ) ≤ i + 1)]

end FixedPoint



theorem tsum_inv_sq_sharp {x c : ℝ} (hx : 1 ≤ x) (hc : c * (1 - c) ≤ (1 - 2 * c) * x)
    (hc1 : c < 1 / 2) :
    (x - c)⁻¹ ≤ ∑' k : ℕ, ((x + k) ^ 2)⁻¹ ∧ ∑' k : ℕ, ((x + k) ^ 2)⁻¹ ≤ (x - 1 / 2)⁻¹ := by
  have h1 := hasSum_inv_mul_inv_succ (b := x - c) (by linarith)
  have h2 := hasSum_inv_mul_inv_succ (b := x - 1 / 2) (by linarith)
  have hle (k : ℕ) : ((x + k) ^ 2)⁻¹ ≤ (x - 1 / 2 + k)⁻¹ * (x - 1 / 2 + k + 1)⁻¹ := by
    have h3 : (0 : ℝ) < x - 1 / 2 + k := by linarith [k.cast_nonneg (α := ℝ)]
    rw [← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    nlinarith
  have hge (k : ℕ) : (x - c + k)⁻¹ * (x - c + k + 1)⁻¹ ≤ ((x + k) ^ 2)⁻¹ := by
    have h3 : (0 : ℝ) < x + k := by linarith [k.cast_nonneg (α := ℝ)]
    rw [← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 2 * c) (k.cast_nonneg (α := ℝ))]
  have hs : Summable fun k : ℕ => ((x + k) ^ 2)⁻¹ :=
    Summable.of_nonneg_of_le (fun k => by positivity) hle h2.summable
  exact ⟨h1.tsum_eq ▸ h1.summable.tsum_le_tsum hge hs, h2.tsum_eq ▸ hs.tsum_le_tsum hle h2.summable⟩

namespace StepWeights

variable {w : StepWeights}

 
theorem sub_half_sq_le_tailFactor {n : ℕ} (hs : Summable fun k => w (n + k) ^ 2) :
    w.tailSum n - w.tailSum n ^ 2 / 2 ≤ w.tailFactor n := by
  have h1 : Tendsto (fun K => Real.exp (-∑ k ∈ range K, w (n + k) ^ 2)) atTop
      (𝓝 (Real.exp (-w.tailSum n))) :=
    (Real.continuous_exp.tendsto _).comp hs.hasSum.tendsto_sum_nat.neg
  have h2 : 1 - w.tailFactor n ≤ Real.exp (-w.tailSum n) := by
    refine le_of_tendsto_of_tendsto' (w.tendsto_prod n) h1 fun K => ?_
    rw [← sum_neg_distrib, Real.exp_sum]
    exact prod_le_prod₀ (fun k _ => (w.sq_mem (n + k)).1) fun k _ =>
      Real.one_sub_le_exp_neg _
  have h3 : Real.exp (-w.tailSum n) ≤ 1 - w.tailSum n + w.tailSum n ^ 2 / 2 := by
    have h4 := le_expPoly_odd 1 (w.tailSum_nonneg n)
    norm_num [expPoly, Finset.sum_range_succ] at h4
    linarith
  linarith

 
theorem benchmark_mem {n : ℕ} {s₁ s₂ v₁ v₂ q₁ q₂ : ℝ} (hs : 0 < s₁)
    (hs' : s₁ ≤ w.sampleFactor n ∧ w.sampleFactor n ≤ s₂)
    (hv : v₁ ≤ w.tailFactor n ∧ w.tailFactor n ≤ v₂) (h1 : q₁ ^ 2 * s₂ ≤ v₁)
    (h2 : v₂ ≤ q₂ ^ 2 * s₁) (h0 : 0 ≤ q₁) (h0' : 0 ≤ q₂) :
    2 * stdCDF (1.9599 * q₁) - 1 ≤ w.benchmark (1 / 20) n ∧
      w.benchmark (1 / 20) n ≤ 2 * stdCDF (1.959967 * q₂) - 1 := by
  have hz := barrier_mem
  have hz' : barrier (1 / 20) = normalQuantile (1 - 1 / 20 / 2) := rfl
  rw [hz'] at hz
  have hsn : 0 < w.sampleFactor n := hs.trans_le hs'.1
  have h3 : q₁ ≤ √(w.tailFactor n / w.sampleFactor n) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hsn]
    exact ((mul_le_mul_of_nonneg_left hs'.2 (sq_nonneg _)).trans h1).trans hv.1
  have h4 : √(w.tailFactor n / w.sampleFactor n) ≤ q₂ := by
    refine Real.sqrt_le_iff.2 ⟨h0', ?_⟩
    rw [div_le_iff₀ hsn]
    exact (hv.2.trans h2).trans (mul_le_mul_of_nonneg_left hs'.1 (sq_nonneg _))
  rw [benchmark]
  constructor
  · have h5 := strictMono_stdCDF.monotone (mul_le_mul hz.1.le h3 h0 (by linarith [hz.1]))
    linarith
  · have h5 := strictMono_stdCDF.monotone (mul_le_mul hz.2.le h4 (Real.sqrt_nonneg _)
      (by norm_num))
    linarith

 
theorem lt_two_mul_stdCDF {x p t : ℝ} (n : ℕ) (hx : 0 ≤ x) (hp : 0 < p) (h : p < cdfPoly (2 * n) x)
    (ht : t ≤ 2 * 0.39894228040 * p) : t < 2 * stdCDF x - 1 := by
  have h1 := cdfPoly_even_le n hx
  have h2 := inv_sqrt_two_pi_mem.1
  nlinarith

 
theorem two_mul_stdCDF_lt {x p t : ℝ} (n : ℕ) (hx : 0 ≤ x) (hp : 0 < p)
    (h : cdfPoly (2 * n + 1) x < p) (ht : 2 * 0.39894228041 * p ≤ t) : 2 * stdCDF x - 1 < t := by
  have h1 := le_cdfPoly_odd n hx
  have h2 := inv_sqrt_two_pi_mem
  nlinarith [h2.1, h2.2]

section Critical

 
noncomputable def critical : StepWeights :=
  gain (a := 2) (g := 1 / 2) (by norm_num) (by norm_num)

theorem critical_apply (i : ℕ) : critical i = 1 / 2 / (2 + i + 1) := rfl

theorem critical_fixedPoint :
    fixedPoint (fun i => (2 * i + 5) ^ 2) (fun _ => 1) (fun i => (2 * i + 6) ^ 2) 0 (10 ^ 30) 1000 =
      1518632074634468350201538149 := by
  decide +kernel

theorem critical_sampleFactor_mem : (0.0015186320746344 : ℝ) ≤ critical.sampleFactor 1000 ∧
    critical.sampleFactor 1000 ≤ 0.0015186320746345 := by
  have h := fixedPoint_bounds (A := fun i => (2 * i + 5) ^ 2) (B := fun _ => 1)
    (D := fun i => (2 * i + 6) ^ 2) (c := 0) (M := 10 ^ 30) (s := critical.sampleFactor)
    (fun i => by positivity) (fun i => Nat.pow_le_pow_left (by lia) 2)
    (by simp [sampleFactor_zero]) (fun i => by
      rw [sampleFactor_succ, critical_apply]
      have h1 : (2 + i + 1 : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring) 1000
  rw [critical_fixedPoint] at h
  norm_num at h
  constructor <;> linarith [h.1, h.2]

theorem critical_tailSum_mem : (1 / 4 : ℝ) * (1003 - 0.499)⁻¹ ≤ critical.tailSum 1000 ∧
    critical.tailSum 1000 ≤ 1 / 4 * (1003 - 1 / 2)⁻¹ := by
  have h1 : critical.tailSum 1000 = 1 / 4 * ∑' k : ℕ, (((1003 : ℝ) + k) ^ 2)⁻¹ := by
    rw [tailSum, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [critical_apply]
    push_cast
    have h2 : (1003 + k : ℝ) ≠ 0 := by positivity
    rw [show (2 + (1000 + k) + 1 : ℝ) = 1003 + k by ring]
    field_simp
    norm_num
  obtain ⟨h2, h3⟩ := tsum_inv_sq_sharp (x := 1003) (c := 0.499) (by norm_num) (by norm_num)
    (by norm_num)
  rw [h1]
  constructor <;> linarith

 
theorem critical_benchmark_1000 : |critical.benchmark (1 / 20) 1000 - 0.5729| < 0.00005 := by
  have hreg := gain_isRegular (w := critical) (a := 2) (g := 1 / 2) (by norm_num) (by norm_num)
    critical_apply
  have hT := critical_tailSum_mem
  have h1 := sub_half_sq_le_tailFactor (hreg.summable_tail 1000)
  have h2 := (critical.tailFactor_bounds (hreg.summable_tail 1000)).2
  have h0 := critical.tailSum_nonneg 1000
  have hlow : (0.00024934521 : ℝ) ≤ critical.tailFactor 1000 := by
    have h3 := pow_le_pow_left₀ h0 hT.2 2
    norm_num at hT h3
    linarith [hT.1]
  have hupp : critical.tailFactor 1000 ≤ (0.00024937656 : ℝ) := by
    norm_num at hT
    linarith [hT.2]
  obtain ⟨h3, h4⟩ := benchmark_mem (n := 1000) (q₁ := 0.4052044) (q₂ := 0.4052300) (by norm_num)
    critical_sampleFactor_mem ⟨hlow, hupp⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : (0.57289 : ℝ) < 2 * stdCDF (1.9599 * 0.4052044) - 1 := by
    refine lt_two_mul_stdCDF (p := 0.71802) 4 (by norm_num) (by norm_num) ?_ (by norm_num)
    norm_num [cdfPoly, Finset.sum_range_succ, Nat.factorial]
  have h6 : 2 * stdCDF (1.959967 * 0.4052300) - 1 < (0.572945 : ℝ) := by
    refine two_mul_stdCDF_lt (p := 0.7180788) 4 (by norm_num) (by norm_num) ?_ (by norm_num)
    norm_num [cdfPoly, Finset.sum_range_succ, Nat.factorial]
  rw [abs_lt]
  constructor <;> linarith

end Critical

 
theorem three_quarters_limit :
    |2 * stdCDF (normalQuantile (1 - 1 / 20 / 2) * √(2 * (3 / 4) - 1)) - 1 - 0.8342| < 0.00005 := by
  have hz := barrier_mem
  have hz' : barrier (1 / 20) = normalQuantile (1 - 1 / 20 / 2) := rfl
  rw [hz'] at hz
  have h1 : (0.7071067 : ℝ) ≤ √(2 * (3 / 4) - 1) := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : √(2 * (3 / 4) - 1) ≤ (0.7071068 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h3 := strictMono_stdCDF.monotone
    (mul_le_mul hz.1.le h1 (by norm_num) (by linarith [hz.1]))
  have h4 := strictMono_stdCDF.monotone
    (mul_le_mul hz.2.le h2 (Real.sqrt_nonneg _) (by norm_num))
  have h5 : (0.83420 : ℝ) < 2 * stdCDF (1.9599 * 0.7071067) - 1 := by
    refine lt_two_mul_stdCDF (p := 1.045515) 5 (by norm_num) (by norm_num) ?_ (by norm_num)
    norm_num [cdfPoly, Finset.sum_range_succ, Nat.factorial]
  have h6 : 2 * stdCDF (1.959967 * 0.7071068) - 1 < (0.83424 : ℝ) := by
    refine two_mul_stdCDF_lt (p := 1.04556) 5 (by norm_num) (by norm_num) ?_ (by norm_num)
    norm_num [cdfPoly, Finset.sum_range_succ, Nat.factorial]
  rw [abs_lt]
  constructor <;> linarith

end StepWeights

end CovarianceLoss.SpectralCollapse

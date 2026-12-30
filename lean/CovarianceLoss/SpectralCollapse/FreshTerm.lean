import CovarianceLoss.GaussianInterval.RowSumCLT
import CovarianceLoss.SpectralCollapse.RiemannSum
import CovarianceLoss.SpectralCollapse.WindowDecomposition











namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Finset Filter CovarianceLoss.GaussianInterval
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u

theorem continuousOn_algPow {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A : 𝔸) : ContinuousOn (algPow A) (Set.Ioi 0) := by
  have : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  refine NormedSpace.exp_continuous.comp_continuousOn ?_
  exact (Real.continuousOn_log.mono fun x hx => ne_of_gt hx).smul continuousOn_const

namespace GainRecursion

variable {E : Type u} [MeasurableSpace E] {P : Measure E} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] (R : GainRecursion P H) (A : H →L[ℝ] H) {k n : ℕ} {L : ℝ}

 
noncomputable def projMoment (t : H) (T : H →L[ℝ] H) : ℝ := ∫ y, ⟪t, T (A (R.noise y))⟫ ^ 2 ∂P

 
noncomputable def limitVar (L : ℝ) (t : H) : ℝ :=
  ∫ x in L⁻¹..1, (x ^ 2)⁻¹ * R.projMoment A t (algPow A x)

theorem projMoment_nonneg (t : H) (T : H →L[ℝ] H) : 0 ≤ R.projMoment A t T :=
  integral_nonneg fun _ => sq_nonneg _

theorem limitVar_nonneg (hL : 1 ≤ L) (t : H) : 0 ≤ R.limitVar A L t :=
  intervalIntegral.integral_nonneg (inv_le_one_of_one_le₀ hL) fun x _ =>
    mul_nonneg (by positivity) (R.projMoment_nonneg A t _)

 
theorem inner_freshTerm (t : H) (ω : ℕ → E) :
    ⟪t, R.freshTerm A k n ω⟫ =
      ∑ i ∈ Ico k n, √n * ((i : ℝ) + 1)⁻¹ * ⟪t, windowProd A (i + 1) n (A (R.noise (ω i)))⟫ := by
  rw [freshTerm, inner_smul_right, inner_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, mul_assoc]

theorem abs_inner_apply_le (t : H) (T : H →L[ℝ] H) (y : E) :
    |⟪t, T (A (R.noise y))⟫| ≤ ‖t‖ * (‖T‖ * (‖A‖ * R.noiseBound)) := by
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (R.norm_noise_le y) (norm_nonneg _))

section Finite

variable [Fintype E] [MeasurableSingletonClass E] [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem stronglyMeasurable_freshTerm (k n : ℕ) : StronglyMeasurable (R.freshTerm A k n) := by
  unfold freshTerm
  refine StronglyMeasurable.const_smul (Finset.stronglyMeasurable_fun_sum _ fun i _ => ?_) _
  exact (StronglyMeasurable.of_discrete (f := fun y => ((i : ℝ) + 1)⁻¹ •
    windowProd A (i + 1) n (A (R.noise y)))).comp_measurable (measurable_pi_apply i)



theorem indepFun_freshTerm [MeasurableSpace H] [BorelSpace H] {F : Type*} [MeasurableSpace F]
    (h : (Fin k → E) → F) :
    IndepFun (fun ω => h (samplePrefix k ω)) (R.freshTerm A k n)
      (Measure.infinitePi fun _ : ℕ => P) := by
  have hind0 : iIndepFun (fun (i : ℕ) (ω : ℕ → E) => ω i) (Measure.infinitePi fun _ : ℕ => P) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := fun _ => id) fun _ => measurable_id
  have h1 := hind0.indepFun_finset (range k) (Ico k n)
    (disjoint_left.2 fun i hi hi' => by
      have := mem_range.1 hi
      have := (mem_Ico.1 hi').1
      omega) fun i => measurable_pi_apply i
  have h2 := h1.comp (φ := fun z : (range k → E) => h fun i : Fin k => z ⟨i, mem_range.2 i.2⟩)
    (ψ := fun z : (Ico k n → E) => √(n : ℝ) • ∑ i : Ico k n, (((i : ℕ) : ℝ) + 1)⁻¹ •
      windowProd A ((i : ℕ) + 1) n (A (R.noise (z i)))) (measurable_of_countable _)
      (measurable_of_countable _)
  refine h2.congr (ae_of_all _ fun ω => rfl) (ae_of_all _ fun ω => ?_)
  simp only [Function.comp_apply]
  rw [freshTerm]
  congr 1
  exact sum_coe_sort (Ico k n) fun i => ((i : ℝ) + 1)⁻¹ •
    windowProd A (i + 1) n (A (R.noise (ω i)))

omit [Fintype E] [MeasurableSingletonClass E] in
theorem projMoment_le (t : H) (T : H →L[ℝ] H) :
    R.projMoment A t T ≤ (‖t‖ * (‖T‖ * (‖A‖ * R.noiseBound))) ^ 2 := by
  have h1 := norm_integral_le_of_norm_le_const (μ := P)
    (f := fun y => ⟪t, T (A (R.noise y))⟫ ^ 2) (C := (‖t‖ * (‖T‖ * (‖A‖ * R.noiseBound))) ^ 2)
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (R.abs_inner_apply_le A t T y) 2)
  rw [probReal_univ, mul_one] at h1
  exact (Real.le_norm_self _).trans h1

 
theorem abs_projMoment_sub_le (t : H) (T S : H →L[ℝ] H) :
    |R.projMoment A t T - R.projMoment A t S| ≤
      (‖t‖ * (‖A‖ * R.noiseBound)) ^ 2 * (‖T - S‖ * (‖T‖ + ‖S‖)) := by
  have h0 : R.projMoment A t T - R.projMoment A t S =
      ∫ y, (⟪t, T (A (R.noise y))⟫ ^ 2 - ⟪t, S (A (R.noise y))⟫ ^ 2) ∂P := by
    rw [integral_sub Integrable.of_finite Integrable.of_finite]
    rfl
  have h1 := norm_integral_le_of_norm_le_const (μ := P)
    (f := fun y => ⟪t, T (A (R.noise y))⟫ ^ 2 - ⟪t, S (A (R.noise y))⟫ ^ 2)
    (C := (‖t‖ * (‖A‖ * R.noiseBound)) ^ 2 * (‖T - S‖ * (‖T‖ + ‖S‖))) (ae_of_all _ fun y => by
      have h2 : ⟪t, T (A (R.noise y))⟫ ^ 2 - ⟪t, S (A (R.noise y))⟫ ^ 2 =
          ⟪t, (T - S) (A (R.noise y))⟫ *
            (⟪t, T (A (R.noise y))⟫ + ⟪t, S (A (R.noise y))⟫) := by
        rw [sub_apply, inner_sub_right]
        ring
      rw [h2, Real.norm_eq_abs, abs_mul]
      have h3 := R.abs_inner_apply_le A t (T - S) y
      have h4 := (abs_add_le _ _).trans
        (add_le_add (R.abs_inner_apply_le A t T y) (R.abs_inner_apply_le A t S y))
      refine (mul_le_mul h3 h4 (abs_nonneg _) ((abs_nonneg _).trans h3)).trans (le_of_eq ?_)
      ring)
  rw [probReal_univ, mul_one, ← h0] at h1
  exact h1

theorem continuous_projMoment (t : H) : Continuous (R.projMoment A t) := by
  rw [continuous_iff_continuousAt]
  intro S
  set c : ℝ := (‖t‖ * (‖A‖ * R.noiseBound)) ^ 2 with hc
  have h1 : Tendsto (fun T : H →L[ℝ] H => c * (‖T - S‖ * (‖T‖ + ‖S‖))) (𝓝 S) (𝓝 0) := by
    have h : Continuous fun T : H →L[ℝ] H => c * (‖T - S‖ * (‖T‖ + ‖S‖)) := by fun_prop
    simpa using h.tendsto S
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun T => R.abs_projMoment_sub_le A t T S) h1

theorem continuousOn_limitVar_integrand [CompleteSpace H] (t : H) :
    ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹ * R.projMoment A t (algPow A x)) (Set.Ioc 0 1) := by
  have h2 : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹) (Set.Ioc 0 1) :=
    (continuousOn_id.pow 2).inv₀ fun x hx => pow_ne_zero 2 (ne_of_gt hx.1)
  have h3 : ContinuousOn (fun x : ℝ => R.projMoment A t (algPow A x)) (Set.Ioc 0 1) :=
    (R.continuous_projMoment A t).comp_continuousOn
      ((continuousOn_algPow A).mono fun x hx => hx.1)
  exact h2.mul h3

variable [CompleteSpace H]

 
theorem tendsto_sum_projMoment (hL : 1 ≤ L) (t : H) :
    Tendsto (fun n : ℕ => ∑ i ∈ Ico ⌊(n : ℝ) / L⌋₊ n,
      (√n * ((i : ℝ) + 1)⁻¹) ^ 2 * R.projMoment A t (windowProd A (i + 1) n)) atTop
        (𝓝 (R.limitVar A L t)) := by
  have hL0 : 0 < L := by linarith
  set D : ℝ := (2 * L) ^ ‖A‖ with hD
  have hD0 : 0 ≤ D := by positivity
  set K : ℝ := (2 * L) ^ 2 * ((‖t‖ * (‖A‖ * R.noiseBound)) ^ 2 * (2 * D)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hmain := tendsto_window_average_of_uniform (L := L)
    (g := fun x : ℝ => (x ^ 2)⁻¹ * R.projMoment A t (algPow A x))
    (u := fun n i => ((((i : ℝ) + 1) / n) ^ 2)⁻¹ * R.projMoment A t (windowProd A (i + 1) n)) hL
    (R.continuousOn_limitVar_integrand A t) (fun ε hε => by
      have hε' : 0 < ε / (K + 1) := by positivity
      filter_upwards [eventually_window L, eventually_norm_windowProd_sub_algPow_le (A := A)
        ContinuousLinearMap.norm_id_le hL hε'] with n hn hunif i hi
      obtain ⟨hki, hin⟩ := mem_Ico.1 hi
      have hn0 : (0 : ℝ) < n := by linarith
      have hi1 : ⌊(n : ℝ) / L⌋₊ ≤ i + 1 := by omega
      have hx0 : 0 < ((i : ℝ) + 1) / n := by positivity
      have hx1 : ((i : ℝ) + 1) / n ≤ 1 := by
        rw [div_le_one hn0]
        exact_mod_cast hin
      have hratio : (n : ℝ) / ((i : ℝ) + 1) ≤ 2 * L := by
        have h := div_le_of_floor_le hL hn hi1
        push_cast at h
        exact h
      have hinv : (((i : ℝ) + 1) / n)⁻¹ ≤ 2 * L := by rwa [inv_div]
      have h1 : ‖windowProd A (i + 1) n‖ ≤ D :=
        norm_windowProd_le_of_floor_le ContinuousLinearMap.norm_id_le hL hn hi1 hin
      have h2 : ‖algPow A (((i : ℝ) + 1) / n)‖ ≤ D :=
        (norm_algPow_le ContinuousLinearMap.norm_id_le hx0 hx1).trans
          (Real.rpow_le_rpow (by positivity) hinv (norm_nonneg _))
      have h3 : ‖windowProd A (i + 1) n - algPow A (((i : ℝ) + 1) / n)‖ ≤ ε / (K + 1) := by
        have h := hunif (i + 1) hi1 hin
        push_cast at h
        exact h
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      calc ((((i : ℝ) + 1) / n) ^ 2)⁻¹ * |R.projMoment A t (windowProd A (i + 1) n) -
            R.projMoment A t (algPow A (((i : ℝ) + 1) / n))|
          ≤ (2 * L) ^ 2 * ((‖t‖ * (‖A‖ * R.noiseBound)) ^ 2 * (ε / (K + 1) * (D + D))) := by
            refine mul_le_mul ?_ ((R.abs_projMoment_sub_le A t _ _).trans ?_) (abs_nonneg _)
              (by positivity)
            · rw [← inv_pow]
              exact pow_le_pow_left₀ (by positivity) hinv 2
            · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              exact mul_le_mul h3 (add_le_add h1 h2) (by positivity) hε'.le
        _ = K / (K + 1) * ε := by
            rw [hK]
            ring
        _ ≤ 1 * ε := by
            refine mul_le_mul_of_nonneg_right ?_ hε.le
            rw [div_le_one (by positivity)]
            linarith
        _ = ε := one_mul ε)
  refine hmain.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc]
  congr 1
  rw [mul_pow, Real.sq_sqrt hn0.le]
  field_simp

 
theorem tendsto_law_inner_freshTerm (hL : 1 ≤ L) (t : H) :
    Tendsto (fun n : ℕ => ((Measure.infinitePi fun _ : ℕ => P).map
      fun ω => ⟪t, R.freshTerm A ⌊(n : ℝ) / L⌋₊ n ω⟫).toProbabilityMeasure) atTop
        (𝓝 (gaussianReal 0 (R.limitVar A L t).toNNReal).toProbabilityMeasure) := by
  have : Nonempty E := P.nonempty_of_neZero
  have hZ := R.noiseBound_nonneg
  set D : ℝ := (2 * L) ^ ‖A‖ with hD
  have hD0 : 0 ≤ D := by positivity
  set F : ℝ := ‖t‖ * (D * (‖A‖ * R.noiseBound)) with hF
  have hF0 : 0 ≤ F := by positivity
  set b : ℕ → ℝ := fun n => √n / ⌊(n : ℝ) / L⌋₊ * F with hb
  have hb0 (n : ℕ) : 0 ≤ b n := by positivity
  have hblim : Tendsto b atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 2 * L * (√(n : ℝ))⁻¹) atTop (𝓝 0) := by
      have h := (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop.const_mul (2 * L)
      simpa using h
    have h2 : Tendsto (fun n : ℕ => √(n : ℝ) / ⌊(n : ℝ) / L⌋₊) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h1
      filter_upwards [eventually_window L] with n hn
      have hn0 : (0 : ℝ) < n := by linarith
      have h3 := div_le_of_floor_le hL hn (le_refl ⌊(n : ℝ) / L⌋₊)
      have h4 : √(n : ℝ) / ⌊(n : ℝ) / L⌋₊ = (n : ℝ) / ⌊(n : ℝ) / L⌋₊ * (√(n : ℝ))⁻¹ := by
        rw [div_mul_eq_mul_div, ← div_eq_mul_inv, Real.div_sqrt]
      rw [h4]
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    simpa using h2.mul_const F
  set ζ : ∀ n, Fin n → E → ℝ := fun n i y => if ⌊(n : ℝ) / L⌋₊ ≤ (i : ℕ) then
    √n * (((i : ℕ) : ℝ) + 1)⁻¹ * ⟪t, windowProd A ((i : ℕ) + 1) n (A (R.noise y))⟫ else 0 with hζ
  have hζm (n : ℕ) (i : Fin n) : Measurable (ζ n i) := measurable_of_countable _
  have hζb : ∀ᶠ n : ℕ in atTop, ∀ (i : Fin n) (y : E), |ζ n i y| ≤ b n := by
    filter_upwards [eventually_window L] with n hn i y
    simp only [hζ, hb]
    split_ifs with hki
    · have hk0 : (0 : ℝ) < ⌊(n : ℝ) / L⌋₊ := by exact_mod_cast floor_pos hL hn
      have hki' : ((⌊(n : ℝ) / L⌋₊ : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hki
      rw [abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul ?_ ((R.abs_inner_apply_le A t _ y).trans ?_) (abs_nonneg _) (by positivity)
      · rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        exact inv_anti₀ hk0 (by linarith)
      · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity))
          (norm_nonneg _)
        exact norm_windowProd_le_of_floor_le ContinuousLinearMap.norm_id_le hL hn (by omega) i.2
    · rw [abs_zero]
      positivity
  have hmean (n : ℕ) (i : Fin n) : ∫ y, ζ n i y ∂P = 0 := by
    simp only [hζ]
    split_ifs
    · have h1 := ((innerSL ℝ t).comp ((windowProd A ((i : ℕ) + 1) n).comp A)).integral_comp_comm
        (μ := P) (φ := R.noise) Integrable.of_finite
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at h1
      rw [integral_const_mul, h1, R.integral_noise, map_zero, map_zero, inner_zero_right, mul_zero]
    · rw [integral_zero]
  have hrow := tendsto_rowSum_gaussianReal (Q := fun n (_ : Fin n) => P) (Z := ζ)
    (c := fun n => b n + b n ^ 2) (v := (R.limitVar A L t).toNNReal) hζm
    (fun n i => MemLp.of_discrete) (by simpa using hblim.add (hblim.pow 2))
    (Eventually.of_forall hmean)
    (by
      filter_upwards [hζb] with n hn i
      have h1 := norm_integral_le_of_norm_le_const (μ := P) (f := fun y => ζ n i y ^ 2)
        (C := b n ^ 2) (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hn i y) 2)
      rw [probReal_univ, mul_one] at h1
      exact ((Real.le_norm_self _).trans h1).trans (le_add_of_nonneg_left (hb0 n)))
    (by
      filter_upwards [hζb] with n hn i
      have h1 : ∫ y, |ζ n i y| ^ 3 ∂P ≤ ∫ y, b n * ζ n i y ^ 2 ∂P := by
        refine integral_mono Integrable.of_finite Integrable.of_finite fun y => ?_
        simp only
        rw [pow_succ, sq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hn i y) (sq_nonneg _)
      rw [integral_const_mul] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun y => sq_nonneg _))
      linarith [sq_nonneg (b n)])
    (by
      rw [Real.coe_toNNReal _ (R.limitVar_nonneg A hL t)]
      refine (R.tendsto_sum_projMoment A hL t).congr fun n => ?_
      have h1 (i : ℕ) : ∫ y, (if ⌊(n : ℝ) / L⌋₊ ≤ i then
          √n * ((i : ℝ) + 1)⁻¹ * ⟪t, windowProd A (i + 1) n (A (R.noise y))⟫ else 0) ^ 2 ∂P =
            if ⌊(n : ℝ) / L⌋₊ ≤ i then
              (√n * ((i : ℝ) + 1)⁻¹) ^ 2 * R.projMoment A t (windowProd A (i + 1) n) else 0 := by
        split_ifs
        · simp only [mul_pow, integral_const_mul]
          rfl
        · simp
      have h2 := Fin.sum_univ_eq_sum_range (fun i : ℕ => ∫ y, (if ⌊(n : ℝ) / L⌋₊ ≤ i then
          √n * ((i : ℝ) + 1)⁻¹ * ⟪t, windowProd A (i + 1) n (A (R.noise y))⟫ else 0) ^ 2 ∂P) n
      refine Eq.trans ?_ h2.symm
      simp only [h1]
      rw [← sum_filter]
      refine sum_congr ?_ fun i _ => rfl
      ext i
      simp only [mem_filter, mem_range, mem_Ico]
      exact and_comm)
  refine hrow.congr fun n => Subtype.ext ?_
  have h0 : Measurable fun x : Fin n → E => ∑ i, ζ n i (x i) := measurable_of_countable _
  change (Measure.pi fun _ : Fin n => P).map (fun x => ∑ i, ζ n i (x i)) =
    (Measure.infinitePi fun _ : ℕ => P).map fun ω => ⟪t, R.freshTerm A ⌊(n : ℝ) / L⌋₊ n ω⟫
  rw [← map_samplePrefix P n, Measure.map_map h0 (measurable_samplePrefix n)]
  congr 1
  funext ω
  rw [R.inner_freshTerm A t]
  have h2 := Fin.sum_univ_eq_sum_range (fun i : ℕ => if ⌊(n : ℝ) / L⌋₊ ≤ i then
    √n * ((i : ℝ) + 1)⁻¹ * ⟪t, windowProd A (i + 1) n (A (R.noise (ω i)))⟫ else 0) n
  refine Eq.trans h2 ?_
  rw [← sum_filter]
  refine sum_congr ?_ fun i _ => rfl
  ext i
  simp only [mem_filter, mem_range, mem_Ico]
  exact and_comm

end Finite

end GainRecursion

end CovarianceLoss.SpectralCollapse

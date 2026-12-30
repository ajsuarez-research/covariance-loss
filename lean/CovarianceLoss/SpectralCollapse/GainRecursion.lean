import CovarianceLoss.SpectralCollapse.EscapeInequality
import CovarianceLoss.SpectralCollapse.MaximalNorm
import CovarianceLoss.SpectralCollapse.WindowProduct

















namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Finset Filter CovarianceLoss.GaussianInterval
open scoped Topology

universe u

section Deterministic

variable {k n : ℕ}

 
theorem sum_inv_succ_le_log (hk : 0 < k) (hkn : k ≤ n) :
    ∑ i ∈ Ico k n, ((i : ℝ) + 1)⁻¹ ≤ Real.log ((n : ℝ) / k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  induction n, hkn using Nat.le_induction with
  | base => simp [div_self hk'.ne']
  | succ n hkn ih =>
    have hn' : (0 : ℝ) < n := by exact_mod_cast hk.trans_le hkn
    have hy : 0 < ((n : ℝ) + 1) / n := by positivity
    have h1 := Real.one_sub_inv_le_log_of_pos hy
    have h2 : 1 - (((n : ℝ) + 1) / n)⁻¹ = ((n : ℝ) + 1)⁻¹ := by
      field_simp
      ring
    have h3 : ((n + 1 : ℕ) : ℝ) / k = (n : ℝ) / k * (((n : ℝ) + 1) / n) := by
      push_cast
      field_simp
    rw [h2] at h1
    rw [sum_Ico_succ_top hkn, h3, Real.log_mul (by positivity) hy.ne']
    linarith



theorem le_prod_inv_mul_of_backward {x c : ℕ → ℝ} {b : ℝ}
    (hc0 : ∀ i, k ≤ i → i < n → 0 ≤ c i) (hc1 : ∀ i, k ≤ i → i < n → c i < 1)
    (h : ∀ j, k ≤ j → j ≤ n → x j ≤ b + ∑ i ∈ Ico j n, c i * x i) {j : ℕ} (hkj : k ≤ j)
    (hjn : j ≤ n) : x j ≤ (∏ i ∈ Ico j n, (1 - c i)⁻¹) * b := by
  have hmain : b + ∑ i ∈ Ico j n, c i * x i ≤ (∏ i ∈ Ico j n, (1 - c i)⁻¹) * b := by
    refine Nat.decreasingInduction' (motive := fun j => b + ∑ i ∈ Ico j n, c i * x i ≤
      (∏ i ∈ Ico j n, (1 - c i)⁻¹) * b) (fun l hln hjl ih => ?_) hjn (by simp)
    have hkl : k ≤ l := hkj.trans hjl
    have h1 : 0 < 1 - c l := by linarith [hc1 l hkl hln]
    have h2 := mul_le_mul_of_nonneg_left (h l hkl hln.le) (hc0 l hkl hln)
    rw [sum_eq_sum_Ico_succ_bot hln] at h2 ⊢
    rw [prod_eq_prod_Ico_succ_bot hln, mul_assoc, inv_mul_eq_div, le_div_iff₀ h1]
    refine le_trans ?_ ih
    linarith
  exact (h j hkj hjn).trans hmain

 
theorem prod_inv_one_sub_div_le {C : ℝ} (hC : 0 ≤ C) (hk : 0 < k) (hkC : 2 * C ≤ k + 1)
    (hkn : k ≤ n) :
    ∏ i ∈ Ico k n, (1 - C * ((i : ℝ) + 1)⁻¹)⁻¹ ≤ ((n : ℝ) / k) ^ (2 * C) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  induction n, hkn using Nat.le_induction with
  | base => simp [div_self hk'.ne']
  | succ n hkn ih =>
    have hn : 0 < n := hk.trans_le hkn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have h1 : C * ((n : ℝ) + 1)⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    have h0 : 0 ≤ C * ((n : ℝ) + 1)⁻¹ := by positivity
    have h2 : (1 - C * ((n : ℝ) + 1)⁻¹)⁻¹ ≤ 1 + 2 * C / (n + 1) := by
      have h3 : 2 * C / ((n : ℝ) + 1) = 2 * (C * ((n : ℝ) + 1)⁻¹) := by
        rw [div_eq_mul_inv]
        ring
      rw [h3, inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    have h4 : (((n + 1 : ℕ) : ℝ) / k) ^ (2 * C) =
        ((n : ℝ) / k) ^ (2 * C) * (((n : ℝ) + 1) / n) ^ (2 * C) := by
      rw [← Real.mul_rpow (by positivity) (by positivity), Nat.cast_add, Nat.cast_one]
      congr 1
      field_simp
    rw [prod_Ico_succ_top hkn, h4]
    exact mul_le_mul ih (h2.trans (one_add_div_le_rpow (by positivity) hn))
      (inv_nonneg.2 (by linarith)) (by positivity)

end Deterministic

section SecondMoment

variable {E H : Type*} [MeasurableSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {P : Measure E} [IsProbabilityMeasure P] [StandardBorelSpace E]
  {g : ∀ n, (Fin n → E) → E → H} {c : ℕ → ℝ} {C : ℝ}

 
theorem integral_sq_centredSum_le
    (hg : ∀ n, StronglyMeasurable fun z : (Fin n → E) × E => g n z.1 z.2) (hcC : ∀ i, c i ≤ C)
    (hc : ∀ i x y, ‖g i x y‖ ≤ c i) (n : ℕ) :
    ∫ ω, ‖centredSum P g n ω‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      ∑ i ∈ range n, c i ^ 2 := by
  have : Nonempty E := P.nonempty_of_neZero
  rw [integral_sq_centredSum hg fun i x y => (hc i x y).trans (hcC i)]
  refine sum_le_sum fun i _ => ?_
  have hvar (x : Fin i → E) : nextVariance P g i x ≤ c i ^ 2 := by
    have hm : AEStronglyMeasurable (g i x) P :=
      ((hg i).comp_measurable measurable_prodMk_left).aestronglyMeasurable
    refine (integral_norm_sub_integral_sq_le (MemLp.of_bound hm _ (ae_of_all _ (hc i x)))).trans ?_
    calc ∫ y, ‖g i x y‖ ^ 2 ∂P ≤ ∫ _, c i ^ 2 ∂P :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _)
            (ae_of_all _ fun y => pow_le_pow_left₀ (norm_nonneg _) (hc i x y) 2)
      _ = c i ^ 2 := by simp
  calc ∫ ω, nextVariance P g i (samplePrefix i ω) ∂(Measure.infinitePi fun _ : ℕ => P)
      ≤ ∫ _, c i ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => nextVariance_nonneg i _)
          (integrable_const _) (ae_of_all _ fun ω => hvar _)
    _ = c i ^ 2 := by simp

end SecondMoment




structure GainRecursion {E : Type u} [MeasurableSpace E] (P : Measure E) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
   
  state : (n : ℕ) → (Fin n → E) → H
   
  gain : (n : ℕ) → (Fin n → E) → H →L[ℝ] H
   
  noise : E → H
   
  gainBound : ℝ
   
  noiseBound : ℝ
  norm_gain_le : ∀ n x, ‖gain n x‖ ≤ gainBound
  norm_noise_le : ∀ y, ‖noise y‖ ≤ noiseBound
  integral_noise : ∫ y, noise y ∂P = 0
  step : ∀ n x y, state (n + 1) (Fin.snoc (α := fun _ => E) x y) =
    state n x + ((n : ℝ) + 1)⁻¹ • gain n x (noise y - state n x)

namespace GainRecursion

variable {E : Type u} [MeasurableSpace E] {P : Measure E} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] (R : GainRecursion P H) {k n : ℕ}

 
def path (n : ℕ) (ω : ℕ → E) : H := R.state n (samplePrefix n ω)

 
def gainAt (n : ℕ) (ω : ℕ → E) : H →L[ℝ] H := R.gain n (samplePrefix n ω)

theorem path_succ (n : ℕ) (ω : ℕ → E) :
    R.path (n + 1) ω =
      R.path n ω + ((n : ℝ) + 1)⁻¹ • R.gainAt n ω (R.noise (ω n) - R.path n ω) := by
  rw [path, samplePrefix_succ, R.step]
  rfl

theorem gainBound_nonneg : 0 ≤ R.gainBound :=
  (norm_nonneg _).trans (R.norm_gain_le 0 Fin.elim0)

theorem noiseBound_nonneg [Nonempty E] : 0 ≤ R.noiseBound :=
  (norm_nonneg _).trans (R.norm_noise_le (Classical.arbitrary E))

 
noncomputable def noiseStep (k i : ℕ) (x : Fin i → E) (y : E) : H :=
  if k ≤ i then ((i : ℝ) + 1)⁻¹ • R.gain i x (R.noise y) else 0

 
noncomputable def noiseSum (k n : ℕ) (ω : ℕ → E) : H :=
  ∑ i ∈ Ico k n, ((i : ℝ) + 1)⁻¹ • R.gainAt i ω (R.noise (ω i))

theorem noiseSum_sub {j : ℕ} (hkj : k ≤ j) (hjn : j ≤ n) (ω : ℕ → E) :
    R.noiseSum k n ω - R.noiseSum k j ω = R.noiseSum j n ω := by
  rw [noiseSum, noiseSum, noiseSum, ← sum_Ico_consecutive _ hkj hjn, add_sub_cancel_left]

theorem norm_noiseStep_le [Nonempty E] (k i : ℕ) (x : Fin i → E) (y : E) :
    ‖R.noiseStep k i x y‖ ≤
      if k ≤ i then ((i : ℝ) + 1)⁻¹ * (R.gainBound * R.noiseBound) else 0 := by
  unfold noiseStep
  split_ifs
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact ((R.gain i x).le_opNorm _).trans
      (mul_le_mul (R.norm_gain_le i x) (R.norm_noise_le y) (norm_nonneg _) R.gainBound_nonneg)
  · rw [norm_zero]

 
theorem norm_path_le_add_sum {j : ℕ} (hjn : j ≤ n) (ω : ℕ → E) :
    ‖R.path j ω‖ ≤ ‖R.path n ω‖ + ‖R.noiseSum j n ω‖ +
      ∑ i ∈ Ico j n, R.gainBound * ((i : ℝ) + 1)⁻¹ * ‖R.path i ω‖ := by
  have h1 : R.path n ω = R.path j ω + R.noiseSum j n ω -
      ∑ i ∈ Ico j n, ((i : ℝ) + 1)⁻¹ • R.gainAt i ω (R.path i ω) := by
    induction n, hjn using Nat.le_induction with
    | base => simp [noiseSum]
    | succ n hjn ih =>
      rw [path_succ, map_sub, smul_sub]
      nth_rw 1 [ih]
      rw [noiseSum, noiseSum, sum_Ico_succ_top hjn, sum_Ico_succ_top hjn]
      abel
  have h2 : R.path j ω = R.path n ω - R.noiseSum j n ω +
      ∑ i ∈ Ico j n, ((i : ℝ) + 1)⁻¹ • R.gainAt i ω (R.path i ω) := by
    rw [h1]
    abel
  rw [h2]
  refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) ?_)
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc ((i : ℝ) + 1)⁻¹ * ‖R.gainAt i ω (R.path i ω)‖
      ≤ ((i : ℝ) + 1)⁻¹ * (R.gainBound * ‖R.path i ω‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact ((R.gainAt i ω).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (R.norm_gain_le i _) (norm_nonneg _))
    _ = _ := by ring



theorem norm_path_le_of_noise (hk : 0 < k) (hkC : 2 * R.gainBound ≤ k + 1) {T : ℝ} {ω : ℕ → E}
    (hT : ∀ j, k ≤ j → j ≤ n → ‖R.noiseSum j n ω‖ ≤ T) {j : ℕ} (hkj : k ≤ j) (hjn : j ≤ n) :
    ‖R.path j ω‖ ≤ ((n : ℝ) / k) ^ (2 * R.gainBound) * (‖R.path n ω‖ + T) := by
  have hC := R.gainBound_nonneg
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkj' : (k : ℝ) ≤ j := by exact_mod_cast hkj
  have hj' : (0 : ℝ) < j := hk'.trans_le hkj'
  have hT0 : 0 ≤ T := (norm_nonneg _).trans (hT n (hkj.trans hjn) le_rfl)
  have hhalf (i : ℕ) (hi : k ≤ i) : R.gainBound * ((i : ℝ) + 1)⁻¹ ≤ 1 / 2 := by
    have hi' : (k : ℝ) ≤ i := by exact_mod_cast hi
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have h1 := le_prod_inv_mul_of_backward (k := k) (n := n) (x := fun i => ‖R.path i ω‖)
    (c := fun i => R.gainBound * ((i : ℝ) + 1)⁻¹) (b := ‖R.path n ω‖ + T)
    (fun i _ _ => by positivity) (fun i hi _ => by linarith [hhalf i hi])
    (fun i hki hin => (R.norm_path_le_add_sum hin ω).trans
      (add_le_add_left (add_le_add_right (hT i hki hin) _) _)) hkj hjn
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg (norm_nonneg _) hT0))
  refine (prod_inv_one_sub_div_le hC (hk.trans_le hkj) (by linarith) hjn).trans ?_
  exact Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_left n.cast_nonneg hk' hkj') (by positivity)

section Finite

variable [Fintype E] [MeasurableSingletonClass E] [IsProbabilityMeasure P]

theorem integral_noiseStep [CompleteSpace H] (k i : ℕ) (x : Fin i → E) :
    nextMean P (R.noiseStep k) i x = 0 := by
  unfold nextMean noiseStep
  split_ifs
  · rw [integral_smul, (R.gain i x).integral_comp_comm (Integrable.of_finite), R.integral_noise,
      map_zero, smul_zero]
  · rw [integral_zero]

theorem centredSum_noiseStep [CompleteSpace H] (k n : ℕ) (ω : ℕ → E) :
    centredSum P (R.noiseStep k) n ω = R.noiseSum k n ω := by
  have h1 : (range n).filter (fun i => k ≤ i) = Ico k n := by
    ext i
    simp only [mem_filter, mem_range, mem_Ico]
    exact and_comm
  rw [centredSum, noiseSum, ← h1, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [R.integral_noiseStep, sub_zero]
  rfl

omit [IsProbabilityMeasure P] in
theorem stronglyMeasurable_path (n : ℕ) : StronglyMeasurable (R.path n) :=
  (StronglyMeasurable.of_discrete (f := R.state n)).comp_measurable (measurable_samplePrefix n)

variable [CompleteSpace H]

 
theorem boundedMartingale_noiseSum (k : ℕ) :
    BoundedMartingale (Measure.infinitePi fun _ : ℕ => P) (prefixFiltration E) (R.noiseSum k)
      fun _ => 2 * (R.gainBound * R.noiseBound) := by
  have : Nonempty E := P.nonempty_of_neZero
  have hB : 0 ≤ R.gainBound * R.noiseBound := mul_nonneg R.gainBound_nonneg R.noiseBound_nonneg
  have h := boundedMartingale_centredSum (P := P) (g := R.noiseStep k)
    (C := R.gainBound * R.noiseBound) (fun i => StronglyMeasurable.of_discrete)
    fun i x y => by
      refine (R.norm_noiseStep_le k i x y).trans ?_
      split_ifs
      · exact mul_le_of_le_one_left hB
          (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i]))
      · exact hB
  have he : centredSum P (R.noiseStep k) = R.noiseSum k :=
    funext fun n => funext fun ω => R.centredSum_noiseStep k n ω
  rwa [he] at h

theorem integral_sq_noiseSum_le (hk : 0 < k) (hkn : k ≤ n) :
    ∫ ω, ‖R.noiseSum k n ω‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      (R.gainBound * R.noiseBound) ^ 2 / k := by
  have : Nonempty E := P.nonempty_of_neZero
  have hB : 0 ≤ R.gainBound * R.noiseBound := mul_nonneg R.gainBound_nonneg R.noiseBound_nonneg
  have h := integral_sq_centredSum_le (P := P) (g := R.noiseStep k)
    (c := fun i => if k ≤ i then ((i : ℝ) + 1)⁻¹ * (R.gainBound * R.noiseBound) else 0)
    (C := R.gainBound * R.noiseBound) (fun i => StronglyMeasurable.of_discrete)
    (fun i => by
      split_ifs
      · exact mul_le_of_le_one_left hB
          (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i]))
      · exact hB) (R.norm_noiseStep_le k) n
  simp only [R.centredSum_noiseStep] at h
  refine h.trans ?_
  rw [sum_range_eq_sum_Ico hkn fun i hi => by simp [not_le.2 hi]]
  have h1 := sum_gain_sq_le (a := 0) (by simpa using hk) hkn
  simp only [zero_add] at h1
  calc ∑ i ∈ Ico k n, (if k ≤ i then ((i : ℝ) + 1)⁻¹ * (R.gainBound * R.noiseBound) else 0) ^ 2
      = (R.gainBound * R.noiseBound) ^ 2 * ∑ i ∈ Ico k n, (((i : ℝ) + 1)⁻¹) ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        rw [ite_eq_left (mem_Ico.1 hi).1]
        ring
    _ ≤ (R.gainBound * R.noiseBound) ^ 2 * (k : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = _ := (div_eq_mul_inv _ _).symm



theorem integral_sq_partialSups_noiseSum_le (hk : 0 < k) (hkn : k ≤ n) :
    ∫ ω, partialSups (fun j => ‖R.noiseSum k j ω‖) n ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      4 * ((R.gainBound * R.noiseBound) ^ 2 / k) :=
  ((R.boundedMartingale_noiseSum k).integral_sq_partialSups_le n).trans
    (mul_le_mul_of_nonneg_left (R.integral_sq_noiseSum_le hk hkn) (by norm_num))

omit [Fintype E] [MeasurableSingletonClass E] [IsProbabilityMeasure P] [CompleteSpace H] in
 
theorem norm_noiseSum_tail_le {j : ℕ} (hkj : k ≤ j) (hjn : j ≤ n) (ω : ℕ → E) :
    ‖R.noiseSum j n ω‖ ≤ 2 * partialSups (fun j => ‖R.noiseSum k j ω‖) n := by
  rw [← R.noiseSum_sub hkj hjn]
  have h1 := le_partialSups_of_le (fun j => ‖R.noiseSum k j ω‖) (le_refl n)
  have h2 := le_partialSups_of_le (fun j => ‖R.noiseSum k j ω‖) hjn
  linarith [norm_sub_le (R.noiseSum k n ω) (R.noiseSum k j ω)]




theorem measureReal_localization_le (hk : 0 < k) (hkn : k ≤ n) (hkC : 2 * R.gainBound ≤ k + 1)
    {κ r ρ M : ℝ} (hκ : ((n : ℝ) / k) ^ (2 * R.gainBound) ≤ κ) (hρ : 0 < ρ)
    (hM : κ * (r + ρ) ≤ M) :
    (Measure.infinitePi fun _ : ℕ => P).real {ω | √n * ‖R.path n ω‖ ≤ r ∧
      ∃ j, k ≤ j ∧ j ≤ n ∧ M < √n * ‖R.path j ω‖} ≤
        16 * (R.gainBound * R.noiseBound) ^ 2 * ((n : ℝ) / k) / ρ ^ 2 := by
  set μ := Measure.infinitePi fun _ : ℕ => P with hμ
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hk.trans_le hkn
  have hκ0 : 0 < κ := (Real.rpow_pos_of_pos (by positivity) _).trans_le hκ
  set X : (ℕ → E) → ℝ := fun ω => partialSups (fun j => ‖R.noiseSum k j ω‖) n with hX
  have hX0 (ω : ℕ → E) : 0 ≤ X ω := BoundedMartingale.partialSups_nonneg n ω
  have hint : Integrable (fun ω => 4 * n * X ω ^ 2) μ :=
    ((R.boundedMartingale_noiseSum k).memLp_partialSups n).integrable_sq.const_mul _
  have hsub : {ω | √n * ‖R.path n ω‖ ≤ r ∧ ∃ j, k ≤ j ∧ j ≤ n ∧ M < √n * ‖R.path j ω‖} ⊆
      {ω | ρ ^ 2 ≤ 4 * n * X ω ^ 2} := by
    rintro ω ⟨h1, j, hkj, hjn, h2⟩
    have h3 := R.norm_path_le_of_noise hk hkC (T := 2 * X ω)
      (fun i hki hin => R.norm_noiseSum_tail_le hki hin ω) hkj hjn
    have h4 : 0 ≤ ‖R.path n ω‖ + 2 * X ω := by linarith [norm_nonneg (R.path n ω), hX0 ω]
    have h5 := h3.trans (mul_le_mul_of_nonneg_right hκ h4)
    have h6 := mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg n)
    have h7 : √n * (κ * (‖R.path n ω‖ + 2 * X ω)) =
        κ * (√n * ‖R.path n ω‖ + 2 * √n * X ω) := by ring
    rw [h7] at h6
    have h8 : κ * (r + ρ) < κ * (√n * ‖R.path n ω‖ + 2 * √n * X ω) :=
      hM.trans_lt (h2.trans_le h6)
    have h9 : ρ < 2 * √n * X ω := by
      have := lt_of_mul_lt_mul_left h8 hκ0.le
      linarith
    have h10 : (2 * √n * X ω) ^ 2 = 4 * n * X ω ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hn'.le]
      ring
    rw [Set.mem_ofPred_eq, ← h10]
    exact pow_le_pow_left₀ hρ.le h9.le 2
  refine (measureReal_mono hsub).trans ?_
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => by positivity) hint _).trans ?_
  rw [integral_const_mul]
  calc 4 * n * ∫ ω, X ω ^ 2 ∂μ
      ≤ 4 * n * (4 * ((R.gainBound * R.noiseBound) ^ 2 / k)) :=
        mul_le_mul_of_nonneg_left (R.integral_sq_partialSups_noiseSum_le hk hkn) (by positivity)
    _ = _ := by ring



theorem backward_localization {L : ℝ} (hL : 1 ≤ L) (r : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, (Measure.infinitePi fun _ : ℕ => P).real
      {ω | √n * ‖R.path n ω‖ ≤ r ∧
        ∃ j, ⌊(n : ℝ) / L⌋₊ ≤ j ∧ j ≤ n ∧ M < √n * ‖R.path j ω‖} ≤ δ := by
  set C := 16 * (R.gainBound * R.noiseBound) ^ 2 * (2 * L) with hC
  have hC0 : 0 ≤ C := by positivity
  obtain ⟨ρ, hρ, hρC⟩ : ∃ ρ : ℝ, 0 < ρ ∧ C / ρ ^ 2 ≤ δ := by
    refine ⟨√(C / δ + 1), Real.sqrt_pos.2 (by positivity), ?_⟩
    rw [Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity), mul_add, mul_div_cancel₀ _ hδ.ne']
    linarith
  refine ⟨(2 * L) ^ (2 * R.gainBound) * (r + ρ), ?_⟩
  have hev : ∀ᶠ n : ℕ in atTop, 2 * R.gainBound ≤ ((⌊(n : ℝ) / L⌋₊ : ℕ) : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_floor_div hL)).eventually_ge_atTop _
  filter_upwards [eventually_window L, hev] with n hn hnC
  have hratio := div_le_of_floor_le hL hn (le_refl ⌊(n : ℝ) / L⌋₊)
  refine (R.measureReal_localization_le (floor_pos hL hn) (floor_le_self hL n) (by linarith)
    (Real.rpow_le_rpow (by positivity) hratio (by linarith [R.gainBound_nonneg])) hρ
    le_rfl).trans (le_trans ?_ hρC)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by positivity)) (sq_nonneg _)

end Finite

end GainRecursion

end CovarianceLoss.SpectralCollapse

import CovarianceLoss.PrintedSteps.DampedRatio
import CovarianceLoss.PrintedSteps.WindowBounds


















namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Interior
open scoped ENNReal Topology

universe u

 
noncomputable def contiguityConst (d : ℕ) (κ L : ℝ) : ℝ := (κ - 1) * κ ^ (1 + 2 * d) * (L + 1)

theorem contiguityConst_nonneg {d : ℕ} {κ L : ℝ} (hκ : 1 ≤ κ) (hL : 0 ≤ L) :
    0 ≤ contiguityConst d κ L := by
  have : 0 ≤ κ - 1 := by linarith
  unfold contiguityConst
  positivity

section Started

variable {E : Type u} [MeasurableSpace E] {n : ℕ}

 
theorem ae_samplePrefix_startedLaw [Countable E] [MeasurableSingletonClass E] (x : Fin n → E)
    (μ : Measure (ℕ → E)) [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂(startedLaw x μ), samplePrefix n ω = x := by
  have h : ∀ᵐ z ∂((startedLaw x μ).map (samplePrefix n)), z = x := by
    rw [map_prefix_startedLaw]
    exact (ae_dirac_iff (measurableSet_singleton x)).2 rfl
  exact ae_of_ae_map (measurable_samplePrefix n).aemeasurable h

end Started

section Bounds

variable {E : Type u} [MeasurableSpace E] [Fintype E] [MeasurableSingletonClass E] {a : ℝ}
  (R : HarmonicRule E a) (P : Measure E) [IsProbabilityMeasure P] {n K : ℕ} {p₀ κ L M b : ℝ}

 
theorem window_ratio_le {d : ℕ} {v : ℝ} (hκ : 1 ≤ κ) (hn : 0 < n) (hK : (K : ℝ) ≤ (κ - 1) * n)
    (hv : 0 ≤ v) (hvL : n * v ≤ L) :
    (((n + K : ℕ) : ℝ) - n) / n * (((n + K : ℕ) : ℝ) / n) ^ (1 + 2 * d) * (n * v + 1) ≤
      contiguityConst d κ L := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (((n + K : ℕ) : ℝ) - n) / n ≤ κ - 1 := by
    rw [div_le_iff₀ hn']
    push_cast
    linarith
  have h2 : ((n + K : ℕ) : ℝ) / n ≤ κ := by
    rw [div_le_iff₀ hn']
    push_cast
    linarith
  have h3 : 0 ≤ (((n + K : ℕ) : ℝ) - n) / n := by
    refine div_nonneg ?_ hn'.le
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) K]
  have h4 : 0 ≤ (n : ℝ) * v := mul_nonneg hn'.le hv
  unfold contiguityConst
  exact mul_le_mul (mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h2 _) (by positivity)
    (by linarith)) (by linarith) (by linarith)
    (mul_nonneg (by linarith) (pow_nonneg (by linarith) _))

omit [IsProbabilityMeasure P] in


theorem ae_lower_bound (ha : 0 < a) (hκ : 1 < κ) (hp₀ : 0 < p₀) (hP : ∀ y, p₀ ≤ massVec P y)
    (hn : max 1 (4 * L / p₀ ^ 2) ≤ (n : ℝ)) (hK : (K : ℝ) ≤ (κ - 1) * n) {x : Fin n → E}
    (hx : n * stateError R P n x ≤ L) (μ : Measure (ℕ → E)) [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂(startedLaw x μ), ∀ m, n ≤ m → m < n + K → ∀ y,
      p₀ / (2 * κ) < R.stateVec m (samplePrefix m ω) y := by
  refine (ae_samplePrefix_startedLaw x μ).mono fun ω hω m hm hmK y => ?_
  refine (coordinate_bounds R P ha hκ hp₀ hP hn (by rwa [hω]) hm ?_ y).2.2
  have h1 : (m : ℝ) ≤ ((n + K : ℕ) : ℝ) := by exact_mod_cast hmK.le
  push_cast at h1
  linarith

variable [Nonempty E]




theorem window_likelihood (ha : 0 < a) (hκ : 1 < κ) (hp₀ : 0 < p₀) (hP : ∀ y, p₀ ≤ massVec P y)
    (hn : max 1 (4 * L / p₀ ^ 2) ≤ (n : ℝ)) (hK : (K : ℝ) ≤ (κ - 1) * n) {x : Fin n → E}
    (hx : n * stateError R P n x ≤ L) :
    (∀ᵐ ω ∂(startedLaw x (Measure.infinitePi fun _ : ℕ => P)),
        0 < continuationRatio R P n (n + K) ω) ∧
      (∀ᵐ ω ∂(startedLaw x (continuation (R.future n) x)),
        0 < continuationRatio R P n (n + K) ω) ∧
      ∀ F : (Fin (n + K) → E) → ℝ,
        continuationMean R (n + K) F x =
            ∫ ω, continuationRatio R P n (n + K) ω * F (samplePrefix (n + K) ω)
              ∂(startedLaw x (Measure.infinitePi fun _ : ℕ => P)) ∧
          externalMean P (n + K) F x =
            ∫ ω, (continuationRatio R P n (n + K) ω)⁻¹ * F (samplePrefix (n + K) ω)
              ∂(startedLaw x (continuation (R.future n) x)) := by
  have hκ0 : 0 < κ := by linarith
  have hρ : 0 < p₀ / (2 * κ) := by positivity
  have hpos (μ : Measure (ℕ → E)) [IsProbabilityMeasure μ] :
      ∀ᵐ ω ∂(startedLaw x μ), 0 < continuationRatio R P n (n + K) ω := by
    refine (ae_lower_bound R P ha hκ hp₀ hP hn hK hx μ).mono fun ω hω => ?_
    rw [continuationRatio_eq]
    refine prod_pos fun i hi => div_pos ?_ (hp₀.trans_le (hP _))
    exact hρ.trans (hω i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2 _)
  refine ⟨hpos _, hpos _, fun F => ⟨?_, ?_⟩⟩
  · have h1 := integral_eq_integral_ratio_mul (drawsFrom_started_continuation x R)
      (drawsFrom_started_external x P) (started_sameStart x _ _) K
      (ae_of_all _ fun ω m _ _ y => hp₀.trans_le (hP y)) F
    rw [integral_startedLaw_prefix] at h1
    exact h1
  · have h1 := integral_eq_integral_ratio_mul (drawsFrom_started_external x P)
      (drawsFrom_started_continuation x R) (started_sameStart x _ _) K
      ((ae_lower_bound R P ha hκ hp₀ hP hn hK hx _).mono fun ω hω m hm hk y =>
        hρ.trans (hω m hm hk y)) F
    rw [integral_startedLaw_prefix] at h1
    have h2 (ω : ℕ → E) : likelihoodRatio (fun m => Kernel.const (Fin m → E) P) R.opinion n (n + K)
        ω = (continuationRatio R P n (n + K) ω)⁻¹ := (inv_likelihoodRatio _ _).symm
    simp only [h2] at h1
    exact h1

 
theorem contiguity_cs_bounds_add (ha : 0 < a) (hκ : 1 < κ) (hL : 0 ≤ L) (hM : 0 < M)
    (hp₀ : 0 < p₀) (hP : ∀ y, p₀ ≤ massVec P y) (hn : max 1 (4 * L / p₀ ^ 2) ≤ (n : ℝ))
    (hK : (K : ℝ) ≤ (κ - 1) * n) {F : (Fin (n + K) → E) → ℝ} (hF0 : ∀ z, 0 ≤ F z)
    (hFb : ∀ z, F z ≤ b) (x : Fin n → E) :
    continuationMean R (n + K) F x ≤
        Real.exp (M / (2 * (p₀ / (2 * κ)))) * √(b * externalMean P (n + K) F x) +
          b * contiguityConst (Fintype.card E) κ L / M +
            b * {x : Fin n → E | L < n * stateError R P n x}.indicator (fun _ => (1 : ℝ)) x ∧
      externalMean P (n + K) F x ≤
        Real.exp (M / (2 * (p₀ / (2 * κ)))) * √(b * continuationMean R (n + K) F x) +
          b * contiguityConst (Fintype.card E) κ L / M +
            b * {x : Fin n → E | L < n * stateError R P n x}.indicator (fun _ => (1 : ℝ)) x := by
  have hκ0 : 0 < κ := by linarith
  have hb : 0 ≤ b := (hF0 fun _ => Classical.arbitrary E).trans (hFb _)
  have hC : 0 ≤ b * contiguityConst (Fintype.card E) κ L / M :=
    div_nonneg (mul_nonneg hb (contiguityConst_nonneg hκ.le hL)) hM.le
  by_cases hx : L < n * stateError R P n x
  · rw [Set.indicator_of_mem (by exact hx), mul_one]
    have h1 (u : ℝ) : 0 ≤ Real.exp (M / (2 * (p₀ / (2 * κ)))) * √u := by positivity
    exact ⟨(continuationMean_mem hF0 hFb x).2.trans
        (le_add_of_nonneg_left (add_nonneg (h1 _) hC)),
      (externalMean_mem hF0 hFb x).2.trans (le_add_of_nonneg_left (add_nonneg (h1 _) hC))⟩
  · rw [Set.indicator_of_notMem (by exact hx), mul_zero, add_zero, add_zero]
    have hx' : n * stateError R P n x ≤ L := not_lt.mp hx
    have hn1 : (1 : ℝ) ≤ n := (le_max_left _ _).trans hn
    have hn0 : 0 < n := by exact_mod_cast (zero_lt_one.trans_le hn1)
    set ρ := p₀ / (2 * κ) with hρdef
    have hρ : 0 < ρ := by positivity
    have hρp : ρ ≤ p₀ := by
      rw [hρdef, div_le_iff₀ (by positivity)]
      nlinarith
    have hPρ : ∀ y, ρ ≤ massVec P y := fun y => hρp.trans (hP y)
    have hbound {I : ℝ} (hI : I ≤ (((n + K : ℕ) : ℝ) - n) / n *
        (((n + K : ℕ) : ℝ) / n) ^ (1 + 2 * Fintype.card E) * (n * stateError R P n x + 1)) :
        b * (I / M) ≤ b * contiguityConst (Fintype.card E) κ L / M := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (hI.trans (window_ratio_le hκ.le hn0 hK (stateError_nonneg R P n x) hx')) hM.le) hb
    constructor
    · have h1 := integral_le_exp_mul_sqrt_add (V := stateError R P) (ρ := ρ)
        (drawsFrom_started_continuation x R) (drawsFrom_started_external x P)
        (started_sameStart x _ _) hρ (stateError_nonneg R P) K
        ((ae_lower_bound R P ha hκ hp₀ hP hn hK hx' _).mono fun ω hω m hm hk =>
          ⟨fun y => hρ.trans_le (hPρ y),
            (chiSquare_bounds R P hρ hPρ _ fun y => (hω m hm hk y).le).1⟩) hb hF0 hFb hM
      rw [integral_startedLaw_prefix, integral_startedLaw_prefix] at h1
      exact h1.trans (add_le_add le_rfl
        (hbound (continuation_sum_le R P ha.le hn0 x (Nat.le_add_right n K))))
    · have h1 := integral_le_exp_mul_sqrt_add (V := stateError R P) (ρ := ρ)
        (drawsFrom_started_external x P) (drawsFrom_started_continuation x R)
        (started_sameStart x _ _) hρ (stateError_nonneg R P) K
        ((ae_lower_bound R P ha hκ hp₀ hP hn hK hx' _).mono fun ω hω m hm hk =>
          ⟨fun y => hρ.trans (hω m hm hk y),
            (chiSquare_bounds R P hρ hPρ _ fun y => (hω m hm hk y).le).2⟩) hb hF0 hFb hM
      rw [integral_startedLaw_prefix, integral_startedLaw_prefix] at h1
      exact h1.trans (add_le_add le_rfl
        (hbound (external_sum_le R P ha.le hn0 x (Nat.le_add_right n K))))

theorem exists_window_length (hκ : 1 ≤ κ) (n : ℕ) :
    ∃ K : ℕ, ⌊κ * n⌋₊ = n + K ∧ (K : ℝ) ≤ (κ - 1) * n := by
  have h1 : n ≤ ⌊κ * n⌋₊ := Nat.le_floor (le_mul_of_one_le_left (Nat.cast_nonneg n) hκ)
  obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_le h1
  refine ⟨K, hK, ?_⟩
  have h2 : ((⌊κ * n⌋₊ : ℕ) : ℝ) ≤ κ * n :=
    Nat.floor_le (mul_nonneg (zero_le_one.trans hκ) (Nat.cast_nonneg n))
  rw [hK] at h2
  push_cast at h2
  linarith




theorem contiguity_cs_bounds (ha : 0 < a) (hκ : 1 < κ) (hL : 0 ≤ L) (hM : 0 < M) (hp₀ : 0 < p₀)
    (hP : ∀ y, p₀ ≤ massVec P y) (hn : max 1 (4 * L / p₀ ^ 2) ≤ (n : ℝ))
    {F : (Fin ⌊κ * n⌋₊ → E) → ℝ} (hF0 : ∀ z, 0 ≤ F z) (hFb : ∀ z, F z ≤ b) (x : Fin n → E) :
    continuationMean R ⌊κ * n⌋₊ F x ≤
        Real.exp (M / (2 * (p₀ / (2 * κ)))) * √(b * externalMean P ⌊κ * n⌋₊ F x) +
          b * contiguityConst (Fintype.card E) κ L / M +
            b * {x : Fin n → E | L < n * stateError R P n x}.indicator (fun _ => (1 : ℝ)) x ∧
      externalMean P ⌊κ * n⌋₊ F x ≤
        Real.exp (M / (2 * (p₀ / (2 * κ)))) * √(b * continuationMean R ⌊κ * n⌋₊ F x) +
          b * contiguityConst (Fintype.card E) κ L / M +
            b * {x : Fin n → E | L < n * stateError R P n x}.indicator (fun _ => (1 : ℝ)) x := by
  obtain ⟨K, hK, hKκ⟩ := exists_window_length hκ.le n
  have h1 : ∀ N : ℕ, N = n + K → ∀ F : (Fin N → E) → ℝ, (∀ z, 0 ≤ F z) → (∀ z, F z ≤ b) →
      continuationMean R N F x ≤
        Real.exp (M / (2 * (p₀ / (2 * κ)))) * √(b * externalMean P N F x) +
          b * contiguityConst (Fintype.card E) κ L / M +
            b * {x : Fin n → E | L < n * stateError R P n x}.indicator (fun _ => (1 : ℝ)) x ∧
      externalMean P N F x ≤
        Real.exp (M / (2 * (p₀ / (2 * κ)))) * √(b * continuationMean R N F x) +
          b * contiguityConst (Fintype.card E) κ L / M +
            b * {x : Fin n → E | L < n * stateError R P n x}.indicator (fun _ => (1 : ℝ)) x := by
    rintro N rfl F hF0 hFb
    exact contiguity_cs_bounds_add R P ha hκ hL hM hp₀ hP hn hKκ hF0 hFb x
  exact h1 _ hK F hF0 hFb

end Bounds

section Conclusion

variable {E : Type u} [MeasurableSpace E] [Fintype E] [MeasurableSingletonClass E] [Nonempty E]
  {a : ℝ} {R : HarmonicRule E a} {P : Measure E} [IsProbabilityMeasure P] {b : ℝ}






theorem mutual_contiguity_of_dampedRatio (ha : 0 < a) (hP : ∀ y, 0 < P.real {y}) {κ : ℝ}
    (hκ : 1 < κ) (ht : BoundedInProbability P fun n x => √n * ‖R.stateVec n x - massVec P‖)
    {F : ∀ n : ℕ, (Fin ⌊κ * n⌋₊ → E) → ℝ} (hF0 : ∀ n z, 0 ≤ F n z) (hFb : ∀ n z, F n z ≤ b) :
    ConvergesInProbability P (fun n x => continuationMean R ⌊κ * n⌋₊ (F n) x) 0 ↔
      Tendsto (fun n : ℕ => ∫ ω, F n (samplePrefix ⌊κ * n⌋₊ ω)
        ∂(Measure.infinitePi fun _ : ℕ => P)) atTop (𝓝 0) := by
  have hb : 0 ≤ b := (hF0 0 fun _ => Classical.arbitrary E).trans (hFb 0 _)
  obtain ⟨p₀, hp₀, hP'⟩ := exists_mass_lower_bound P hP
   
  have hmean (n : ℕ) : ∫ ω, externalMean P ⌊κ * n⌋₊ (F n) (samplePrefix n ω)
      ∂(Measure.infinitePi fun _ : ℕ => P) = ∫ ω, F n (samplePrefix ⌊κ * n⌋₊ ω)
        ∂(Measure.infinitePi fun _ : ℕ => P) := by
    obtain ⟨K, hK, -⟩ := exists_window_length hκ.le n
    have h1 : ∀ N : ℕ, N = n + K → ∀ F : (Fin N → E) → ℝ,
        ∫ ω, externalMean P N F (samplePrefix n ω) ∂(Measure.infinitePi fun _ : ℕ => P) =
          ∫ ω, F (samplePrefix N ω) ∂(Measure.infinitePi fun _ : ℕ => P) := by
      rintro N rfl F
      exact integral_externalMean F
    exact h1 _ hK (F n)
  have hiff : ConvergesInProbability P (fun n x => continuationMean R ⌊κ * n⌋₊ (F n) x) 0 ↔
      Tendsto (fun n : ℕ => ∫ ω, continuationMean R ⌊κ * n⌋₊ (F n) (samplePrefix n ω)
        ∂(Measure.infinitePi fun _ : ℕ => P)) atTop (𝓝 0) := by
    rw [convergesInProbability_iff]
    exact tendstoInMeasure_zero_iff_integral (C := b)
      (fun n => (integrable_samplePrefix fun x : Fin n → E =>
        continuationMean R ⌊κ * n⌋₊ (F n) x).aestronglyMeasurable)
      (fun n ω => (continuationMean_mem (hF0 n) (hFb n) _).1)
      fun n ω => (continuationMean_mem (hF0 n) (hFb n) _).2
  rw [hiff]
  simp only [← hmean]
   
  have hchoice (ε : ℝ) (hε : 0 < ε) : ∃ L M : ℝ, 0 ≤ L ∧ 0 < M ∧ ∀ᶠ n : ℕ in atTop,
      max 1 (4 * L / p₀ ^ 2) ≤ (n : ℝ) ∧ b * ((Measure.infinitePi fun _ : ℕ => P).real
        {ω | L < n * stateError R P n (samplePrefix n ω)} +
          contiguityConst (Fintype.card E) κ L / M) ≤ ε := by
    have hδ : 0 < ε / (2 * (b + 1)) := by positivity
    obtain ⟨L, hL0, hL⟩ := exists_stateError_bound R P ht hδ
    have hC := contiguityConst_nonneg (d := Fintype.card E) hκ.le hL0
    refine ⟨L, contiguityConst (Fintype.card E) κ L / (ε / (2 * (b + 1))) + 1, hL0,
      by positivity, ?_⟩
    filter_upwards [hL, tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (max 1 (4 * L / p₀ ^ 2))] with n h1 h2
    refine ⟨h2, ?_⟩
    have h3 : contiguityConst (Fintype.card E) κ L /
        (contiguityConst (Fintype.card E) κ L / (ε / (2 * (b + 1))) + 1) ≤ ε / (2 * (b + 1)) := by
      rw [div_le_iff₀ (by positivity), mul_add, mul_div_cancel₀ _ hδ.ne', mul_one]
      linarith
    calc _ ≤ b * (ε / (2 * (b + 1)) + ε / (2 * (b + 1))) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h3) hb
      _ = b / (b + 1) * ε := by
          field_simp
          ring
      _ ≤ 1 * ε := by
          refine mul_le_mul_of_nonneg_right ?_ hε.le
          rw [div_le_one (by positivity)]
          linarith
      _ = ε := one_mul ε
   
  have hS (L : ℝ) (n : ℕ) :
      MeasurableSet {ω : ℕ → E | L < n * stateError R P n (samplePrefix n ω)} :=
    measurable_samplePrefix n
      (Set.toFinite {x : Fin n → E | L < n * stateError R P n x}).measurableSet
  have hind (L : ℝ) (n : ℕ) (ω : ℕ → E) :
      {x : Fin n → E | L < n * stateError R P n x}.indicator (fun _ => (1 : ℝ)) (samplePrefix n ω) =
        {ω : ℕ → E | L < n * stateError R P n (samplePrefix n ω)}.indicator (fun _ => (1 : ℝ)) ω :=
    rfl
  constructor
  · refine fun h => tendsto_zero_of_le_mul_sqrt_add
      (fun n => integral_nonneg fun ω => (externalMean_mem (hF0 n) (hFb n) _).1) (fun ε hε => ?_) h
    obtain ⟨L, M, hL, hM, hev⟩ := hchoice ε hε
    refine ⟨Real.exp (M / (2 * (p₀ / (2 * κ)))) * √b, hev.mono fun n hn => ?_⟩
    refine (integral_le_of_forall_le (D := Real.exp (M / (2 * (p₀ / (2 * κ)))))
      (V := fun ω => continuationMean R ⌊κ * n⌋₊ (F n) (samplePrefix n ω)) (hS L n)
      (c := contiguityConst (Fintype.card E) κ L / M) (B := b) (Real.exp_pos _).le hb
      (integrable_samplePrefix fun x : Fin n → E => externalMean P ⌊κ * n⌋₊ (F n) x)
      (integrable_samplePrefix fun x : Fin n → E =>
        continuationMean R ⌊κ * n⌋₊ (F n) x).aestronglyMeasurable
      (fun ω => (continuationMean_mem (hF0 n) (hFb n) _).1)
      (fun ω => (continuationMean_mem (hF0 n) (hFb n) _).2) fun ω => ?_).trans ?_
    · refine (contiguity_cs_bounds R P ha hκ hL hM hp₀ hP' hn.1 (hF0 n) (hFb n)
        (samplePrefix n ω)).2.trans (le_of_eq ?_)
      rw [hind]
      ring
    · rw [Real.sqrt_mul hb, ← mul_assoc]
      exact add_le_add le_rfl hn.2
  · refine fun h => tendsto_zero_of_le_mul_sqrt_add
      (fun n => integral_nonneg fun ω => (continuationMean_mem (hF0 n) (hFb n) _).1)
      (fun ε hε => ?_) h
    obtain ⟨L, M, hL, hM, hev⟩ := hchoice ε hε
    refine ⟨Real.exp (M / (2 * (p₀ / (2 * κ)))) * √b, hev.mono fun n hn => ?_⟩
    refine (integral_le_of_forall_le (D := Real.exp (M / (2 * (p₀ / (2 * κ)))))
      (V := fun ω => externalMean P ⌊κ * n⌋₊ (F n) (samplePrefix n ω)) (hS L n)
      (c := contiguityConst (Fintype.card E) κ L / M) (B := b) (Real.exp_pos _).le hb
      (integrable_samplePrefix fun x : Fin n → E => continuationMean R ⌊κ * n⌋₊ (F n) x)
      (integrable_samplePrefix fun x : Fin n → E =>
        externalMean P ⌊κ * n⌋₊ (F n) x).aestronglyMeasurable
      (fun ω => (externalMean_mem (hF0 n) (hFb n) _).1)
      (fun ω => (externalMean_mem (hF0 n) (hFb n) _).2) fun ω => ?_).trans ?_
    · refine (contiguity_cs_bounds R P ha hκ hL hM hp₀ hP' hn.1 (hF0 n) (hFb n)
        (samplePrefix n ω)).1.trans (le_of_eq ?_)
      rw [hind]
      ring
    · rw [Real.sqrt_mul hb, ← mul_assoc]
      exact add_le_add le_rfl hn.2

end Conclusion

end CovarianceLoss.PrintedSteps

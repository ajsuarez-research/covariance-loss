import CovarianceLoss.SpectralCollapse.GainRecursion
import CovarianceLoss.ExternalLimit.Contraction
import CovarianceLoss.ExternalLimit.PrefixRow















namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Finset CovarianceLoss.GaussianInterval
  CovarianceLoss.SpectralCollapse
open scoped Topology RealInnerProductSpace

universe u

variable {E : Type u} [MeasurableSpace E] {P : Measure E} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] (R : GainRecursion P H) (G : H →L[ℝ] H) (ε : ℝ) (N : ℕ)

open Classical in
 
noncomputable def truncGain (n : ℕ) (x : Fin n → E) : H →L[ℝ] H :=
  if N ≤ n ∧ ε < ‖R.gain n x - G‖ then G else R.gain n x

theorem norm_truncGain_sub_le_gain (n : ℕ) (x : Fin n → E) :
    ‖truncGain R G ε N n x - G‖ ≤ ‖R.gain n x - G‖ := by
  unfold truncGain
  split_ifs
  · rw [sub_self, norm_zero]
    exact norm_nonneg _
  · exact le_rfl

variable {ε} in
theorem norm_truncGain_sub_le (hε : 0 ≤ ε) {n : ℕ} (hn : N ≤ n) (x : Fin n → E) :
    ‖truncGain R G ε N n x - G‖ ≤ ε := by
  unfold truncGain
  split_ifs with h
  · rwa [sub_self, norm_zero]
  · exact not_lt.1 fun h' => h ⟨hn, h'⟩

theorem norm_truncGain_le (n : ℕ) (x : Fin n → E) :
    ‖truncGain R G ε N n x‖ ≤ max R.gainBound ‖G‖ := by
  unfold truncGain
  split_ifs
  · exact le_max_right _ _
  · exact (R.norm_gain_le n x).trans (le_max_left _ _)

variable {R G ε N} in
theorem truncGain_eq {n : ℕ} {x : Fin n → E} (h : N ≤ n → ‖R.gain n x - G‖ ≤ ε) :
    truncGain R G ε N n x = R.gain n x := by
  unfold truncGain
  split_ifs with h1
  · exact absurd (h h1.1) (not_le.2 h1.2)
  · rfl

 
noncomputable def truncState : (n : ℕ) → (Fin n → E) → H
  | 0, x => R.state 0 x
  | n + 1, x => truncState n (Fin.init x) + ((n : ℝ) + 1)⁻¹ •
      truncGain R G ε N n (Fin.init x) (R.noise (x (Fin.last n)) - truncState n (Fin.init x))

 
noncomputable def truncate : GainRecursion P H where
  state := truncState R G ε N
  gain := truncGain R G ε N
  noise := R.noise
  gainBound := max R.gainBound ‖G‖
  noiseBound := R.noiseBound
  norm_gain_le := norm_truncGain_le R G ε N
  norm_noise_le := R.norm_noise_le
  integral_noise := R.integral_noise
  step n x y := by
    rw [truncState]
    simp only [Fin.init_snoc, Fin.snoc_last]

@[simp]
theorem truncate_noise : (truncate R G ε N).noise = R.noise := rfl

@[simp]
theorem truncate_gain (n : ℕ) (x : Fin n → E) :
    (truncate R G ε N).gain n x = truncGain R G ε N n x := rfl

theorem truncate_gainAt (n : ℕ) (ω : ℕ → E) :
    (truncate R G ε N).gainAt n ω = truncGain R G ε N n (samplePrefix n ω) := rfl

variable {R G ε N} in
 
theorem truncate_path_eq {ω : ℕ → E} (h : ∀ k, N ≤ k → ‖R.gainAt k ω - G‖ ≤ ε) (n : ℕ) :
    (truncate R G ε N).path n ω = R.path n ω := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : (truncate R G ε N).gainAt n ω = R.gainAt n ω := truncGain_eq (h n)
    rw [GainRecursion.path_succ, GainRecursion.path_succ, ih, h1]
    rfl

 
def badSet (N : ℕ) : Set (ℕ → E) := {ω | ∃ k, N ≤ k ∧ ε < ‖R.gainAt k ω - G‖}

variable {R G ε N} in
theorem truncate_path_eq_of_notMem {ω : ℕ → E} (h : ω ∉ badSet R G ε N) (n : ℕ) :
    (truncate R G ε N).path n ω = R.path n ω :=
  truncate_path_eq (fun k hk => not_lt.1 fun h' => h ⟨k, hk, h'⟩) n

theorem norm_truncate_gainAt_sub_le (n : ℕ) (ω : ℕ → E) :
    ‖(truncate R G ε N).gainAt n ω - G‖ ≤ ‖R.gainAt n ω - G‖ :=
  norm_truncGain_sub_le_gain R G ε N n _

 
theorem tendsto_truncate_gainAt {ω : ℕ → E}
    (h : Tendsto (fun n => R.gainAt n ω) atTop (𝓝 G)) :
    Tendsto (fun n => (truncate R G ε N).gainAt n ω) atTop (𝓝 G) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => norm_truncate_gainAt_sub_le R G ε N n ω) h



noncomputable def contractTime (g κ ρ : ℝ) : ℕ := max (startTime ρ) ⌈g ^ 2 / (2 * κ)⌉₊

theorem startTime_le_contractTime (g κ ρ : ℝ) : startTime ρ ≤ contractTime g κ ρ :=
  le_max_left _ _

theorem contractTime_spec {g κ ρ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : contractTime g κ ρ ≤ n) :
    ((n : ℝ) + 1)⁻¹ * g ^ 2 ≤ 2 * κ := by
  have h1 : (⌈g ^ 2 / (2 * κ)⌉₊ : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have h2 : g ^ 2 / (2 * κ) ≤ n := (Nat.le_ceil _).trans h1
  rw [div_le_iff₀ (by positivity)] at h2
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith

variable {R G ε N} in
 
theorem norm_one_sub_truncGain_le {ρ' ρ : ℝ} (hG : ∀ x, ρ' * ‖x‖ ^ 2 ≤ ⟪x, G x⟫) (hε : 0 ≤ ε)
    (hρ : 1 / 2 < ρ) (hκ : 0 < ρ' - ε - ρ) {n : ℕ} (hN : N ≤ n)
    (hn : contractTime (max R.gainBound ‖G‖) (ρ' - ε - ρ) ρ ≤ n) (x : Fin n → E) :
    ‖1 - ((n : ℝ) + 1)⁻¹ • truncGain R G ε N n x‖ ≤ 1 - ρ * ((n : ℝ) + 1)⁻¹ :=
  norm_one_sub_smul_le (coercive_of_norm_sub_le hG (norm_truncGain_sub_le R G N hε hN x))
    (norm_truncGain_le R G ε N n x) (by positivity) (contractTime_spec hκ hn)
    (startTime_spec hρ ((startTime_le_contractTime _ _ _).trans hn)).2.2

variable {G ε} in
 
theorem norm_one_sub_limit_le {ρ' ρ : ℝ} (hG : ∀ x, ρ' * ‖x‖ ^ 2 ≤ ⟪x, G x⟫) (hε : 0 ≤ ε)
    (hρ : 1 / 2 < ρ) (hκ : 0 < ρ' - ε - ρ) {n : ℕ}
    (hn : contractTime (max R.gainBound ‖G‖) (ρ' - ε - ρ) ρ ≤ n) :
    ‖1 - ((n : ℝ) + 1)⁻¹ • G‖ ≤ 1 - ρ * ((n : ℝ) + 1)⁻¹ :=
  norm_one_sub_smul_le (coercive_of_norm_sub_le hG (by simpa using hε)) (le_max_right _ _)
    (by positivity) (contractTime_spec hκ hn)
    (startTime_spec hρ ((startTime_le_contractTime _ _ _).trans hn)).2.2

section Finite

variable [Fintype E] [MeasurableSingletonClass E] [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem measurableSet_badSet : MeasurableSet (badSet R G ε N) := by
  have h : badSet R G ε N =
      ⋃ k, ⋃ (_ : N ≤ k), samplePrefix k ⁻¹' {x | ε < ‖R.gain k x - G‖} := by
    ext ω
    simp [badSet, GainRecursion.gainAt]
  rw [h]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
    measurable_samplePrefix k MeasurableSet.of_discrete

variable {ε} in


theorem tendsto_measureReal_badSet (hε : 0 < ε)
    (hlim : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => R.gainAt n ω) atTop (𝓝 G)) :
    Tendsto (fun N => (Measure.infinitePi fun _ : ℕ => P).real (badSet R G ε N)) atTop
      (𝓝 0) := by
  have hanti : Antitone (badSet R G ε) := fun N N' hNN' ω ⟨k, hk, h⟩ => ⟨k, hNN'.trans hk, h⟩
  have h1 := tendsto_measure_iInter_atTop (μ := Measure.infinitePi fun _ : ℕ => P)
    (fun N => (measurableSet_badSet R G ε N).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have h2 : (Measure.infinitePi fun _ : ℕ => P) (⋂ N, badSet R G ε N) = 0 := by
    refine measure_mono_null (t := {ω | ¬Tendsto (fun n => R.gainAt n ω) atTop (𝓝 G)})
      (fun ω hω hcon => ?_) (ae_iff.1 hlim)
    rw [Set.mem_iInter] at hω
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hcon ε hε
    obtain ⟨k, hk, hlt⟩ := hω N
    have h3 := hN k hk
    rw [dist_eq_norm] at h3
    exact lt_irrefl _ (hlt.trans h3)
  rw [h2] at h1
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1

end Finite

end CovarianceLoss.ExternalLimit

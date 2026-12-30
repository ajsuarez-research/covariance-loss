import CovarianceLoss.Intervention.MaximalFourth
import CovarianceLoss.Intervention.Recursion
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpOrder













namespace CovarianceLoss.Intervention

open MeasureTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped Topology ENNReal InnerProductSpace

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup H]

 
def laterFiltration (ℱ : Filtration ℕ m₀) (N : ℕ) : Filtration ℕ m₀ where
  seq k := ℱ (N + k)
  mono' _ _ hij := ℱ.mono (Nat.add_le_add_left hij N)
  le' k := ℱ.le (N + k)

 
def blockNoise (ζ : ℕ → Ω → H) (N k : ℕ) (ω : Ω) : H :=
  ∑ i ∈ range k, ζ (N + i) ω

 
noncomputable def blockSup (V : ℕ → Ω → H) (N n : ℕ) (ω : Ω) : ℝ :=
  partialSups (fun k => ‖V (N + k) ω‖) n

omit m₀ in
theorem norm_le_blockSup (V : ℕ → Ω → H) (N : ℕ) {k n : ℕ} (hk : k ≤ n) (ω : Ω) :
    ‖V (N + k) ω‖ ≤ blockSup V N n ω :=
  le_partialSups_of_le (fun k => ‖V (N + k) ω‖) hk

omit m₀ in
theorem blockSup_nonneg (V : ℕ → Ω → H) (N n : ℕ) (ω : Ω) : 0 ≤ blockSup V N n ω :=
  (norm_nonneg _).trans (norm_le_blockSup V N (Nat.zero_le n) ω)

 
theorem memLp_partialSups_norm {V : ℕ → Ω → H} {p : ℝ≥0∞} (hV : ∀ k, MemLp (V k) p μ) (n : ℕ) :
    MemLp (fun ω => partialSups (fun k => ‖V k ω‖) n) p μ := by
  induction n with
  | zero => simpa only [partialSups_zero] using (hV 0).norm
  | succ n ih =>
    simp only [partialSups_add_one]
    exact ih.sup (hV (n + 1)).norm

variable [InnerProductSpace ℝ H]

namespace BudgetedRecursion

variable {ℱ : Filtration ℕ m₀} {a κ β : ℝ} {m : ℕ → ℝ} {u : ℕ → Ω → ℝ} {g ζ U : ℕ → Ω → H}

theorem adapted_noise (h : BudgetedRecursion μ ℱ a κ β m u g ζ U) (n : ℕ) :
    StronglyMeasurable[ℱ (n + 1)] (ζ n) := by
  have h1 : ζ n = fun ω => U (n + 1) ω - (U n ω + g n ω) := by
    funext ω
    rw [h.step, add_sub_cancel_left]
  rw [h1]
  exact (h.adapted (n + 1)).sub ((h.adapted_position n).mono (ℱ.mono n.le_succ))

 
theorem boundedMartingale_blockNoise (h : BudgetedRecursion μ ℱ a κ β m u g ζ U) (N : ℕ) :
    BoundedMartingale μ (laterFiltration ℱ N) (blockNoise ζ N) fun _ => β where
  start := ae_of_all _ fun ω => by simp [blockNoise]
  adapted k := Finset.stronglyMeasurable_fun_sum _ fun i hi =>
    (h.adapted_noise (N + i)).mono (ℱ.mono (by have := mem_range.mp hi; omega))
  bound k := by
    filter_upwards [h.noise_le (N + k)] with ω hω
    rwa [blockNoise, blockNoise, sum_range_succ, add_sub_cancel_left]
  centred k := by
    have h1 : (fun ω => blockNoise ζ N (k + 1) ω - blockNoise ζ N k ω) = ζ (N + k) := by
      funext ω
      rw [blockNoise, blockNoise, sum_range_succ, add_sub_cancel_left]
    rw [h1]
    exact h.centred (N + k)

theorem eq_add_blockNoise (h : BudgetedRecursion μ ℱ a κ β m u g ζ U) (N k : ℕ) (ω : Ω) :
    U (N + k) ω = U N ω + ∑ i ∈ range k, g (N + i) ω + blockNoise ζ N k ω := by
  induction k with
  | zero => simp [blockNoise]
  | succ k ih =>
    rw [← add_assoc, h.step, ih, sum_range_succ, blockNoise, blockNoise, sum_range_succ]
    abel

 
theorem sum_block_le (h : BudgetedRecursion μ ℱ a κ β m u g ζ U) (N : ℕ) {k n : ℕ} (hk : k ≤ n)
    (ω : Ω) : ∑ i ∈ range k, u (N + i) ω ≤ m (N + n) := by
  have h1 : spent u (N + n) ω = spent u N ω + ∑ i ∈ range n, u (N + i) ω := by
    rw [spent, spent, sum_range_add]
  have h2 : ∑ i ∈ range k, u (N + i) ω ≤ ∑ i ∈ range n, u (N + i) ω :=
    sum_le_sum_of_subset_of_nonneg (range_mono hk) fun i _ _ => h.weight_nonneg _ ω
  linarith [h.budget (N + n) ω, h.spent_nonneg N ω]



theorem blockSup_le (h : BudgetedRecursion μ ℱ a κ β m u g ζ U) (ha : 0 < a) (hκ : 0 ≤ κ)
    (N n : ℕ) (ω : Ω) : blockSup U N n ω ≤ ‖U N ω‖ +
      partialSups (fun k => ‖blockNoise ζ N k ω‖) n +
        κ * m (N + n) / (a + N) * blockSup U N n ω := by
  have hc : 0 < a + N := by positivity
  have hS := blockSup_nonneg U N n ω
  refine partialSups_le _ _ _ fun k hk => ?_
  have h1 (i : ℕ) (hi : i ∈ range k) :
      ‖g (N + i) ω‖ ≤ κ / (a + N) * blockSup U N n ω * u (N + i) ω := by
    have hi' : i ≤ n := (mem_range.mp hi).le.trans hk
    have hu := h.weight_nonneg (N + i) ω
    have h2 : κ * u (N + i) ω / (a + (N + i : ℕ)) ≤ κ * u (N + i) ω / (a + N) :=
      div_le_div_of_nonneg_left (by positivity) hc (by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) i])
    calc ‖g (N + i) ω‖ ≤ κ * u (N + i) ω / (a + (N + i : ℕ)) * ‖U (N + i) ω‖ := h.drift_le _ ω
      _ ≤ κ * u (N + i) ω / (a + N) * blockSup U N n ω :=
          mul_le_mul h2 (norm_le_blockSup U N hi' ω) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have h3 : ‖∑ i ∈ range k, g (N + i) ω‖ ≤ κ * m (N + n) / (a + N) * blockSup U N n ω := by
    refine (norm_sum_le_of_le _ h1).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (h.sum_block_le N hk ω) (by positivity)).trans_eq ?_
    ring
  have h4 : ‖blockNoise ζ N k ω‖ ≤ partialSups (fun k => ‖blockNoise ζ N k ω‖) n :=
    le_partialSups_of_le (fun k => ‖blockNoise ζ N k ω‖) hk
  rw [h.eq_add_blockNoise N k ω]
  linarith [norm_add₃_le (a := U N ω) (b := ∑ i ∈ range k, g (N + i) ω) (c := blockNoise ζ N k ω)]

section Norms

variable [IsProbabilityMeasure μ] {p : ℝ≥0∞}

omit [InnerProductSpace ℝ H] [IsProbabilityMeasure μ] in
theorem memLp_blockSup {V : ℕ → Ω → H} (hV : ∀ n, MemLp (V n) p μ) (N n : ℕ) :
    MemLp (blockSup V N n) p μ :=
  memLp_partialSups_norm (fun k => hV (N + k)) n

theorem memLp_blockNoiseSup (h : BudgetedRecursion μ ℱ a κ β m u g ζ U) (N n : ℕ) :
    MemLp (fun ω => partialSups (fun k => ‖blockNoise ζ N k ω‖) n) p μ :=
  memLp_partialSups_norm (fun k => (h.boundedMartingale_blockNoise N).memLp k p) n

 
theorem one_sub_mul_lpNorm_blockSup_le (h : BudgetedRecursion μ ℱ a κ β m u g ζ U) (ha : 0 < a)
    (hκ : 0 ≤ κ) (hp : 1 ≤ p) (hU : ∀ n, MemLp (U n) p μ) (N n : ℕ) :
    (1 - κ * m (N + n) / (a + N)) * lpNorm (blockSup U N n) p μ ≤ lpNorm (U N) p μ +
      lpNorm (fun ω => partialSups (fun k => ‖blockNoise ζ N k ω‖) n) p μ := by
  set δ := κ * m (N + n) / (a + N) with hδ
  rcases lt_or_ge (1 - δ) 0 with h0 | h0
  · exact (mul_nonpos_of_nonpos_of_nonneg h0.le lpNorm_nonneg).trans
      (add_nonneg lpNorm_nonneg lpNorm_nonneg)
  have h1 := lpNorm_const_smul (p := p) (1 - δ) (blockSup U N n) μ
  rw [Real.nnNorm_of_nonneg h0, NNReal.coe_mk] at h1
  rw [← h1, ← lpNorm_norm (hU N).aestronglyMeasurable p]
  have h2 : lpNorm ((1 - δ) • blockSup U N n) p μ ≤ lpNorm ((fun ω => ‖U N ω‖) +
      fun ω => partialSups (fun k => ‖blockNoise ζ N k ω‖) n) p μ := by
    refine lpNorm_mono_real ((hU N).norm.add (h.memLp_blockNoiseSup N n)) fun ω => ?_
    rw [Pi.smul_apply, smul_eq_mul, Pi.add_apply,
      Real.norm_of_nonneg (mul_nonneg h0 (blockSup_nonneg U N n ω))]
    linarith [h.blockSup_le ha hκ N n ω]
  exact h2.trans (lpNorm_add_le (hU N).norm hp)

 
theorem dyadic_recursion (h : BudgetedRecursion μ ℱ a κ β m u g ζ U) (ha : 0 < a) (hκ : 0 ≤ κ)
    (hp : 1 ≤ p) (hU : ∀ n, MemLp (U n) p μ) {c : ℝ} {k : ℕ}
    (hZ : lpNorm (fun ω => partialSups (fun j => ‖blockNoise ζ (2 ^ k) j ω‖) (2 ^ k)) p μ ≤
      c * √(2 ^ k))
    (hδ : κ * m (2 ^ k + 2 ^ k) / (a + (2 ^ k : ℕ)) < 1) :
    lpNorm (U (2 ^ (k + 1))) p μ / √(2 ^ (k + 1)) ≤
      (lpNorm (U (2 ^ k)) p μ / √(2 ^ k) + c) /
        (√2 * (1 - κ * m (2 ^ k + 2 ^ k) / (a + (2 ^ k : ℕ)))) := by
  set δ := κ * m (2 ^ k + 2 ^ k) / (a + (2 ^ k : ℕ)) with hδ'
  have hs : 0 < √(2 ^ k : ℝ) := by positivity
  have h1 := h.one_sub_mul_lpNorm_blockSup_le ha hκ hp hU (2 ^ k) (2 ^ k)
  have h2 : lpNorm (U (2 ^ (k + 1))) p μ ≤ lpNorm (blockSup U (2 ^ k) (2 ^ k)) p μ :=
    lpNorm_mono_real (memLp_blockSup hU _ _) fun ω => by
      rw [pow_succ, mul_two]
      exact norm_le_blockSup U (2 ^ k) le_rfl ω
  have h3 : √(2 ^ (k + 1) : ℝ) = √(2 ^ k) * √2 := by
    rw [pow_succ, Real.sqrt_mul (by positivity)]
  have h4 : 0 < 1 - δ := by linarith
  have h5 : (1 - δ) * lpNorm (U (2 ^ (k + 1))) p μ ≤ lpNorm (U (2 ^ k)) p μ + c * √(2 ^ k) :=
    (mul_le_mul_of_nonneg_left h2 h4.le).trans (h1.trans (by linarith))
  rw [h3, div_le_div_iff₀ (by positivity) (by positivity), add_mul]
  have h6 : lpNorm (U (2 ^ k)) p μ / √(2 ^ k) * (√(2 ^ k) * √2) =
      lpNorm (U (2 ^ k)) p μ * √2 := by
    field_simp
  rw [h6]
  nlinarith [mul_le_mul_of_nonneg_right h5 (Real.sqrt_nonneg 2)]

end Norms

end BudgetedRecursion

 
noncomputable def growthBound (a κ β D : ℝ) : ℕ → ℝ
  | 0 => D
  | n + 1 => (1 + κ / (a + n)) * growthBound a κ β D n + β

theorem growthBound_nonneg {a κ β D : ℝ} (ha : 0 < a) (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (hD : 0 ≤ D) :
    ∀ n, 0 ≤ growthBound a κ β D n
  | 0 => hD
  | n + 1 => by
    have := growthBound_nonneg ha hκ hβ hD n
    rw [growthBound]
    positivity

theorem growthBound_mono {a κ β D : ℝ} (ha : 0 < a) (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (hD : 0 ≤ D) :
    Monotone (growthBound a κ β D) := by
  refine monotone_nat_of_le_succ fun n => ?_
  have h1 := growthBound_nonneg ha hκ hβ hD n
  have h2 : 0 ≤ κ / (a + n) * growthBound a κ β D n := by positivity
  rw [growthBound]
  linarith

section Norms

variable [IsProbabilityMeasure μ] {p : ℝ≥0∞} {ℱ : Filtration ℕ m₀} {a κ β : ℝ} {m : ℕ → ℝ}
  {u : ℕ → Ω → ℝ} {g ζ U : ℕ → Ω → H}

theorem BudgetedRecursion.lpNorm_le_growthBound (h : BudgetedRecursion μ ℱ a κ β m u g ζ U)
    (ha : 0 < a) (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (hp : 1 ≤ p) (hU : ∀ n, MemLp (U n) p μ) {D : ℝ}
    (hD : lpNorm (U 0) p μ ≤ D) (n : ℕ) : lpNorm (U n) p μ ≤ growthBound a κ β D n := by
  induction n with
  | zero => exact hD
  | succ n ih =>
    have hc : 0 < a + n := by positivity
    have h1 : U (n + 1) = (fun ω => U n ω + g n ω) + ζ n := funext (h.step n)
    have h2 : lpNorm (fun ω => U n ω + g n ω) p μ ≤ (1 + κ / (a + n)) * lpNorm (U n) p μ := by
      have h3 := lpNorm_const_smul (p := p) (1 + κ / (a + n)) (fun ω => ‖U n ω‖) μ
      rw [Real.nnNorm_of_nonneg (by positivity), NNReal.coe_mk,
        lpNorm_norm (hU n).aestronglyMeasurable p] at h3
      rw [← h3]
      refine lpNorm_mono_real ((hU n).norm.const_smul _) fun ω => ?_
      refine (h.norm_position_le n ω).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have h4 : κ * u n ω / (a + n) ≤ κ / (a + n) :=
        div_le_div_of_nonneg_right (mul_le_of_le_one_right hκ (h.weight_le_one n ω)) hc.le
      linarith
    have h5 : lpNorm (ζ n) p μ ≤ β := by
      have h6 := eLpNorm_le_of_ae_bound (p := p) (h.aestronglyMeasurable_noise n) (h.noise_le n)
      rw [measure_univ, ENNReal.one_rpow, one_mul] at h6
      exact ENNReal.toReal_le_of_le_ofReal hβ h6
    rw [h1, growthBound]
    refine (lpNorm_add_le (h.memLp_position ha hκ (hU n)) hp).trans (add_le_add ?_ h5)
    exact h2.trans (mul_le_mul_of_nonneg_left ih (by positivity))

end Norms

 
theorem tendsto_blockShare {a κ : ℝ} {m : ℕ → ℝ} (ha : 0 < a)
    (hm : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => κ * m (N + N) / (a + N)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => N + N) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_add_left N N) tendsto_id
  have h2 := ((hm.comp h1).norm.const_mul (2 * |κ|))
  rw [norm_zero, mul_zero] at h2
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : 0 < a + N := by positivity
  rw [Function.comp_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_mul,
    abs_of_pos hc, Nat.abs_cast]
  push_cast
  rw [div_le_iff₀ hc]
  have h3 : 2 * |κ| * (|m (N + N)| / (N + N)) * (a + N) =
      |κ| * |m (N + N)| * ((a + N) / N) := by
    field_simp
    ring
  rw [h3]
  refine le_mul_of_one_le_right (by positivity) ?_
  rw [one_le_div hN']
  linarith

 
theorem dyadic_bound {v δ : ℕ → ℝ} {c V : ℝ} {k₀ : ℕ} (hδ : ∀ k, k₀ ≤ k → δ k ≤ 1 / 8)
    (h : ∀ k, k₀ ≤ k → v (k + 1) ≤ (v k + c) / (√2 * (1 - δ k))) (hv : v k₀ ≤ V)
    (hc : 5 * c ≤ V) (hV : 0 ≤ V + c) {k : ℕ} (hk : k₀ ≤ k) : v k ≤ V := by
  induction k, hk using Nat.le_induction with
  | base => exact hv
  | succ k hk ih =>
    have h1 : (6 / 5 : ℝ) ≤ √2 * (1 - δ k) := by
      have h2 : (7 / 5 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
      nlinarith [hδ k hk]
    refine (h k hk).trans ?_
    rw [div_le_iff₀ (by linarith)]
    have h3 : v k + c ≤ V + c := by linarith
    have h4 : V + c ≤ V * (6 / 5) := by linarith
    have hV' : 0 ≤ V := by
      by_contra hneg
      linarith
    exact h3.trans (h4.trans (mul_le_mul_of_nonneg_left h1 hV'))

omit [InnerProductSpace ℝ H] in
theorem lpNorm_blockSup_le_sum [IsProbabilityMeasure μ] {p : ℝ≥0∞} (hp : 1 ≤ p) {V : ℕ → Ω → H}
    (hV : ∀ n, MemLp (V n) p μ) (N n : ℕ) :
    lpNorm (blockSup V N n) p μ ≤ ∑ k ∈ range (n + 1), lpNorm (V (N + k)) p μ := by
  have h1 : lpNorm (blockSup V N n) p μ ≤
      lpNorm (∑ k ∈ range (n + 1), fun ω => ‖V (N + k) ω‖) p μ := by
    refine lpNorm_mono_real (memLp_finsetSum' _ fun k _ => (hV (N + k)).norm) fun ω => ?_
    rw [Real.norm_of_nonneg (blockSup_nonneg V N n ω), Finset.sum_apply]
    exact partialSups_le _ _ _ fun k hk => single_le_sum (f := fun k => ‖V (N + k) ω‖)
      (fun i _ => norm_nonneg _) (mem_range.2 (Nat.lt_succ_of_le hk))
  refine h1.trans ((lpNorm_sum_le (fun k _ => (hV (N + k)).norm) hp).trans_eq ?_)
  exact sum_congr rfl fun k _ => lpNorm_norm (hV (N + k)).aestronglyMeasurable p

section Uniform

universe v w





theorem exists_lpNorm_blockSup_le {a κ β c D : ℝ} {m : ℕ → ℝ} (ha : 0 < a) (hκ : 0 ≤ κ)
    (hβ : 0 ≤ β) (hc : 0 ≤ c) (hD : 0 ≤ D) (hm : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0))
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type v} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
      [IsProbabilityMeasure μ] {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      {ℱ : Filtration ℕ m₀} {u : ℕ → Ω → ℝ} {g ζ U : ℕ → Ω → H},
      BudgetedRecursion μ ℱ a κ β m u g ζ U → MemLp (U 0) p μ → lpNorm (U 0) p μ ≤ D →
      (∀ N : ℕ, lpNorm (fun ω => partialSups (fun k => ‖blockNoise ζ N k ω‖) N) p μ ≤
        c * √N) → ∀ k : ℕ, lpNorm (blockSup U (2 ^ k) (2 ^ k)) p μ ≤ C * √(2 ^ k) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((tendsto_blockShare (κ := κ) ha hm).eventually_le_const
    (by norm_num : (0 : ℝ) < 1 / 8))
  set G := growthBound a κ β D (2 ^ (N₀ + 1)) with hG
  have hG0 : 0 ≤ G := growthBound_nonneg ha hκ hβ hD _
  set V := max G (5 * c) with hV
  have hV0 : 0 ≤ V := hG0.trans (le_max_left _ _)
  refine ⟨max (8 / 7 * (V + c)) ((2 ^ N₀ + 1) * G), le_max_of_le_left (by positivity),
    fun {Ω m₀ μ _ H _ _ ℱ u g ζ U} h h0 hD' hZ k => ?_⟩
  have hU := h.memLp ha hκ h0
  have hgrow (n : ℕ) (hn : n ≤ 2 ^ (N₀ + 1)) : lpNorm (U n) p μ ≤ G :=
    (h.lpNorm_le_growthBound ha hκ hβ hp hU hD' n).trans (growthBound_mono ha hκ hβ hD hn)
  have hZ' (k : ℕ) : lpNorm (fun ω => partialSups (fun j => ‖blockNoise ζ (2 ^ k) j ω‖) (2 ^ k))
      p μ ≤ c * √(2 ^ k) := by
    simpa using hZ (2 ^ k)
  have hs (k : ℕ) : 1 ≤ √(2 ^ k : ℝ) := Real.one_le_sqrt.2 (one_le_pow₀ one_le_two)
  have hδ (k : ℕ) (hk : N₀ ≤ k) : κ * m (2 ^ k + 2 ^ k) / (a + (2 ^ k : ℕ)) ≤ 1 / 8 :=
    hN₀ _ (hk.trans Nat.lt_two_pow_self.le)
  rcases le_total N₀ k with hk | hk
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
    have hv : lpNorm (U (2 ^ k)) p μ / √(2 ^ k) ≤ V := by
      refine dyadic_bound (v := fun k => lpNorm (U (2 ^ k)) p μ / √(2 ^ k)) (k₀ := N₀) hδ
        (fun j hj => h.dyadic_recursion ha hκ hp hU (hZ' j) ((hδ j hj).trans_lt (by norm_num)))
        ?_ (le_max_right _ _) (by positivity) hk
      exact (div_le_self lpNorm_nonneg (hs N₀)).trans ((hgrow _ (Nat.pow_le_pow_right two_pos
        N₀.le_succ)).trans (le_max_left _ _))
    rw [div_le_iff₀ (by linarith [hs k])] at hv
    have h1 := h.one_sub_mul_lpNorm_blockSup_le ha hκ hp hU (2 ^ k) (2 ^ k)
    have h2 : 7 / 8 * lpNorm (blockSup U (2 ^ k) (2 ^ k)) p μ ≤
        (1 - κ * m (2 ^ k + 2 ^ k) / (a + (2 ^ k : ℕ))) *
          lpNorm (blockSup U (2 ^ k) (2 ^ k)) p μ :=
      mul_le_mul_of_nonneg_right (by linarith [hδ k hk]) lpNorm_nonneg
    linarith [hZ' k]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
    have hk' : 2 ^ k ≤ 2 ^ N₀ := Nat.pow_le_pow_right two_pos hk
    have h1 : lpNorm (blockSup U (2 ^ k) (2 ^ k)) p μ ≤ (2 ^ k + 1) * G := by
      refine (lpNorm_blockSup_le_sum hp hU _ _).trans ((sum_le_sum fun j hj => hgrow (2 ^ k + j)
        ?_).trans_eq ?_)
      · have := mem_range.1 hj
        rw [pow_succ]
        omega
      · rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring
    refine h1.trans ((mul_le_mul_of_nonneg_right ?_ hG0).trans
      (le_mul_of_one_le_right (by positivity) (hs k)))
    have h2 : (2 ^ k : ℝ) ≤ 2 ^ N₀ := by exact_mod_cast hk'
    linarith

end Uniform

end CovarianceLoss.Intervention

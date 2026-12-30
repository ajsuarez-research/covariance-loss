import CovarianceLoss.GaussianInterval.SparseFreezes
import Mathlib.Probability.CondVar


















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

variable {Ω : Type*}

 
theorem condExp_le_of_tendsto {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : ℕ → Ω → ℝ} {Y' Z : Ω → ℝ} {K : ℝ} (hY : ∀ j, AEStronglyMeasurable (Y j) μ)
    (hK : ∀ j, ∀ᵐ ω ∂μ, ‖Y j ω‖ ≤ K)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun j => Y j ω) atTop (𝓝 (Y' ω)))
    (h : ∀ j, μ[Y j | m] ≤ᵐ[μ] Z) : μ[Y' | m] ≤ᵐ[μ] Z := by
  have h1 := tendsto_eLpNorm_one_of_dominated hY (integrable_const K) hK hlim
  have hi (j : ℕ) : Integrable (Y j) μ := Integrable.of_bound (hY j) K (hK j)
  have hi' : Integrable Y' μ := by
    refine Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop hY hlim) K ?_
    filter_upwards [hlim, ae_all_iff.2 hK] with ω h2 h3
    exact le_of_tendsto' h2.norm h3
  have h2 : Tendsto (fun j => eLpNorm (μ[Y j | m] - μ[Y' | m]) 1 μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun j => ?_
    rw [← eLpNorm_congr_ae (condExp_sub (hi j) hi' m)]
    exact eLpNorm_condExp_le_eLpNorm _ le_rfl
  obtain ⟨ns, -, h3⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero h2).exists_seq_tendsto_ae
  filter_upwards [h3, ae_all_iff.2 h] with ω h4 h5
  exact le_of_tendsto' h4 fun j => h5 (ns j)

variable {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ m₀}
  {M : ℕ → Ω → ℝ} {L : Ω → ℝ} {s r : ℕ → ℝ} {B C : ℝ}



theorem condExp_sq_le (hM : Martingale M 𝒢 μ) (hB : ∀ k, ∀ᵐ ω ∂μ, |M k ω| ≤ B)
    (hv : ∀ k, μ[fun ω => (M (k + 1) ω - M k ω) ^ 2 | 𝒢 k] ≤ᵐ[μ] fun ω => s k * M k ω)
    (k j : ℕ) : μ[fun ω => M (k + j) ω ^ 2 | 𝒢 k] ≤ᵐ[μ]
      fun ω => M k ω ^ 2 + (∑ i ∈ range j, s (k + i)) * M k ω := by
  have hL2 (i : ℕ) : MemLp (M i) 2 μ :=
    MemLp.of_bound (hM.integrable i).aestronglyMeasurable B (hB i)
  induction j with
  | zero =>
    refine (EventuallyEq.of_eq ?_).le
    have h1 : StronglyMeasurable[𝒢 k] fun ω => M (k + 0) ω ^ 2 := (hM.stronglyAdapted k).pow 2
    rw [condExp_of_stronglyMeasurable (𝒢.le k) h1 (hL2 k).integrable_sq]
    simp
  | succ j ih =>
    have h1 := condVar_ae_eq_condExp_sq_sub_sq_condExp (μ := μ) (𝒢.le (k + j)) (hL2 (k + j + 1))
    have h2 : Var[M (k + j + 1); μ | 𝒢 (k + j)] =ᵐ[μ]
        μ[fun ω => (M (k + j + 1) ω - M (k + j) ω) ^ 2 | 𝒢 (k + j)] := by
      refine condExp_congr_ae ?_
      filter_upwards [hM.condExp_ae_eq (k + j).le_succ] with ω hω
      rw [Pi.pow_apply, Pi.sub_apply, hω]
    have h3 : μ[fun ω => M (k + j + 1) ω ^ 2 | 𝒢 (k + j)] ≤ᵐ[μ]
        fun ω => M (k + j) ω ^ 2 + s (k + j) * M (k + j) ω := by
      filter_upwards [h1, h2, hv (k + j), hM.condExp_ae_eq (k + j).le_succ] with ω e1 e2 e3 e4
      rw [e2, Pi.sub_apply, Pi.pow_apply, e4] at e1
      have e5 : (μ[fun ω => M (k + j + 1) ω ^ 2 | 𝒢 (k + j)]) ω =
          (μ[M (k + j + 1) ^ 2 | 𝒢 (k + j)]) ω := rfl
      rw [e5]
      linarith
    have h4 := condExp_condExp_of_le (μ := μ) (f := fun ω => M (k + j + 1) ω ^ 2)
      (𝒢.mono (Nat.le_add_right k j)) (𝒢.le (k + j))
    have h5 := condExp_mono (m := 𝒢 k) integrable_condExp
      ((hL2 (k + j)).integrable_sq.add ((hM.integrable (k + j)).const_mul (s (k + j)))) h3
    have h6 := condExp_add (hL2 (k + j)).integrable_sq
      ((hM.integrable (k + j)).const_mul (s (k + j))) (𝒢 k)
    have h7 := condExp_smul (μ := μ) (s (k + j)) (M (k + j)) (𝒢 k)
    filter_upwards [h4, h5, h6, h7, ih, hM.condExp_ae_eq (Nat.le_add_right k j)]
      with ω e1 e2 e3 e4 e5 e6
    rw [← Nat.add_assoc, ← e1, sum_range_succ, add_mul, ← add_assoc]
    refine e2.trans (e3.trans_le ?_)
    rw [Pi.add_apply]
    refine add_le_add e5 (le_of_eq (e4.trans ?_))
    rw [Pi.smul_apply, e6, smul_eq_mul]




theorem ae_limit_pos (hM : Martingale M 𝒢 μ) (hB : ∀ k, ∀ᵐ ω ∂μ, M k ω ≤ B) (hr : ∀ k, 0 < r k)
    (hrM : ∀ k, ∀ᵐ ω ∂μ, r k ≤ M k ω) (hs : Summable s) (hs0 : ∀ k, 0 ≤ s k)
    (hv : ∀ k, μ[fun ω => (M (k + 1) ω - M k ω) ^ 2 | 𝒢 k] ≤ᵐ[μ] fun ω => s k * M k ω)
    (hC : ∀ k, ∑' i, s (k + i) ≤ C * r k)
    (hL : ∀ᵐ ω ∂μ, Tendsto (fun k => M k ω) atTop (𝓝 (L ω))) : ∀ᵐ ω ∂μ, 0 < L ω := by
  have hB' (k : ℕ) : ∀ᵐ ω ∂μ, |M k ω| ≤ B := by
    filter_upwards [hB k, hrM k] with ω h1 h2
    rwa [abs_of_nonneg ((hr k).le.trans h2)]
  have hsk (k : ℕ) : Summable fun i => s (k + i) :=
    ((summable_nat_add_iff k).2 hs).congr fun i => by rw [add_comm]
  have hC0 : 0 ≤ C := by
    have h1 := (tsum_nonneg fun i => hs0 (0 + i)).trans (hC 0)
    exact nonneg_of_mul_nonneg_left h1 (hr 0)
  have hL2 (i : ℕ) : MemLp (M i) 2 μ :=
    MemLp.of_bound (hM.integrable i).aestronglyMeasurable B (hB' i)
  set L₀ := 𝒢.limitProcess M μ with hL₀
  have hconv : ∀ᵐ ω ∂μ, Tendsto (fun k => M k ω) atTop (𝓝 (L₀ ω)) := by
    refine hM.submartingale.ae_tendsto_limitProcess
      (lt_of_le_of_lt (b := ENNReal.ofReal B) (iSup_le fun k => ?_) ENNReal.ofReal_lt_top)
    refine (eLpNorm_le_of_ae_bound (hM.integrable k).aestronglyMeasurable (hB' k)).trans ?_
    simp
  have hLL : ∀ᵐ ω ∂μ, L ω = L₀ ω := by
    filter_upwards [hL, hconv] with ω h1 h2
    exact tendsto_nhds_unique h1 h2
  have hL0 : ∀ᵐ ω ∂μ, 0 ≤ L₀ ω := by
    filter_upwards [hconv, ae_all_iff.2 hrM] with ω h1 h2
    exact ge_of_tendsto' h1 fun k => (hr k).le.trans (h2 k)
  have hle : ⨆ n, 𝒢 n ≤ m₀ := iSup_le 𝒢.le
  have hLm : StronglyMeasurable[⨆ n, 𝒢 n] L₀ := Filtration.stronglyMeasurable_limitProcess
  have hN : MeasurableSet[⨆ n, 𝒢 n] {ω | L₀ ω ≤ 0} := hLm.measurable measurableSet_Iic
  set g : Ω → ℝ := {ω | L₀ ω ≤ 0}.indicator fun _ => 1 with hg
  have hgm : StronglyMeasurable[⨆ n, 𝒢 n] g := stronglyMeasurable_const.indicator hN
  have hgi : Integrable g μ := (integrable_const (1 : ℝ)).indicator (hle _ hN)
  have hkey (k : ℕ) : μ[g | 𝒢 k] ≤ᵐ[μ] fun _ => 1 - (1 + C)⁻¹ := by
    obtain ⟨t, ht⟩ : ∃ t, t = ∑' i, s (k + i) := ⟨_, rfl⟩
    have ht0 : 0 ≤ t := ht ▸ tsum_nonneg fun i => hs0 (k + i)
    have htC : t ≤ C * r k := ht ▸ hC k
    have htj (j : ℕ) : ∑ i ∈ range j, s (k + i) ≤ t :=
      ht ▸ (hsk k).sum_le_tsum _ fun i _ => hs0 (k + i)
    set l : Ω → ℝ := fun ω => (M k ω + t)⁻¹ with hl
    have hlm : StronglyMeasurable[𝒢 k] l :=
      ((hM.stronglyAdapted k).measurable.add_const t).inv.stronglyMeasurable
    have hlb : ∀ᵐ ω ∂μ, 0 ≤ l ω ∧ l ω ≤ (r k)⁻¹ := by
      filter_upwards [hrM k] with ω h1
      have h2 : r k ≤ M k ω + t := by linarith
      exact ⟨inv_nonneg.2 ((hr k).le.trans h2), inv_anti₀ (hr k) h2⟩
    set Y : ℕ → Ω → ℝ := fun j ω => (1 - l ω * M (k + j) ω) ^ 2 with hY
    have hYm (j : ℕ) : AEStronglyMeasurable (Y j) μ :=
      (aestronglyMeasurable_const.sub ((hlm.mono (𝒢.le k)).aestronglyMeasurable.mul
        (hM.integrable (k + j)).aestronglyMeasurable)).pow 2
    have hYb (j : ℕ) : ∀ᵐ ω ∂μ, ‖Y j ω‖ ≤ (1 + (r k)⁻¹ * B) ^ 2 := by
      filter_upwards [hlb, hB' (k + j)] with ω h1 h2
      rw [hY, norm_pow, Real.norm_eq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
      rw [abs_one, abs_mul, abs_of_nonneg h1.1]
      exact add_le_add le_rfl (mul_le_mul h1.2 h2 (abs_nonneg _) (inv_nonneg.2 (hr k).le))
    have hYl : ∀ᵐ ω ∂μ, Tendsto (fun j => Y j ω) atTop (𝓝 ((1 - l ω * L₀ ω) ^ 2)) := by
      filter_upwards [hconv] with ω h1
      have h2 : Tendsto (fun j => M (k + j) ω) atTop (𝓝 (L₀ ω)) :=
        (h1.comp (tendsto_add_atTop_nat k)).congr fun j => by rw [Function.comp_apply, add_comm]
      exact ((h2.const_mul (l ω)).const_sub 1).pow 2
    have hYc (j : ℕ) : μ[Y j | 𝒢 k] ≤ᵐ[μ] fun _ => 1 - (1 + C)⁻¹ := by
      have hsq : StronglyMeasurable[𝒢 k] fun ω => l ω ^ 2 := hlm.pow 2
      have hl2 : ∀ᵐ ω ∂μ, ‖l ω ^ 2‖ ≤ (r k)⁻¹ ^ 2 := by
        filter_upwards [hlb] with ω h1
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ h1.1 h1.2 2
      have hl1 : ∀ᵐ ω ∂μ, ‖l ω‖ ≤ (r k)⁻¹ := by
        filter_upwards [hlb] with ω h1
        rw [Real.norm_of_nonneg h1.1]
        exact h1.2
      have hi1 : Integrable (fun ω => l ω * M (k + j) ω) μ :=
        (hM.integrable (k + j)).bdd_mul (hlm.mono (𝒢.le k)).aestronglyMeasurable hl1
      have hi2 : Integrable (fun ω => l ω ^ 2 * M (k + j) ω ^ 2) μ :=
        (hL2 (k + j)).integrable_sq.bdd_mul (hsq.mono (𝒢.le k)).aestronglyMeasurable hl2
      have e1 : Y j = (fun _ => (1 : ℝ)) - (2 : ℝ) • (fun ω => l ω * M (k + j) ω) +
          fun ω => l ω ^ 2 * M (k + j) ω ^ 2 := by
        funext ω
        simp only [hY, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have h1 := condExp_add ((integrable_const (1 : ℝ)).sub (hi1.smul (2 : ℝ))) hi2 (𝒢 k)
      have h2 := condExp_sub (integrable_const (1 : ℝ)) (hi1.smul (2 : ℝ)) (𝒢 k)
      have h3 := condExp_smul (μ := μ) (2 : ℝ) (fun ω => l ω * M (k + j) ω) (𝒢 k)
      have h4 := condExp_mul_of_stronglyMeasurable_left hlm hi1 (hM.integrable (k + j))
      have h5 := condExp_mul_of_stronglyMeasurable_left hsq hi2 (hL2 (k + j)).integrable_sq
      have h6 : μ[fun _ : Ω => (1 : ℝ) | 𝒢 k] = fun _ => 1 := condExp_const (𝒢.le k) 1
      rw [e1]
      filter_upwards [h1, h2, h3, h4, h5, condExp_sq_le hM hB' hv k j,
        hM.condExp_ae_eq (Nat.le_add_right k j), hrM k] with ω a1 a2 a3 a4 a5 a6 a7 a8
      have a9 : (μ[fun ω => l ω * M (k + j) ω | 𝒢 k]) ω = l ω * M k ω := by
        rw [← a7]
        exact a4
      have a10 : (μ[fun ω => l ω ^ 2 * M (k + j) ω ^ 2 | 𝒢 k]) ω =
          l ω ^ 2 * (μ[fun ω => M (k + j) ω ^ 2 | 𝒢 k]) ω := a5
      rw [a1, Pi.add_apply, a2, Pi.sub_apply, a3, Pi.smul_apply, h6, a9, a10, smul_eq_mul]
      have b1 : 0 < M k ω := (hr k).trans_le a8
      have b2 : 0 < M k ω + t := by linarith
      have b3 : l ω * (M k ω + t) = 1 := inv_mul_cancel₀ b2.ne'
      have b4 : l ω ^ 2 * (μ[fun ω => M (k + j) ω ^ 2 | 𝒢 k]) ω ≤ l ω * M k ω := by
        have c1 : (μ[fun ω => M (k + j) ω ^ 2 | 𝒢 k]) ω ≤ (M k ω + t) * M k ω := by
          refine a6.trans ?_
          rw [add_mul, ← sq]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (htj j) b1.le)
        calc l ω ^ 2 * (μ[fun ω => M (k + j) ω ^ 2 | 𝒢 k]) ω
            ≤ l ω ^ 2 * ((M k ω + t) * M k ω) := mul_le_mul_of_nonneg_left c1 (sq_nonneg _)
          _ = l ω * (l ω * (M k ω + t)) * M k ω := by ring
          _ = l ω * M k ω := by rw [b3, mul_one]
      have b5 : (1 + C)⁻¹ ≤ l ω * M k ω := by
        have c1 : M k ω + t ≤ (1 + C) * M k ω := by
          have c2 : C * r k ≤ C * M k ω := mul_le_mul_of_nonneg_left a8 hC0
          linarith
        have c2 : l ω * M k ω = M k ω / (M k ω + t) := by
          rw [hl, div_eq_inv_mul]
        rw [c2, inv_eq_one_div, div_le_div_iff₀ (by positivity) b2, one_mul, mul_comm]
        exact c1
      linarith
    refine (condExp_mono (m := 𝒢 k) hgi ?_ ?_).trans (condExp_le_of_tendsto hYm hYb hYl hYc)
    · refine Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop hYm hYl)
        ((1 + (r k)⁻¹ * B) ^ 2) ?_
      filter_upwards [hYl, ae_all_iff.2 hYb] with ω h1 h2
      exact le_of_tendsto' h1.norm h2
    · filter_upwards [hL0] with ω h1
      by_cases h2 : L₀ ω ≤ 0
      · have h3 : L₀ ω = 0 := le_antisymm h2 h1
        rw [hg, Set.indicator_of_mem (show ω ∈ {ω | L₀ ω ≤ 0} from h2), h3]
        simp
      · rw [hg, Set.indicator_of_notMem (show ω ∉ {ω | L₀ ω ≤ 0} from h2)]
        exact sq_nonneg _
  filter_upwards [hgi.tendsto_ae_condExp hgm, ae_all_iff.2 hkey, hLL] with ω h1 h2 h3
  have h4 : g ω ≤ 1 - (1 + C)⁻¹ := le_of_tendsto' h1 h2
  rw [h3]
  by_contra h5
  rw [hg, Set.indicator_of_mem (show ω ∈ {ω | L₀ ω ≤ 0} from not_lt.1 h5)] at h4
  have h6 : 0 < (1 + C)⁻¹ := by positivity
  linarith

end CovarianceLoss.GaussianInterval

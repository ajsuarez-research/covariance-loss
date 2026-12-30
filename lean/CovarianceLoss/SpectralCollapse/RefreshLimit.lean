import CovarianceLoss.SpectralCollapse.RefreshPath
import CovarianceLoss.SpectralCollapse.RefreshRule
import CovarianceLoss.StationaryCovariance















namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Filter Finset CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology Matrix

section Critical

variable {E : Type*} {f : E → ℝ} {a B : ℝ}

 
theorem exists_refreshWeight_bound {c : ℝ} (ha : 0 < a) (hc : c ≤ 1) :
    ∃ W, 0 ≤ W ∧ ∀ i, |refreshWeight a c i| ≤ W := by
  obtain ⟨M, hM⟩ := (tendsto_rpow_mul_refreshWeight ha hc).norm.bddAbove_range
  have h1 (i : ℕ) : |refreshWeight a c i| ≤ M := by
    have h2 : ‖((i + 1 : ℕ) : ℝ) ^ (1 - c) * refreshWeight a c i‖ ≤ M := hM ⟨i, rfl⟩
    have h3 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) ^ (1 - c) :=
      Real.one_le_rpow (by exact_mod_cast Nat.succ_pos i) (by linarith)
    rw [norm_mul, Real.norm_of_nonneg (by linarith), Real.norm_eq_abs] at h2
    exact (le_mul_of_one_le_left (abs_nonneg _) h3).trans h2
  exact ⟨M, (abs_nonneg _).trans (h1 0), h1⟩

 
theorem tendsto_sqrt_div_log_mul_decay (ha : 0 < a) :
    Tendsto (fun n : ℕ => √(n / Real.log n) * decay a (1 / 2) n) atTop (𝓝 0) := by
  have h1 := tendsto_rpow_mul_decay ha (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have h2 : Tendsto (fun n : ℕ => √(Real.log n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine (h1.div_atTop h2).congr fun n => ?_
  rw [Real.sqrt_div n.cast_nonneg, ← Real.sqrt_eq_rpow]
  ring

variable [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]



theorem refreshPath_critical (ha : 0 < a) (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    (hmean : ∫ y, f y ∂P = 0) {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (Var[f; P] / 4).toNNReal) ν) (y₀ : ℝ) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n / Real.log n) * refreshPath a (1 / 2) y₀ f n ω)
      atTop Z (fun _ => Measure.infinitePi fun _ : ℕ => P) ν := by
  have hc1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB P.nonempty_of_neZero.some)
  obtain ⟨W, hW0, hW⟩ := exists_refreshWeight_bound ha hc1
  set s : ℕ → ℝ := fun n => √(n / Real.log n) * decay a (1 / 2) n with hs
  have hs0 (n : ℕ) : 0 ≤ s n := mul_nonneg (Real.sqrt_nonneg _) (decay_pos ha hc1 n).le
  have hslim : Tendsto s atTop (𝓝 0) := tendsto_sqrt_div_log_mul_decay ha
  have hvar0 : ∫ y, f y ^ 2 ∂P = Var[f; P] :=
    (variance_of_integral_eq_zero hf.aemeasurable hmean).symm
  set b : ℕ → ℝ := fun n => s n * (W * B) with hb
  have hb0 (n : ℕ) : 0 ≤ b n := mul_nonneg (hs0 n) (mul_nonneg hW0 hB0)
  have hblim : Tendsto b atTop (𝓝 0) := by simpa using hslim.mul_const (W * B)
  set ζ : ∀ n, Fin n → E → ℝ := fun n i y => s n * refreshWeight a (1 / 2) i * f y with hζ
  have hζm (n : ℕ) (i : Fin n) : Measurable (ζ n i) := hf.const_mul _
  have hζb (n : ℕ) (i : Fin n) (y : E) : |ζ n i y| ≤ b n := by
    rw [hζ, hb]
    simp only
    rw [abs_mul, abs_mul, abs_of_nonneg (hs0 n), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hW i) (hB y) (abs_nonneg _) hW0) (hs0 n)
  have hζL (n : ℕ) (i : Fin n) (p : ℝ≥0∞) : MemLp (ζ n i) p P :=
    MemLp.of_bound (hζm n i).aestronglyMeasurable (b n)
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hζb n i y)
  have hsq (n : ℕ) (i : Fin n) : ∫ y, ζ n i y ^ 2 ∂P ≤ b n ^ 2 := by
    have h1 := norm_integral_le_of_norm_le_const (μ := P) (f := fun y => ζ n i y ^ 2)
      (C := b n ^ 2) (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hζb n i y) 2)
    rw [probReal_univ, mul_one] at h1
    exact (Real.le_norm_self _).trans h1
  have hrow := tendsto_rowSum_gaussianReal (Q := fun n (_ : Fin n) => P) (Z := ζ)
    (c := fun n => b n + b n ^ 2) (v := (Var[f; P] / 4).toNNReal) hζm (fun n i => hζL n i 3)
    (by simpa using hblim.add (hblim.pow 2))
    (Eventually.of_forall fun n i => by
      simp only [hζ, integral_const_mul, hmean, mul_zero])
    (Eventually.of_forall fun n i => (hsq n i).trans (le_add_of_nonneg_left (hb0 n)))
    (Eventually.of_forall fun n i => by
      have h1 : ∫ y, |ζ n i y| ^ 3 ∂P ≤ ∫ y, b n * ζ n i y ^ 2 ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ fun y => by positivity)
          ((hζL n i 2).integrable_sq.const_mul _) (ae_of_all _ fun y => ?_)
        simp only
        rw [pow_succ, sq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hζb n i y) (sq_nonneg _)
      rw [integral_const_mul] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun y => sq_nonneg _))
      linarith [sq_nonneg (b n)])
    (by
      rw [Real.coe_toNNReal _ (div_nonneg (variance_nonneg _ _) (by norm_num))]
      have h1 := (tendsto_critical_variance ha).mul_const Var[f; P]
      rw [show 1 / 4 * Var[f; P] = Var[f; P] / 4 by ring] at h1
      refine h1.congr fun n => ?_
      have h2 : (0 : ℝ) ≤ n / Real.log n := div_nonneg n.cast_nonneg (Real.log_natCast_nonneg n)
      simp only [hζ, mul_pow, integral_const_mul, hvar0, hs, Real.sq_sqrt h2]
      rw [Fin.sum_univ_eq_sum_range (fun i => (n / Real.log n * decay a (1 / 2) n ^ 2 *
        refreshWeight a (1 / 2) i ^ 2) * Var[f; P]) n, ← sum_mul, mul_sum])
  have hmain : TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → E) => ∑ i ∈ range n, s n * refreshWeight a (1 / 2) i * f (ω i))
      atTop Z (fun _ => Measure.infinitePi fun _ : ℕ => P) ν := by
    have hm (n : ℕ) : Measurable
        fun ω : ℕ → E => ∑ i ∈ range n, s n * refreshWeight a (1 / 2) i * f (ω i) :=
      Finset.measurable_fun_sum _ fun i _ => (hf.comp (measurable_pi_apply i)).const_mul _
    refine ⟨fun n => (hm n).aemeasurable, hZ.aemeasurable, ?_⟩
    have h1 (n : ℕ) : (Measure.infinitePi fun _ : ℕ => P).map
        (fun ω => ∑ i ∈ range n, s n * refreshWeight a (1 / 2) i * f (ω i)) =
          (Measure.pi fun _ : Fin n => P).map fun x => ∑ i, ζ n i (x i) := by
      have h0 : Measurable fun x : Fin n → E => ∑ i, ζ n i (x i) :=
        Finset.measurable_fun_sum _ fun i _ => (hζm n i).comp (measurable_pi_apply i)
      rw [← map_samplePrefix P n, Measure.map_map h0 (measurable_samplePrefix n)]
      congr 1
      funext ω
      rw [Finset.sum_range]
      rfl
    have h2 : (ν.map Z).toProbabilityMeasure =
        (gaussianReal 0 (Var[f; P] / 4).toNNReal).toProbabilityMeasure :=
      Subtype.ext hZ.map_eq
    rw [h2]
    refine hrow.congr fun n => Subtype.ext ?_
    exact (h1 n).symm
  have hconst : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) (_ : ℕ → E) => s n * y₀) atTop fun _ => (0 : ℝ) := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => aestronglyMeasurable_const)
      (ae_of_all _ fun ω => ?_)
    simpa using hslim.mul_const y₀
  have hfin := hmain.add_of_tendstoInMeasure_const hconst fun n => aemeasurable_const
  simp only [add_zero] at hfin
  convert hfin using 2 with n
  funext ω
  have h1 : ∑ i ∈ range n, s n * refreshWeight a (1 / 2) i * f (ω i) =
      s n * ∑ i ∈ range n, refreshWeight a (1 / 2) i * f (ω i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [Pi.add_apply, h1, refreshPath]
  simp only [hs]
  ring

end Critical

section Escape

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

 
theorem tendsto_measureReal_le_of_tendsto_atTop [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (h : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop atTop) (R : ℝ) :
    Tendsto (fun n => μ.real {ω | X n ω ≤ R}) atTop (𝓝 0) := by
  have h1 := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ) atTop
    (A := ∅) (As := fun n => {ω | X n ω ≤ R}) MeasurableSet.empty
    (fun n => measurableSet_le (hX n) measurable_const) (by
      filter_upwards [h] with ω hω
      filter_upwards [hω.eventually_gt_atTop R] with n hn
      simpa using hn)
  rw [measure_empty] at h1
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  rwa [ENNReal.toReal_zero] at h2



theorem tendsto_measureReal_abs_le_of_gaussian [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (hX : TendstoInDistribution X atTop (fun x : ℝ => x) (fun _ => μ) (gaussianReal 0 v))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => μ.real {ω | |X n ω| ≤ ε n}) atTop (𝓝 0) := by
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  have hball : Tendsto (gaussianReal 0 v ∘ fun r : ℝ => Metric.closedBall (0 : ℝ) r) (𝓝[>] 0)
      (𝓝 0) := by
    have h1 := tendsto_measure_biInter_gt (μ := gaussianReal 0 v) (a := (0 : ℝ))
      (s := fun r : ℝ => Metric.closedBall (0 : ℝ) r)
      (fun r _ => measurableSet_closedBall.nullMeasurableSet)
      (fun i j _ hij => Metric.closedBall_subset_closedBall hij) ⟨1, one_pos, measure_ne_top _ _⟩
    have h2 : ⋂ r > (0 : ℝ), Metric.closedBall (0 : ℝ) r = {0} := by
      rw [Metric.biInter_gt_closedBall, Metric.closedBall_zero]
    rwa [h2, measure_singleton] at h1
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hδ' : (0 : ℝ≥0∞) < ENNReal.ofReal δ := ENNReal.ofReal_pos.2 hδ
  obtain ⟨r, hr, hr0⟩ := ((hball.eventually_lt_const hδ').and self_mem_nhdsWithin).exists
  have hr0 : 0 < r := hr0
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hX.tendsto
    (Metric.isClosed_closedBall (x := (0 : ℝ)) (ε := r))
  simp only [Measure.coe_toProbabilityMeasure, Measure.map_id'] at hlim
  have hev := eventually_lt_of_limsup_lt (hlim.trans_lt hr)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hev.and (hε.eventually_le_const hr0))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg, measureReal_def]
  rw [Measure.map_apply_of_aemeasurable (hX.forall_aemeasurable n) measurableSet_closedBall] at h1
  refine (ENNReal.toReal_lt_of_lt_ofReal (lt_of_le_of_lt (measure_mono fun ω hω => ?_) h1))
  have h3 : |X n ω| ≤ ε n := hω
  rw [Set.mem_preimage, Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact h3.trans h2

end Escape

section Refresh

open PersistentSmoother

universe u

variable {E : Type u} [Fintype E] [DecidableEq E] {c a : ℝ}

 
theorem sum_mul_state_refresh (h0 : 0 ≤ c) (h1 : c ≤ 1) (ha : 0 < a) (q₀ p : openSimplex E)
    (u : E → ℝ) (n : ℕ) (ω : ℕ → E) :
    ∑ x, u x * (((refresh (E := E) c h0 h1).state ha q₀ n (samplePrefix n ω) :
        EuclideanSpace ℝ E) x - (p : EuclideanSpace ℝ E) x) =
      refreshPath a c (∑ x, u x * ((q₀ : EuclideanSpace ℝ E) x - (p : EuclideanSpace ℝ E) x))
        (fun y => u y - ∑ x, u x * (p : EuclideanSpace ℝ E) x) n ω := by
  induction n with
  | zero =>
    rw [refreshPath_zero]
    rfl
  | succ n ih =>
    rw [refreshPath_succ ha h1, ← ih, samplePrefix_succ, state_snoc, step_refresh]
    set q := (refresh (E := E) c h0 h1).state ha q₀ n (samplePrefix n ω)
    set t := c / (a + n + 1)
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.single_apply]
    have h2 : ∑ x, u x * (if x = ω n then (1 : ℝ) else 0) = u (ω n) := by simp
    rw [← h2, mul_sub, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring

variable [MeasurableSpace E] [MeasurableSingletonClass E]

omit [DecidableEq E] in
theorem integral_vecLaw (p : openSimplex E) (u : E → ℝ) :
    ∫ y, u y ∂(vecLaw (p : EuclideanSpace ℝ E)) = ∑ x, u x * (p : EuclideanSpace ℝ E) x := by
  rw [integral_eq_sum_massVec, massVec_vecLaw fun j => (p.2.1 j).le]
  exact sum_congr rfl fun x _ => by rw [smul_eq_mul, mul_comm]

omit [DecidableEq E] in
theorem variance_vecLaw (p : openSimplex E) (u : E → ℝ) :
    Var[u; vecLaw (p : EuclideanSpace ℝ E)] =
      ∑ x, (p : EuclideanSpace ℝ E) x * (u x - ∑ y, u y * (p : EuclideanSpace ℝ E) y) ^ 2 := by
  rw [variance_eq_integral (measurable_of_countable u).aemeasurable, integral_vecLaw,
    integral_vecLaw]
  exact sum_congr rfl fun x _ => mul_comm _ _

 
theorem variance_vecLaw_eq_quadratic (p : openSimplex E) (u : E → ℝ) :
    Var[u; vecLaw (p : EuclideanSpace ℝ E)] =
      star u ⬝ᵥ (CovarianceOrder.probabilityCovariance (p : EuclideanSpace ℝ E) *ᵥ u) := by
  rw [variance_vecLaw, CovarianceOrder.probabilityCovariance_quadratic _ _ p.2.2]
  simp only [mul_comm (u _)]

omit [DecidableEq E] in
 
theorem variance_vecLaw_pos (p : openSimplex E) {u : E → ℝ} (hu : ∃ x y, u x ≠ u y) :
    0 < Var[u; vecLaw (p : EuclideanSpace ℝ E)] := by
  rw [variance_vecLaw]
  set m := ∑ y, u y * (p : EuclideanSpace ℝ E) y
  obtain ⟨x, hx⟩ : ∃ x, u x ≠ m := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x, y, hxy⟩ := hu
    exact hxy ((hcon x).trans (hcon y).symm)
  exact sum_pos' (fun j _ => mul_nonneg (p.2.1 j).le (sq_nonneg _))
    ⟨x, mem_univ x, mul_pos (p.2.1 x) (pow_two_pos_of_ne_zero (sub_ne_zero.2 hx))⟩

omit [DecidableEq E] in
 
theorem centred_contrast (p : openSimplex E) (u : E → ℝ) :
    ∃ B, (∀ y, |u y - ∑ x, u x * (p : EuclideanSpace ℝ E) x| ≤ B) ∧
      ∫ y, (u y - ∑ x, u x * (p : EuclideanSpace ℝ E) x) ∂(vecLaw (p : EuclideanSpace ℝ E)) = 0 ∧
      Var[fun y => u y - ∑ x, u x * (p : EuclideanSpace ℝ E) x; vecLaw (p : EuclideanSpace ℝ E)] =
        Var[u; vecLaw (p : EuclideanSpace ℝ E)] := by
  refine ⟨∑ y, |u y - ∑ x, u x * (p : EuclideanSpace ℝ E) x|, fun y =>
    single_le_sum (f := fun y => |u y - ∑ x, u x * (p : EuclideanSpace ℝ E) x|)
      (fun _ _ => abs_nonneg _) (mem_univ y), ?_,
    variance_sub_const (measurable_of_countable u).aestronglyMeasurable _⟩
  rw [integral_sub (Integrable.of_finite) (integrable_const _), integral_vecLaw, integral_const,
    probReal_univ, one_smul, sub_self]



theorem refresh_critical_limit (h0 : (0 : ℝ) ≤ 1 / 2) (h1 : (1 / 2 : ℝ) ≤ 1) (ha : 0 < a)
    (q₀ p : openSimplex E) (u : E → ℝ) {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (Var[u; vecLaw (p : EuclideanSpace ℝ E)] / 4).toNNReal) ν) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n / Real.log n) *
        ∑ x, u x * (((refresh (E := E) (1 / 2) h0 h1).state ha q₀ n (samplePrefix n ω) :
          EuclideanSpace ℝ E) x - (p : EuclideanSpace ℝ E) x))
      atTop Z (fun _ => Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)) ν := by
  obtain ⟨B, hB, hmean, hvar⟩ := centred_contrast p u
  rw [← hvar] at hZ
  have h2 := refreshPath_critical ha (measurable_of_countable _) hB hmean hZ
    (∑ x, u x * ((q₀ : EuclideanSpace ℝ E) x - (p : EuclideanSpace ℝ E) x))
  simpa only [sum_mul_state_refresh] using h2




theorem refresh_subcritical_limit (h0 : 0 ≤ c) (h1 : c ≤ 1) (hc0 : 0 < c) (hc : c < 1 / 2)
    (ha : 0 < a) (q₀ p : openSimplex E) {u : E → ℝ} (hu : ∃ x y, u x ≠ u y) :
    ∃ S : (ℕ → E) → ℝ,
      (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
        Tendsto (fun n => (∑ x, u x * (((refresh (E := E) c h0 h1).state ha q₀ n
          (samplePrefix n ω) : EuclideanSpace ℝ E) x - (p : EuclideanSpace ℝ E) x)) /
            decay a c n) atTop (𝓝 (S ω))) ∧
      (∀ z, (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))
        {ω | S ω = z} = 0) ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
        Tendsto (fun n : ℕ => √n * |∑ x, u x * (((refresh (E := E) c h0 h1).state ha q₀ n
          (samplePrefix n ω) : EuclideanSpace ℝ E) x - (p : EuclideanSpace ℝ E) x)|)
          atTop atTop := by
  obtain ⟨x, -⟩ := id hu
  have : Nonempty E := ⟨x⟩
  obtain ⟨B, hB, hmean, hvar⟩ := centred_contrast p u
  have hv := variance_vecLaw_pos p hu
  rw [← hvar] at hv
  have h2 := refreshPath_subcritical ha hc0 hc (measurable_of_countable _) hB hmean hv
    (∑ x, u x * ((q₀ : EuclideanSpace ℝ E) x - (p : EuclideanSpace ℝ E) x))
  simpa only [sum_mul_state_refresh] using h2





theorem refresh_contrast_escape (h0 : 0 ≤ c) (h1 : c ≤ 1) (hc0 : 0 < c) (hc : c ≤ 1 / 2)
    (ha : 0 < a) (q₀ p : openSimplex E) {u : E → ℝ} (hu : ∃ x y, u x ≠ u y) (R : ℝ) :
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
      {ω | √n * |∑ x, u x * (((refresh (E := E) c h0 h1).state ha q₀ n (samplePrefix n ω) :
        EuclideanSpace ℝ E) x - (p : EuclideanSpace ℝ E) x)| ≤ R}) atTop (𝓝 0) := by
  rcases hc.lt_or_eq with hlt | rfl
  · obtain ⟨S, -, -, hdiv⟩ := refresh_subcritical_limit h0 h1 hc0 hlt ha q₀ p hu
    refine tendsto_measureReal_le_of_tendsto_atTop (fun n => ?_) hdiv R
    have h2 : Measurable fun x : Fin n → E => √(n : ℝ) *
        |∑ y, u y * (((refresh (E := E) c h0 h1).state ha q₀ n x : EuclideanSpace ℝ E) y -
          (p : EuclideanSpace ℝ E) y)| := measurable_of_countable _
    exact h2.comp (measurable_samplePrefix n)
  · have hv : (Var[u; vecLaw (p : EuclideanSpace ℝ E)] / 4).toNNReal ≠ 0 :=
      (Real.toNNReal_pos.2 (div_pos (variance_vecLaw_pos p hu) (by norm_num))).ne'
    have hlim := refresh_critical_limit h0 h1 ha q₀ p u
      (HasLaw.id (μ := gaussianReal 0 (Var[u; vecLaw (p : EuclideanSpace ℝ E)] / 4).toNNReal))
    have hlog : Tendsto (fun n : ℕ => √(Real.log n)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h2 := tendsto_measureReal_abs_le_of_gaussian hv hlim
      (tendsto_const_nhds (x := R).div_atTop hlog)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun n => measureReal_nonneg) fun n => measureReal_mono fun ω hω => ?_
    rw [Set.mem_ofPred_eq] at hω ⊢
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_div n.cast_nonneg, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hω (Real.sqrt_nonneg _)




theorem refresh_state_escape [Nontrivial E] (h0 : 0 ≤ c) (h1 : c ≤ 1) (hc0 : 0 < c)
    (hc : c ≤ 1 / 2) (ha : 0 < a) (q₀ p : openSimplex E) (r : ℝ) :
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
      {ω | √n * ‖((refresh (E := E) c h0 h1).state ha q₀ n (samplePrefix n ω) :
        EuclideanSpace ℝ E) - p‖ ≤ r}) atTop (𝓝 0) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne E
  set u : E → ℝ := Pi.single i 1 with hu
  have hne : ∃ x y, u x ≠ u y := ⟨i, j, by simp [hu, hij.symm]⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (refresh_contrast_escape h0 h1 hc0 hc ha q₀ p hne r)
    (fun n => measureReal_nonneg) fun n => measureReal_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq] at hω ⊢
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) hω
  set v := ((refresh (E := E) c h0 h1).state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) -
    (p : EuclideanSpace ℝ E)
  have h2 : ∑ x, u x * (((refresh (E := E) c h0 h1).state ha q₀ n (samplePrefix n ω) :
      EuclideanSpace ℝ E) x - (p : EuclideanSpace ℝ E) x) = v i := by
    simp [hu, Pi.single_apply, v]
  rw [h2, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le v i

end Refresh

end CovarianceLoss.SpectralCollapse

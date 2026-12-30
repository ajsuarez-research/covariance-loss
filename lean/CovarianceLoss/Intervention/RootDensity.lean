import CovarianceLoss.Intervention.DensityContinuation
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal














namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath
open scoped ENNReal Topology

universe u

section Real

 
theorem sqrt_add_le_tangent {g t : ℝ} (hg : 0 < g) (h : 0 ≤ g + t) :
    √(g + t) ≤ √g + t / (2 * √g) := by
  have hu := Real.sqrt_pos.2 hg
  have h1 := Real.sq_sqrt hg.le
  have h2 := Real.sq_sqrt h
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (√(g + t) - √g)]

 
theorem sqrt_add_le_tangent_sub {g t : ℝ} (hg : 0 < g) (ht : 0 ≤ t) :
    √(g + t) ≤ √g + t / (2 * √g) - t ^ 2 / (8 * √g * (g + t)) := by
  have hgt : 0 < g + t := by linarith
  have hu := Real.sqrt_pos.2 hg
  have hv := Real.sqrt_pos.2 hgt
  have h1 := Real.sq_sqrt hg.le
  have h2 := Real.sq_sqrt hgt.le
  have huv : √g ≤ √(g + t) := Real.sqrt_le_sqrt (by linarith)
  have h3 : t = (√(g + t) - √g) * (√(g + t) + √g) := by linear_combination h1 - h2
  have h4 : √g + t / (2 * √g) - t ^ 2 / (8 * √g * (g + t)) - √(g + t) =
      (√(g + t) - √g) ^ 2 * (4 * √(g + t) ^ 2 - (√(g + t) + √g) ^ 2) /
        (8 * √g * √(g + t) ^ 2) := by
    have h5 : t ^ 2 / (8 * √g * (g + t)) =
        ((√(g + t) - √g) * (√(g + t) + √g)) ^ 2 / (8 * √g * √(g + t) ^ 2) := by rw [← h3, h2]
    have h6 : t / (2 * √g) = (√(g + t) - √g) * (√(g + t) + √g) / (2 * √g) := by rw [← h3]
    rw [h5, h6]
    field_simp
    ring
  have h5 : 0 ≤ 4 * √(g + t) ^ 2 - (√(g + t) + √g) ^ 2 := by nlinarith
  have h6 : 0 ≤ (√(g + t) - √g) ^ 2 * (4 * √(g + t) ^ 2 - (√(g + t) + √g) ^ 2) /
      (8 * √g * √(g + t) ^ 2) := by positivity
  linarith



theorem le_drop {g q r K : ℝ} (hg : 0 < g) (hq : 0 < q) (hr : 0 < r) (hK : 1 ≤ K)
    (hqK : 2 * K * q ≤ 1) (hgq : g ≤ q⁻¹) :
    (r ^ 2 * q + r)⁻¹ / (32 * K) * (√g - g / √K) ≤
      g * q * ((r⁻¹ * (q⁻¹ - g)) ^ 2 / (8 * √g * (g + r⁻¹ * (q⁻¹ - g)))) := by
  have hK0 : 0 < K := by linarith
  have ht : 0 ≤ r⁻¹ * (q⁻¹ - g) := mul_nonneg (by positivity) (by linarith)
  set t := r⁻¹ * (q⁻¹ - g) with ht'
  have hu := Real.sqrt_pos.2 hg
  have hgs := Real.sq_sqrt hg.le
  have hθ : 0 < (r ^ 2 * q + r)⁻¹ / (32 * K) := by positivity
  rcases le_or_gt g K with h | h
  · have h1 : q * r * t = 1 - g * q := by
      rw [ht']
      field_simp
    have h2 : 1 ≤ 2 * (q * r * t) := by
      rw [h1]
      nlinarith
    have ht0 : 0 < t := by
      by_contra h0
      have h3 : t = 0 := le_antisymm (not_lt.1 h0) ht
      rw [h3] at h2
      norm_num at h2
    have h3 : (r ^ 2 * q + r)⁻¹ / (32 * K) ≤ q * t ^ 2 / (8 * (g + t)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), inv_mul_le_iff₀ (by positivity)]
      have h4 : (1 : ℝ) ≤ (2 * (q * r * t)) ^ 2 := one_le_pow₀ h2
      have h5 : (r ^ 2 * q + r) * (q * t ^ 2 * (32 * K)) =
          8 * (K * (2 * (q * r * t)) ^ 2 + 2 * K * t * (2 * (q * r * t))) := by ring
      rw [h5]
      have h6 : K * 1 ≤ K * (2 * (q * r * t)) ^ 2 := mul_le_mul_of_nonneg_left h4 hK0.le
      have h7 : 2 * K * t * 1 ≤ 2 * K * t * (2 * (q * r * t)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      nlinarith
    have h4 : g * q * (t ^ 2 / (8 * √g * (g + t))) = q * t ^ 2 / (8 * (g + t)) * √g := by
      nth_rewrite 1 [← hgs]
      field_simp
    rw [h4]
    refine mul_le_mul h3 (sub_le_self _ (by positivity)) ?_ (by positivity)
    rw [sub_nonneg, div_le_iff₀ (Real.sqrt_pos.2 hK0)]
    nth_rewrite 1 [← hgs]
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) hu.le
  · refine (mul_nonpos_of_nonneg_of_nonpos hθ.le ?_).trans (by positivity)
    rw [sub_nonpos, le_div_iff₀ (Real.sqrt_pos.2 hK0)]
    nth_rewrite 2 [← hgs]
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h.le) hu.le



theorem summable_of_summable_add {s : ℝ} (hs : 0 < s) {q : ℕ → ℝ} (hq : ∀ i, 0 < q i)
    (hq' : Antitone q)
    (h : Summable fun i : ℕ => ((s + i + 1) ^ 2 * q i + (s + i + 1))⁻¹) :
    Summable fun i : ℕ => ((s + i + 1) ^ 2 * q i)⁻¹ := by
  set θ : ℕ → ℝ := fun i => ((s + i + 1) ^ 2 * q i + (s + i + 1))⁻¹ with hθ
  have hp (i : ℕ) : (0 : ℝ) < s + i + 1 := by positivity
  have h1 : Tendsto (fun n : ℕ => ∑ i ∈ range (2 * n), θ i - ∑ i ∈ range n, θ i) atTop (𝓝 0) := by
    have h2 := (h.hasSum.tendsto_sum_nat.comp
      (tendsto_id.const_mul_atTop' (r := 2) (by norm_num))).sub h.hasSum.tendsto_sum_nat
    rwa [sub_self] at h2
  have h2 : ∀ᶠ n : ℕ in atTop, 1 ≤ (s + n + 1) * q n := by
    filter_upwards [h1.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 12),
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (s + 1)] with n hn hn'
    by_contra h0
    rw [not_le] at h0
    have hR := hp n
    have h3 : ∀ i ∈ Finset.Ico n (2 * n), (6 * (s + n + 1))⁻¹ ≤ θ i := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      have h4 : (i : ℝ) + 1 ≤ 2 * n := by exact_mod_cast hi.2
      have h5 := hq i
      have h6 := hq' hi.1
      refine inv_anti₀ (by positivity) ?_
      have h7 : s + i + 1 ≤ 2 * (s + n + 1) := by linarith
      have h8 : (s + i + 1) ^ 2 ≤ (2 * (s + n + 1)) ^ 2 := pow_le_pow_left₀ (hp i).le h7 2
      have h9 : (s + i + 1) ^ 2 * q i ≤ (2 * (s + n + 1)) ^ 2 * q n :=
        mul_le_mul h8 h6 h5.le (by positivity)
      nlinarith
    have h4 := card_nsmul_le_sum _ _ _ h3
    rw [Finset.sum_Ico_eq_sub _ (by lia : n ≤ 2 * n), Nat.card_Ico, nsmul_eq_mul,
      show 2 * n - n = n by lia] at h4
    have h5 : (1 : ℝ) / 12 ≤ n * (6 * (s + n + 1))⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    linarith
  refine Summable.of_norm_bounded_eventually_nat (h.mul_left 2) ?_
  filter_upwards [h2] with i hi
  have h3 := hp i
  have h4 := hq i
  rw [Real.norm_of_nonneg (by positivity), hθ, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith



theorem tendsto_zero_of_drop {u θ : ℕ → ℝ} {m : ℝ} (hu : ∀ k, 0 ≤ u k) (hu' : Antitone u)
    (hθ : ∀ k, 0 ≤ θ k) (hs : ¬ Summable θ) (h : ∀ K : ℝ, 1 ≤ K → ∀ᶠ k in atTop,
      θ k / (32 * K) * (u k - m / √K) ≤ u k - u (k + 1)) :
    Tendsto u atTop (𝓝 0) := by
  have hb : BddBelow (Set.range u) := ⟨0, by rintro _ ⟨k, rfl⟩; exact hu k⟩
  have hl := tendsto_atTop_ciInf hu' hb
  set l := ⨅ k, u k with hl'
  have hl0 : 0 ≤ l := le_ciInf hu
  rcases hl0.eq_or_lt with h0 | h0
  · rwa [← h0] at hl
  refine absurd ?_ hs
  obtain ⟨K, hK1, hK⟩ : ∃ K : ℝ, 1 ≤ K ∧ m / √K ≤ l / 2 := by
    refine ⟨max 1 ((2 * m / l) ^ 2), le_max_left _ _, ?_⟩
    have h1 : 0 < √(max 1 ((2 * m / l) ^ 2)) :=
      Real.sqrt_pos.2 (lt_of_lt_of_le one_pos (le_max_left _ _))
    rw [div_le_iff₀ h1]
    have h2 : 2 * m / l ≤ √(max 1 ((2 * m / l) ^ 2)) :=
      (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans
        (Real.sqrt_le_sqrt (le_max_right _ _)))
    rw [div_le_iff₀ h0] at h2
    linarith
  have hK0 : 0 < K := by linarith
  have h1 : Summable fun k => u k - u (k + 1) := by
    refine summable_of_sum_range_le (c := u 0) (fun k => sub_nonneg.2 (hu' k.le_succ)) fun n => ?_
    rw [Finset.sum_range_sub']
    linarith [hu n]
  refine Summable.of_norm_bounded_eventually_nat (h1.mul_left (64 * K / l)) ?_
  filter_upwards [h K hK1] with k hk
  have h2 : l ≤ u k := ciInf_le hb k
  rw [Real.norm_of_nonneg (hθ k), div_mul_eq_mul_div, le_div_iff₀ h0]
  have h3 : θ k / (32 * K) * (l / 2) ≤ θ k / (32 * K) * (u k - m / √K) :=
    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (hθ k) (by positivity))
  have h4 := h3.trans hk
  rw [div_mul_div_comm, div_le_iff₀ (by positivity)] at h4
  linarith

end Real

namespace RefiningPartition

variable {E : Type u} [MeasurableSpace E] {J : Type*} [Countable J] [MeasurableSpace J]
  [MeasurableSingletonClass J] {Q₀ : Measure E} [IsProbabilityMeasure Q₀]
  (𝒜 : RefiningPartition Q₀ J) {a : ℝ}

omit [IsProbabilityMeasure Q₀] in
theorem cell_subset {i m : ℕ} (him : i ≤ m) (y : E) : 𝒜.cell m y ⊆ 𝒜.cell i y :=
  fun _ hz => 𝒜.refines him hz

theorem antitone_cell_real (y : E) : Antitone fun i => Q₀.real (𝒜.cell i y) :=
  fun _ _ him => measureReal_mono (𝒜.cell_subset him y)



theorem tendsto_cell_real (ha : 0 < a) {y : E}
    (hS : ¬ Summable fun i : ℕ => ((a + i + 1) ^ 2 * Q₀.real (𝒜.cell i y))⁻¹) :
    Tendsto (fun i => Q₀.real (𝒜.cell i y)) atTop (𝓝 0) := by
  have hb : BddBelow (Set.range fun i => Q₀.real (𝒜.cell i y)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact measureReal_nonneg⟩
  have hl := tendsto_atTop_ciInf (𝒜.antitone_cell_real y) hb
  set l := ⨅ i, Q₀.real (𝒜.cell i y) with hl'
  have hl0 : 0 ≤ l := le_ciInf fun _ => measureReal_nonneg
  rcases hl0.eq_or_lt with h0 | h0
  · rwa [← h0] at hl
  refine absurd ?_ hS
  have h1 : Summable fun i : ℕ => ((a + i + 1) ^ 2)⁻¹ := by
    refine summable_of_sum_range_le (c := a⁻¹) (fun i => by positivity) fun n => ?_
    exact (sum_inv_sq_le ha n).trans (sub_le_self _ (by positivity))
  refine (h1.mul_right l⁻¹).of_nonneg_of_le (fun i => by positivity) fun i => ?_
  rw [mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ h0 (ciInf_le hb i)) (by positivity)



theorem integral_sqrt_innovation_le (ha : 0 < a) (n k : ℕ) (y : E)
    (z : History (Fin n → E) E k) :
    ∫ e, √(𝒜.density a (n + k) (Fin.append z.1 z.2) y + 𝒜.innovation a n k y (z, e))
        ∂((𝒜.rule ha).future n k z) ≤
      √(𝒜.density a (n + k) (Fin.append z.1 z.2) y) -
        𝒜.density a (n + k) (Fin.append z.1 z.2) y * Q₀.real (𝒜.cell (n + k) y) *
          (((a + (n + k : ℕ) + 1)⁻¹ * ((Q₀.real (𝒜.cell (n + k) y))⁻¹ -
            𝒜.density a (n + k) (Fin.append z.1 z.2) y)) ^ 2 /
              (8 * √(𝒜.density a (n + k) (Fin.append z.1 z.2) y) *
                (𝒜.density a (n + k) (Fin.append z.1 z.2) y + (a + (n + k : ℕ) + 1)⁻¹ *
                  ((Q₀.real (𝒜.cell (n + k) y))⁻¹ -
                    𝒜.density a (n + k) (Fin.append z.1 z.2) y)))) := by
  set g := 𝒜.density a (n + k) (Fin.append z.1 z.2) y with hg
  set q := Q₀.real (𝒜.cell (n + k) y) with hq
  set r : ℝ := a + (n + k : ℕ) + 1 with hr
  set t := r⁻¹ * (q⁻¹ - g) with ht
  set μ := (𝒜.rule ha).future n k z with hμ
  have hg0 : 0 < g := 𝒜.density_pos ha _ _ _
  have hgq : g ≤ q⁻¹ := 𝒜.density_le ha le_rfl _ y
  have hr1 : 1 ≤ r := by
    have h1 : (0 : ℝ) ≤ (n + k : ℕ) := Nat.cast_nonneg _
    rw [hr]
    linarith
  have hr0 : 0 < r := by linarith
  have ht0 : 0 ≤ t := mul_nonneg (by positivity) (by linarith)
  have hm : Measurable fun e => 𝒜.innovation a n k y (z, e) :=
    (𝒜.measurable_innovation (a := a) n k y).comp measurable_prodMk_left
  have hA : MeasurableSet (𝒜.cell (n + k) y) := (𝒜.charges (n + k)).measurableSet_cell _
  set d := t ^ 2 / (8 * √g * (g + t)) with hd
  have hi : Integrable (fun e => 𝒜.innovation a n k y (z, e)) μ :=
    Integrable.of_bound hm.aestronglyMeasurable _ (ae_of_all _ fun e => by
      rw [Real.norm_eq_abs]
      exact 𝒜.abs_innovation_le ha n k y (z, e))
  have h1 (e : E) : √(g + 𝒜.innovation a n k y (z, e)) ≤
      √g + 𝒜.innovation a n k y (z, e) / (2 * √g) -
        (𝒜.cell (n + k) y).indicator (fun _ => d) e := by
    by_cases he : e ∈ 𝒜.cell (n + k) y
    · have h2 : 𝒜.innovation a n k y (z, e) = t := by
        have h3 : 𝒜.index (n + k) y = 𝒜.index (n + k) e :=
          (show 𝒜.index (n + k) e = 𝒜.index (n + k) y from he).symm
        rw [innovation, cellDensity_of_eq h3, ← h3]
        rfl
      rw [Set.indicator_of_mem he, h2]
      exact sqrt_add_le_tangent_sub hg0 ht0
    · have h2 : 𝒜.innovation a n k y (z, e) = -(r⁻¹ * g) := by
        have h3 : 𝒜.index (n + k) y ≠ 𝒜.index (n + k) e := fun h => he h.symm
        rw [innovation, cellDensity_of_ne h3, zero_sub, mul_neg]
      rw [Set.indicator_of_notMem he, sub_zero, h2]
      refine sqrt_add_le_tangent hg0 ?_
      have h3 : r⁻¹ * g ≤ 1 * g := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hr1) hg0.le
      linarith
  have h2 : Integrable (fun e => √g + 𝒜.innovation a n k y (z, e) / (2 * √g)) μ :=
    (integrable_const _).add (hi.div_const _)
  have h3 : Integrable (fun e => (𝒜.cell (n + k) y).indicator (fun _ => d) e) μ :=
    (integrable_const d).indicator hA
  have h4 : Integrable (fun e => √g + 𝒜.innovation a n k y (z, e) / (2 * √g) -
      (𝒜.cell (n + k) y).indicator (fun _ => d) e) μ := h2.sub h3
  refine (integral_mono_of_nonneg (ae_of_all _ fun e => Real.sqrt_nonneg _) h4
    (ae_of_all _ h1)).trans_eq ?_
  rw [integral_sub h2 h3, integral_add (integrable_const _) (hi.div_const _), integral_div,
    𝒜.integral_innovation ha,
    integral_const, probReal_univ, one_smul, zero_div, add_zero, integral_indicator_const _ hA,
    smul_eq_mul]
  congr 2
  exact 𝒜.opinion_real_cell ha le_rfl (Fin.append z.1 z.2) y

section Mean

variable [StandardBorelSpace E] [Nonempty E]

omit [StandardBorelSpace E] [Nonempty E] in
theorem integrable_sqrt_pathDensity (ha : 0 < a) (n : ℕ) (x : Fin n → E) (k : ℕ) (y : E)
    (μ : Measure (ℕ → E)) [IsFiniteMeasure μ] :
    Integrable (fun ω => √(𝒜.pathDensity a n x k ω y)) μ := by
  have hm : Measurable fun ω => 𝒜.pathDensity a n x k ω y :=
    (𝒜.measurable_pathDensity (a := a) n x k).comp
      (g := fun q : (ℕ → E) × E => 𝒜.pathDensity a n x k q.1 q.2)
      (f := fun ω : ℕ → E => (ω, y)) (measurable_id.prodMk measurable_const)
  refine Integrable.of_bound hm.sqrt.aestronglyMeasurable (√(Q₀.real (𝒜.cell (n + k) y))⁻¹)
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (𝒜.density_le ha le_rfl _ y)

 
theorem integral_sqrt_pathDensity_succ (ha : 0 < a) (n : ℕ) (x : Fin n → E) (k : ℕ) (y : E) :
    ∫ ω, √(𝒜.pathDensity a n x (k + 1) ω y) ∂(continuation ((𝒜.rule ha).future n) x) =
      ∫ ω, ∫ e, √(𝒜.density a (n + k) (Fin.append (withStart x k ω).1 (withStart x k ω).2) y +
        𝒜.innovation a n k y (withStart x k ω, e))
          ∂((𝒜.rule ha).future n k (withStart x k ω))
            ∂(continuation ((𝒜.rule ha).future n) x) := by
  set c := (Q₀.real (𝒜.cell (n + k) y))⁻¹ with hc
  set r : ℝ := (a + (n + k : ℕ) + 1)⁻¹ with hr
  have hd : Measurable fun p : History (Fin n → E) E k × E =>
      𝒜.density a (n + k) (Fin.append p.1.1 p.1.2) y :=
    (𝒜.measurable_density (a := a) (n + k)).comp
      (g := fun q : (Fin (n + k) → E) × E => 𝒜.density a (n + k) q.1 q.2)
      (f := fun p : History (Fin n → E) E k × E => (Fin.append p.1.1 p.1.2, y))
      (((measurable_fin_append n k).comp measurable_fst).prodMk measurable_const)
  have hm : Measurable fun p : History (Fin n → E) E k × E =>
      √(𝒜.density a (n + k) (Fin.append p.1.1 p.1.2) y + 𝒜.innovation a n k y p) :=
    (hd.add (𝒜.measurable_innovation n k y)).sqrt
  have hC (p : History (Fin n → E) E k × E) :
      |√(𝒜.density a (n + k) (Fin.append p.1.1 p.1.2) y + 𝒜.innovation a n k y p)| ≤
        √(c + r * c) := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (add_le_add (𝒜.density_le ha le_rfl _ y)
      ((le_abs_self _).trans (𝒜.abs_innovation_le ha n k y p)))
  have h1 := condExp_continuation (𝒜.rule ha) n x k hm hC
  have h2 := integral_condExp ((futureFiltration E x).le k)
    (μ := continuation ((𝒜.rule ha).future n) x)
    (f := fun ω => √(𝒜.density a (n + k) (Fin.append (withStart x k ω).1 (withStart x k ω).2) y +
      𝒜.innovation a n k y (withStart x k ω, ω k)))
  rw [integral_congr_ae h1] at h2
  rw [h2]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have h3 := 𝒜.pathDensity_step ha n x k ω y
  have h4 : 𝒜.density a (n + k) (Fin.append (withStart x k ω).1 (withStart x k ω).2) y =
      𝒜.pathDensity a n x k ω y := rfl
  change √(𝒜.pathDensity a n x (k + 1) ω y) = √(_ + _)
  rw [h4, ← h3, add_sub_cancel]

 
theorem integral_sqrt_pathDensity_drop (ha : 0 < a) (n : ℕ) (x : Fin n → E) (k : ℕ) (y : E)
    {K : ℝ} (hK : 1 ≤ K) (hqK : 2 * K * Q₀.real (𝒜.cell (n + k) y) ≤ 1) :
    ((a + (n + k : ℕ) + 1) ^ 2 * Q₀.real (𝒜.cell (n + k) y) + (a + (n + k : ℕ) + 1))⁻¹ / (32 * K) *
        (∫ ω, √(𝒜.pathDensity a n x k ω y) ∂(continuation ((𝒜.rule ha).future n) x) -
          𝒜.density a n x y / √K) ≤
      ∫ ω, √(𝒜.pathDensity a n x k ω y) ∂(continuation ((𝒜.rule ha).future n) x) -
        ∫ ω, √(𝒜.pathDensity a n x (k + 1) ω y) ∂(continuation ((𝒜.rule ha).future n) x) := by
  set μ := continuation ((𝒜.rule ha).future n) x
  set θ : ℝ := ((a + (n + k : ℕ) + 1) ^ 2 * Q₀.real (𝒜.cell (n + k) y) +
    (a + (n + k : ℕ) + 1))⁻¹ / (32 * K) with hθ
  have hi := 𝒜.integrable_sqrt_pathDensity ha n x k y μ
  have hg : Integrable (fun ω => 𝒜.pathDensity a n x k ω y) μ :=
    (𝒜.memLp_pathDensity ha n x k y 1 μ).integrable le_rfl
  have hg' : Integrable (fun ω => 𝒜.pathDensity a n x k ω y / √K) μ := hg.div_const _
  have hs : Integrable (fun ω =>
      θ * (√(𝒜.pathDensity a n x k ω y) - 𝒜.pathDensity a n x k ω y / √K)) μ :=
    (hi.sub hg').const_mul _
  have h1 : ∫ ω, √(𝒜.pathDensity a n x (k + 1) ω y) ∂μ ≤
      ∫ ω, (√(𝒜.pathDensity a n x k ω y) -
        θ * (√(𝒜.pathDensity a n x k ω y) - 𝒜.pathDensity a n x k ω y / √K)) ∂μ := by
    rw [𝒜.integral_sqrt_pathDensity_succ ha]
    refine integral_mono_of_nonneg (ae_of_all _ fun ω => integral_nonneg fun e =>
      Real.sqrt_nonneg _) (hi.sub hs) (ae_of_all _ fun ω => ?_)
    refine (𝒜.integral_sqrt_innovation_le ha n k y (withStart x k ω)).trans ?_
    refine sub_le_sub_left (le_drop (𝒜.density_pos ha _ _ _) (𝒜.cell_real_pos _ y)
      (by positivity) hK hqK (𝒜.density_le ha le_rfl _ y)) _
  rw [integral_sub hi hs, integral_const_mul, integral_sub hi hg', integral_div,
    𝒜.integral_pathDensity ha] at h1
  linarith

 
theorem antitone_integral_sqrt_pathDensity (ha : 0 < a) (n : ℕ) (x : Fin n → E) (y : E) :
    Antitone fun k => ∫ ω, √(𝒜.pathDensity a n x k ω y)
      ∂(continuation ((𝒜.rule ha).future n) x) := by
  refine antitone_nat_of_succ_le fun k => ?_
  rw [𝒜.integral_sqrt_pathDensity_succ ha]
  refine integral_mono_of_nonneg (ae_of_all _ fun ω => integral_nonneg fun e =>
    Real.sqrt_nonneg _) (𝒜.integrable_sqrt_pathDensity ha n x k y _) (ae_of_all _ fun ω => ?_)
  refine (𝒜.integral_sqrt_innovation_le ha n k y (withStart x k ω)).trans (sub_le_self _ ?_)
  have h1 := 𝒜.density_pos ha (n + k) (Fin.append (withStart x k ω).1 (withStart x k ω).2) y
  have h2 := 𝒜.density_le ha le_rfl (Fin.append (withStart x k ω).1 (withStart x k ω).2) y
  have h3 := 𝒜.cell_real_pos (n + k) y
  have h4 : 0 ≤ (a + (n + k : ℕ) + 1)⁻¹ * ((Q₀.real (𝒜.cell (n + k) y))⁻¹ -
      𝒜.density a (n + k) (Fin.append (withStart x k ω).1 (withStart x k ω).2) y) :=
    mul_nonneg (by positivity) (by linarith)
  positivity



theorem tendsto_integral_sqrt_pathDensity (ha : 0 < a) (n : ℕ) (x : Fin n → E) {y : E}
    (hS : ¬ Summable fun i : ℕ => ((a + i + 1) ^ 2 * Q₀.real (𝒜.cell i y))⁻¹) :
    Tendsto (fun k => ∫ ω, √(𝒜.pathDensity a n x k ω y)
      ∂(continuation ((𝒜.rule ha).future n) x)) atTop (𝓝 0) := by
  have h0 : ¬ Summable fun i : ℕ =>
      ((a + i + 1) ^ 2 * Q₀.real (𝒜.cell i y) + (a + i + 1))⁻¹ := fun h =>
    hS (summable_of_summable_add ha (fun i => 𝒜.cell_real_pos i y) (𝒜.antitone_cell_real y) h)
  have h1 : ¬ Summable fun k : ℕ => ((a + (n + k : ℕ) + 1) ^ 2 * Q₀.real (𝒜.cell (n + k) y) +
      (a + (n + k : ℕ) + 1))⁻¹ := fun h => h0 ((summable_nat_add_iff n).1 (h.congr fun k => by
    rw [add_comm k n]))
  refine tendsto_zero_of_drop (m := 𝒜.density a n x y)
    (fun k => integral_nonneg fun ω => Real.sqrt_nonneg _)
    (𝒜.antitone_integral_sqrt_pathDensity ha n x y) (fun k => by positivity) h1 fun K hK => ?_
  have h2 : Tendsto (fun k => 2 * K * Q₀.real (𝒜.cell (n + k) y)) atTop (𝓝 0) := by
    have h3 := ((𝒜.tendsto_cell_real ha hS).comp (tendsto_add_atTop_nat n)).const_mul (2 * K)
    rw [mul_zero] at h3
    exact h3.congr fun k => by rw [Function.comp_apply, add_comm]
  filter_upwards [h2.eventually_le_const one_pos] with k hk
  exact 𝒜.integral_sqrt_pathDensity_drop ha n x k y hK hk

end Mean

end RefiningPartition

end CovarianceLoss.Intervention

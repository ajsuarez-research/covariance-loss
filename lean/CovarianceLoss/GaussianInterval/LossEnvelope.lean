import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
















namespace CovarianceLoss.GaussianInterval

open Set Filter Finset
open scoped Topology

 
noncomputable def refreshGain (u : ℝ) : ℝ := 1 - max (1 - 2 * u) 0 ^ 2

theorem refreshGain_le_one (u : ℝ) : refreshGain u ≤ 1 := by
  have h := sq_nonneg (max (1 - 2 * u) 0)
  rw [refreshGain]
  linarith

theorem refreshGain_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ refreshGain u := by
  have h1 : max (1 - 2 * u) 0 ≤ 1 := max_le (by linarith) zero_le_one
  have h2 : 0 ≤ max (1 - 2 * u) 0 := le_max_right _ _
  rw [refreshGain]
  nlinarith

theorem refreshGain_zero : refreshGain 0 = 0 := by norm_num [refreshGain]

section Root

 
theorem root_strictMono {t t' : ℝ} (ht : 1 ≤ t) (h : t < t') :
    2 * t + (t ^ 2)⁻¹ < 2 * t' + (t' ^ 2)⁻¹ := by
  have h0 : 0 < t := by linarith
  have h1 : 0 < t' := by linarith
  have h2 : (t ^ 2)⁻¹ - (t' ^ 2)⁻¹ = (t' - t) * ((t + t') / (t ^ 2 * t' ^ 2)) := by
    field_simp
    ring
  have h3 : (t + t') / (t ^ 2 * t' ^ 2) < 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have h4 : 1 ≤ t ^ 2 := by nlinarith
    have h5 : t' < t' ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg t')]
  nlinarith [mul_lt_mul_of_pos_left h3 (sub_pos.2 h)]

 
theorem existsUnique_root {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    ∃! t : ℝ, 1 < t ∧ b * (2 * t + (t ^ 2)⁻¹) = 3 := by
  set f : ℝ → ℝ := fun t => b * (2 * t + (t ^ 2)⁻¹) with hf
  have hT : 1 ≤ 3 / (2 * b) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hc : ContinuousOn f (Icc 1 (3 / (2 * b))) := by
    refine continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).add
      (ContinuousOn.inv₀ (continuousOn_id.pow 2) fun t ht => ?_))
    have h1 : 0 < t := by linarith [ht.1]
    exact pow_ne_zero 2 h1.ne'
  have h1 : f 1 < 3 := by
    simp only [hf]
    norm_num
    linarith
  have h2 : 3 ≤ f (3 / (2 * b)) := by
    have h3 : 0 < ((3 / (2 * b)) ^ 2)⁻¹ := by positivity
    have h4 : b * (2 * (3 / (2 * b))) = 3 := by field_simp
    simp only [hf]
    nlinarith [mul_pos hb0 h3]
  obtain ⟨t, ht, h3⟩ := intermediate_value_Icc hT hc ⟨h1.le, h2⟩
  have ht1 : 1 < t := lt_of_le_of_ne ht.1 fun h => by
    rw [← h] at h3
    exact absurd h3 h1.ne
  refine ⟨t, ⟨ht1, h3⟩, fun t' ⟨h4, h5⟩ => ?_⟩
  have h6 : b * (2 * t' + (t' ^ 2)⁻¹) = b * (2 * t + (t ^ 2)⁻¹) := h5.trans h3.symm
  have h7 := mul_left_cancel₀ hb0.ne' h6
  rcases lt_trichotomy t' t with h8 | h8 | h8
  · exact absurd h7 (root_strictMono h4.le h8).ne
  · exact h8
  · exact absurd h7 (root_strictMono ht1.le h8).ne'

end Root

section Cells

variable {b t : ℝ}

 
noncomputable def cellMass (b t x : ℝ) : ℝ :=
  if x ≤ t then 1 - 1 / x + b ^ 2 * (x ^ 3 - 1) / (3 * t ^ 4)
  else 1 - 1 / t + b ^ 2 * (t ^ 3 - 1) / (3 * t ^ 4) + (1 + b ^ 2) * (1 / t - 1 / x)

 
noncomputable def cellSlope (b t x : ℝ) : ℝ :=
  if x ≤ t then b * (x - 1) / t ^ 2 else b * (t - 1) / t ^ 2 + b * (1 / t - 1 / x)

theorem cellMass_of_ge {x : ℝ} (h : t ≤ x) : cellMass b t x =
    1 - 1 / t + b ^ 2 * (t ^ 3 - 1) / (3 * t ^ 4) + (1 + b ^ 2) * (1 / t - 1 / x) := by
  rcases h.eq_or_lt with rfl | h
  · rw [cellMass, ite_eq_left le_rfl, sub_self, mul_zero, add_zero]
  · rw [cellMass, ite_eq_right (not_le.2 h)]

theorem cellSlope_of_ge {x : ℝ} (h : t ≤ x) :
    cellSlope b t x = b * (t - 1) / t ^ 2 + b * (1 / t - 1 / x) := by
  rcases h.eq_or_lt with rfl | h
  · rw [cellSlope, ite_eq_left le_rfl, sub_self, mul_zero, add_zero]
  · rw [cellSlope, ite_eq_right (not_le.2 h)]

variable (hb : 0 ≤ b) (ht : 1 ≤ t)

include hb ht



theorem refreshGain_cell_le {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (u : ℝ) :
    refreshGain u * (1 / x - 1 / y) ≤ (cellMass b t y - cellMass b t x) -
      2 * (1 - 2 * u) * (cellSlope b t y - cellSlope b t x) := by
  have ht0 : 0 < t := by linarith
  set r := max (1 - 2 * u) 0 with hr
  have hr0 : 0 ≤ r := le_max_right _ _
  have hr1 : 1 - 2 * u ≤ r := le_max_left _ _
  have hg : refreshGain u = 1 - r ^ 2 := rfl
  have low {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ t) :
      refreshGain u * (1 / x - 1 / y) ≤ (cellMass b t y - cellMass b t x) -
        2 * (1 - 2 * u) * (cellSlope b t y - cellSlope b t x) := by
    have hx0 : 0 < x := by linarith
    have hy0 : 0 < y := by linarith
    rw [cellMass, cellMass, cellSlope, cellSlope, ite_eq_left hy, ite_eq_left (hxy.trans hy),
      ite_eq_left hy, ite_eq_left (hxy.trans hy), hg]
    have h1 : 0 ≤ b * (y - x) / t ^ 2 :=
      div_nonneg (mul_nonneg hb (sub_nonneg.2 hxy)) (sq_nonneg t)
    have h2 : 0 ≤ (y - x) / (x * y) * (r - b * (x * y) / t ^ 2) ^ 2 :=
      mul_nonneg (div_nonneg (sub_nonneg.2 hxy) (by positivity)) (sq_nonneg _)
    have h3 : 0 ≤ b ^ 2 / (3 * t ^ 4) * ((y - x) * (y - x) ^ 2) :=
      mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.2 hxy) (sq_nonneg _))
    have h4 : (1 - 1 / y + b ^ 2 * (y ^ 3 - 1) / (3 * t ^ 4) -
        (1 - 1 / x + b ^ 2 * (x ^ 3 - 1) / (3 * t ^ 4))) -
          2 * r * (b * (y - 1) / t ^ 2 - b * (x - 1) / t ^ 2) - (1 - r ^ 2) * (1 / x - 1 / y) =
        (y - x) / (x * y) * (r - b * (x * y) / t ^ 2) ^ 2 +
          b ^ 2 / (3 * t ^ 4) * ((y - x) * (y - x) ^ 2) := by
      field_simp
      ring
    have h5 : b * (y - 1) / t ^ 2 - b * (x - 1) / t ^ 2 = b * (y - x) / t ^ 2 := by ring
    rw [h5] at h4 ⊢
    nlinarith [mul_le_mul_of_nonneg_right hr1 h1]
  have high {x y : ℝ} (hx : t ≤ x) (hxy : x ≤ y) :
      refreshGain u * (1 / x - 1 / y) ≤ (cellMass b t y - cellMass b t x) -
        2 * (1 - 2 * u) * (cellSlope b t y - cellSlope b t x) := by
    have hx0 : 0 < x := by linarith
    have h1 : 0 ≤ 1 / x - 1 / y := sub_nonneg.2 (one_div_le_one_div_of_le hx0 hxy)
    rw [cellMass_of_ge hx, cellMass_of_ge (hx.trans hxy), cellSlope_of_ge hx,
      cellSlope_of_ge (hx.trans hxy), hg]
    have h2 : 0 ≤ (r - b) ^ 2 * (1 / x - 1 / y) := mul_nonneg (sq_nonneg _) h1
    have h3 := mul_le_mul_of_nonneg_right hr1 (mul_nonneg hb h1)
    nlinarith
  rcases le_total y t with h | h
  · exact low hx hxy h
  rcases le_total t x with h' | h'
  · exact high h' hxy
  · have h1 := low hx h' le_rfl
    have h2 := high le_rfl h
    linarith

 
theorem cellSlope_sub_mem {x y : ℝ} (hxy : x ≤ y) :
    (y - x) * (b / max y t ^ 2) ≤ cellSlope b t y - cellSlope b t x ∧
      cellSlope b t y - cellSlope b t x ≤ (y - x) * (b / max x t ^ 2) := by
  have ht0 : 0 < t := by linarith
  have high {x y : ℝ} (hx : t ≤ x) (hxy : x ≤ y) :
      (y - x) * (b / y ^ 2) ≤ cellSlope b t y - cellSlope b t x ∧
        cellSlope b t y - cellSlope b t x ≤ (y - x) * (b / x ^ 2) := by
    have hx0 : 0 < x := by linarith
    have hy0 : 0 < y := by linarith
    have h1 : cellSlope b t y - cellSlope b t x = (y - x) * (b / (x * y)) := by
      rw [cellSlope_of_ge hx, cellSlope_of_ge (hx.trans hxy)]
      field_simp
      ring
    rw [h1]
    constructor
    · refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hb (by positivity) ?_)
        (sub_nonneg.2 hxy)
      nlinarith
    · refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hb (by positivity) ?_)
        (sub_nonneg.2 hxy)
      nlinarith
  have low {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ t) :
      cellSlope b t y - cellSlope b t x = (y - x) * (b / t ^ 2) := by
    rw [cellSlope, cellSlope, ite_eq_left hy, ite_eq_left (hxy.trans hy)]
    ring
  rcases le_total y t with h | h
  · rw [max_eq_right h, max_eq_right (hxy.trans h), low hxy h]
    exact ⟨le_rfl, le_rfl⟩
  rcases le_total t x with h' | h'
  · rw [max_eq_left h, max_eq_left h']
    exact high h' hxy
  · rw [max_eq_left h, max_eq_right h']
    obtain ⟨h1, h2⟩ := high le_rfl h
    have h3 := low h' le_rfl
    have h4 : b / y ^ 2 ≤ b / t ^ 2 :=
      div_le_div_of_nonneg_left hb (by positivity) (pow_le_pow_left₀ ht0.le h 2)
    have h5 := mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 h')
    constructor <;> nlinarith

end Cells

section Envelope



theorem sum_mul_le_of_partial_sums {u c : ℕ → ℝ} (hc : Antitone c) (hc0 : ∀ k, 0 ≤ c k)
    {α β : ℝ} (hu : ∀ K : ℕ, ∑ k ∈ range K, u k ≤ α + β * K) (K : ℕ) :
    ∑ k ∈ range K, u k * c k ≤ α * c 0 + β * ∑ k ∈ range K, c k := by
  have h : ∑ k ∈ range K, u k * c k ≤ α * c 0 + β * ∑ k ∈ range K, c k +
      (∑ k ∈ range K, u k - (α + β * K)) * c K := by
    induction K with
    | zero =>
      simp only [range_zero, sum_empty, Nat.cast_zero, mul_zero, add_zero]
      linarith
    | succ K ih =>
      have h1 := hu (K + 1)
      have h2 := hc (Nat.le_succ K)
      rw [sum_range_succ] at h1 ⊢
      rw [sum_range_succ, sum_range_succ]
      push_cast at h1 ⊢
      nlinarith [mul_le_mul_of_nonpos_left h2 (sub_nonpos.2 h1)]
  have h1 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hu K)) (hc0 K)
  linarith

 
theorem envelope_closed_form {b t : ℝ} (ht : 1 < t) (h : b * (2 * t + (t ^ 2)⁻¹) = 3) :
    1 - b ^ 2 / 3 * (4 / t - 1 / t ^ 4) = (2 * (t ^ 3 - 1) / (2 * t ^ 3 + 1)) ^ 2 := by
  have ht0 : 0 < t := by linarith
  have h1 : b = 3 * t ^ 2 / (2 * t ^ 3 + 1) := by
    field_simp at h ⊢
    linarith
  rw [h1]
  field_simp
  ring




theorem sum_refreshGain_le_root {ε t s : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 2) (ht : 1 < t)
    (hroot : (1 - 2 * ε) * (2 * t + (t ^ 2)⁻¹) = 3) (hs : 0 < s) {u : ℕ → ℝ} (hu0 : ∀ k, 0 ≤ u k)
    (hu : ∀ K : ℕ, ∑ k ∈ range K, u k ≤ ε * (s + K)) (K : ℕ) :
    ∑ k ∈ range K, s * refreshGain (u k) / ((s + k) * (s + k + 1)) ≤
      1 - (1 - 2 * ε) ^ 2 / 3 * (4 / t - 1 / t ^ 4) := by
  set b := 1 - 2 * ε with hb
  have hb0 : 0 < b := by linarith
  have hb1 : b < 1 := by linarith
  have ht0 : 0 < t := by linarith
  set x : ℕ → ℝ := fun k => 1 + k / s with hx
  have hx1 (k : ℕ) : 1 ≤ x k := le_add_of_nonneg_right (by positivity)
  have hx0 (k : ℕ) : 0 < x k := zero_lt_one.trans_le (hx1 k)
  have hstep (k : ℕ) : x (k + 1) - x k = 1 / s := by
    simp only [hx]
    push_cast
    ring
  have hmono (k : ℕ) : x k ≤ x (k + 1) := by
    have h1 : 0 < 1 / s := by positivity
    linarith [hstep k]
  have hw (k : ℕ) : s * refreshGain (u k) / ((s + k) * (s + k + 1)) =
      refreshGain (u k) * (1 / x k - 1 / x (k + 1)) := by
    have h1 : 0 < s + k := by positivity
    have h2 : 0 < s + k + 1 := by positivity
    have h3 : x k = (s + k) / s := by
      simp only [hx]
      field_simp
    have h4 : x (k + 1) = (s + k + 1) / s := by
      simp only [hx]
      push_cast
      field_simp
      ring
    rw [h3, h4]
    field_simp
    ring
  set c : ℕ → ℝ := fun k => cellSlope b t (x (k + 1)) - cellSlope b t (x k) with hc
  have hmem (k : ℕ) := cellSlope_sub_mem hb0.le ht.le (hmono k)
  have hc0 (k : ℕ) : 0 ≤ c k := by
    refine le_trans ?_ (hmem k).1
    rw [hstep]
    positivity
  have hanti : Antitone c := by
    refine antitone_nat_of_succ_le fun k => ((hmem (k + 1)).2).trans ?_
    refine le_trans (le_of_eq ?_) (hmem k).1
    rw [hstep, hstep]
  have hfirst : s * c 0 ≤ b / t ^ 2 := by
    have h1 : c 0 ≤ 1 / s * (b / max (x 0) t ^ 2) := by
      rw [← hstep 0]
      exact (hmem 0).2
    rw [show x 0 = 1 by simp [hx], max_eq_right ht.le] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hs.le
    rwa [← mul_assoc, mul_one_div_cancel hs.ne', one_mul] at h2
  have hsumc (K : ℕ) : ∑ k ∈ range K, c k = cellSlope b t (x K) := by
    rw [sum_range_sub (fun k => cellSlope b t (x k)), show x 0 = 1 by simp [hx]]
    simp [cellSlope, ht.le]
  have hsumm (K : ℕ) : ∑ k ∈ range K, (cellMass b t (x (k + 1)) - cellMass b t (x k)) =
      cellMass b t (x K) := by
    rw [sum_range_sub (fun k => cellMass b t (x k)), show x 0 = 1 by simp [hx]]
    simp [cellMass, ht.le]
  have hbig {K : ℕ} (hK : t ≤ x K) :
      ∑ k ∈ range K, s * refreshGain (u k) / ((s + k) * (s + k + 1)) ≤
        1 - b ^ 2 / 3 * (4 / t - 1 / t ^ 4) := by
    have h1 : ∑ k ∈ range K, s * refreshGain (u k) / ((s + k) * (s + k + 1)) ≤
        ∑ k ∈ range K, ((cellMass b t (x (k + 1)) - cellMass b t (x k)) - 2 * c k +
          4 * (u k * c k)) := by
      refine sum_le_sum fun k _ => ?_
      rw [hw]
      refine (refreshGain_cell_le hb0.le ht.le (hx1 k) (hmono k) (u k)).trans_eq ?_
      simp only [hc]
      ring
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hsumc, hsumm] at h1
    have h2 := sum_mul_le_of_partial_sums hanti hc0 (α := ε * s) (β := ε)
      (fun K => (hu K).trans_eq (by ring)) K
    rw [hsumc] at h2
    have h3 : ε * s * c 0 ≤ ε * (b / t ^ 2) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hfirst hε.le
    have h4 : 0 ≤ (1 - b ^ 2) * (1 / x K) :=
      mul_nonneg (by nlinarith) (one_div_nonneg.2 (hx0 K).le)
    have h5 : cellMass b t (x K) - 2 * b * cellSlope b t (x K) + 4 * (ε * (b / t ^ 2)) =
        1 - b ^ 2 / 3 * (4 / t - 1 / t ^ 4) - (1 - b ^ 2) * (1 / x K) := by
      have h6 : b = 3 * t ^ 2 / (2 * t ^ 3 + 1) := by
        have h7 := hroot
        field_simp at h7 ⊢
        linarith
      have h8 : ε = (1 - b) / 2 := by
        rw [hb]
        ring
      rw [cellMass_of_ge hK, cellSlope_of_ge hK, h8, h6]
      have := (hx0 K).ne'
      field_simp
      ring
    have h9 : 2 - 4 * ε = 2 * b := by
      rw [hb]
      ring
    nlinarith
  obtain ⟨N, hN⟩ := exists_nat_ge (s * t)
  have hN' : t ≤ x (max K N) := by
    have h1 : s * t ≤ (max K N : ℕ) := hN.trans (by exact_mod_cast le_max_right K N)
    have h2 : t ≤ (max K N : ℕ) / s := by
      rw [le_div_iff₀ hs]
      linarith
    simp only [hx]
    linarith
  refine le_trans (sum_le_sum_of_subset_of_nonneg
    (range_subset_range.2 (le_max_left K N)) fun k _ _ => ?_) (hbig hN')
  exact div_nonneg (mul_nonneg hs.le (refreshGain_nonneg (hu0 k))) (by positivity)




noncomputable def lossEnvelope (ε : ℝ) : ℝ :=
  if ε ≤ 0 then 0 else if h : 1 - 2 * ε ∈ Ioo (0 : ℝ) 1 then
    1 - (1 - 2 * ε) ^ 2 / 3 * (4 / (existsUnique_root h.1 h.2).choose -
      1 / (existsUnique_root h.1 h.2).choose ^ 4) else 1

theorem lossEnvelope_of_nonpos {ε : ℝ} (hε : ε ≤ 0) : lossEnvelope ε = 0 :=
  ite_eq_left hε

theorem lossEnvelope_of_half_le {ε : ℝ} (hε : 1 / 2 ≤ ε) : lossEnvelope ε = 1 := by
  rw [lossEnvelope, ite_eq_right (by linarith), dite_eq_right fun h => by linarith [h.1]]

 
theorem lossEnvelope_eq {ε t : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 2) (ht : 1 < t)
    (h : (1 - 2 * ε) * (2 * t + (t ^ 2)⁻¹) = 3) :
    lossEnvelope ε = 1 - (1 - 2 * ε) ^ 2 / 3 * (4 / t - 1 / t ^ 4) := by
  have hb : 1 - 2 * ε ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h1 := (existsUnique_root hb.1 hb.2).unique (existsUnique_root hb.1 hb.2).choose_spec.1
    ⟨ht, h⟩
  rw [lossEnvelope, ite_eq_right (not_le.2 hε), dite_eq_left hb, h1]

 
theorem exists_root_lossEnvelope {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ t : ℝ, 1 < t ∧ (1 - 2 * ε) * (2 * t + (t ^ 2)⁻¹) = 3 ∧
      lossEnvelope ε = (2 * (t ^ 3 - 1) / (2 * t ^ 3 + 1)) ^ 2 ∧
      ε = (t - 1) ^ 2 * (2 * t + 1) / (2 * (2 * t ^ 3 + 1)) := by
  obtain ⟨t, ⟨ht, h⟩, -⟩ := existsUnique_root (b := 1 - 2 * ε) (by linarith) (by linarith)
  refine ⟨t, ht, h, (lossEnvelope_eq hε hε1 ht h).trans (envelope_closed_form ht h), ?_⟩
  have ht0 : 0 < t := by linarith
  field_simp at h ⊢
  linarith

 
theorem sum_refreshGain_le {ε s : ℝ} (hs : 0 < s) {u : ℕ → ℝ} (hu0 : ∀ k, 0 ≤ u k)
    (hu : ∀ K : ℕ, ∑ k ∈ range K, u k ≤ ε * (s + K)) (K : ℕ) :
    ∑ k ∈ range K, s * refreshGain (u k) / ((s + k) * (s + k + 1)) ≤ lossEnvelope ε := by
  rcases le_or_gt ε 0 with hε | hε
  · have h1 (k : ℕ) : u k = 0 := by
      have h2 := hu (k + 1)
      have h3 : ε * (s + (k + 1 : ℕ)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hε (by positivity)
      have h4 := single_le_sum (fun i _ => hu0 i) (mem_range.2 (Nat.lt_succ_self k))
      exact le_antisymm (h4.trans (h2.trans h3)) (hu0 k)
    rw [lossEnvelope_of_nonpos hε]
    simp only [h1, refreshGain_zero, mul_zero, zero_div, sum_const_zero, le_refl]
  rcases le_or_gt (1 / 2) ε with hε1 | hε1
  · have h1 (K : ℕ) : ∑ k ∈ range K, s * refreshGain (u k) / ((s + k) * (s + k + 1)) ≤
        1 - s / (s + K) := by
      induction K with
      | zero => simp [hs.ne']
      | succ K ih =>
        have h2 : 0 < s + K := by positivity
        have h3 : 0 < s + K + 1 := by positivity
        have h4 : s * refreshGain (u K) / ((s + K) * (s + K + 1)) ≤
            s * 1 / ((s + K) * (s + K + 1)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (refreshGain_le_one _) hs.le)
            (by positivity)
        have h5 : s * 1 / ((s + K) * (s + K + 1)) = s / (s + K) - s / (s + (K + 1 : ℕ)) := by
          push_cast
          rw [← add_assoc]
          field_simp
          ring
        rw [sum_range_succ]
        linarith
    rw [lossEnvelope_of_half_le hε1]
    refine (h1 K).trans ?_
    have h2 : 0 ≤ s / (s + K) := by positivity
    linarith
  · obtain ⟨t, ⟨ht, h⟩, -⟩ := existsUnique_root (b := 1 - 2 * ε) (by linarith) (by linarith)
    rw [lossEnvelope_eq hε hε1 ht h]
    exact sum_refreshGain_le_root hε hε1 ht h hs hu0 hu K

theorem lossEnvelope_nonneg (ε : ℝ) : 0 ≤ lossEnvelope ε := by
  rcases le_or_gt ε 0 with hε | hε
  · rw [lossEnvelope_of_nonpos hε]
  rcases le_or_gt (1 / 2) ε with hε1 | hε1
  · rw [lossEnvelope_of_half_le hε1]
    exact zero_le_one
  · obtain ⟨t, -, -, h, -⟩ := exists_root_lossEnvelope hε hε1
    rw [h]
    exact sq_nonneg _

theorem lossEnvelope_le_one (ε : ℝ) : lossEnvelope ε ≤ 1 := by
  rcases le_or_gt ε 0 with hε | hε
  · rw [lossEnvelope_of_nonpos hε]
    exact zero_le_one
  rcases le_or_gt (1 / 2) ε with hε1 | hε1
  · rw [lossEnvelope_of_half_le hε1]
  · obtain ⟨t, ht, -, h, -⟩ := exists_root_lossEnvelope hε hε1
    have h1 : 1 < t ^ 3 := one_lt_pow₀ ht (by norm_num)
    rw [h]
    refine pow_le_one₀ (div_nonneg (by linarith) (by linarith)) ?_
    rw [div_le_one (by linarith)]
    linarith

 
theorem lossEnvelope_lt_one {ε : ℝ} (hε1 : ε < 1 / 2) : lossEnvelope ε < 1 := by
  rcases le_or_gt ε 0 with hε | hε
  · rw [lossEnvelope_of_nonpos hε]
    exact zero_lt_one
  · obtain ⟨t, ht, -, h, -⟩ := exists_root_lossEnvelope hε hε1
    have h1 : 1 < t ^ 3 := one_lt_pow₀ ht (by norm_num)
    rw [h]
    refine pow_lt_one₀ (div_nonneg (by linarith) (by linarith)) ?_ two_ne_zero
    rw [div_lt_one (by linarith)]
    linarith

 
theorem exists_root_lossEnvelope_div {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ t : ℝ, 1 < t ∧ (t - 1) ^ 2 = 2 * ε * (2 * t ^ 3 + 1) / (2 * t + 1) ∧
      2 * t ≤ 3 / (1 - 2 * ε) ∧
      lossEnvelope ε / ε = 8 * (t ^ 2 + t + 1) ^ 2 / ((2 * t ^ 3 + 1) * (2 * t + 1)) := by
  obtain ⟨t, ht, h, h1, h2⟩ := exists_root_lossEnvelope hε hε1
  have ht0 : 0 < t := by linarith
  have ht1 : t - 1 ≠ 0 := by linarith
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · field_simp at h2 ⊢
    linarith
  · rw [le_div_iff₀ (by linarith), ← h, mul_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by linarith)
  · rw [h1, h2]
    field_simp
    ring

 
theorem lossEnvelope_le {ε : ℝ} (hε : 0 ≤ ε) : lossEnvelope ε ≤ 8 * ε := by
  rcases hε.eq_or_lt with rfl | hε
  · rw [lossEnvelope_of_nonpos le_rfl, mul_zero]
  rcases le_or_gt (1 / 2) ε with hε1 | hε1
  · rw [lossEnvelope_of_half_le hε1]
    linarith
  · obtain ⟨t, ht, -, -, h⟩ := exists_root_lossEnvelope_div hε hε1
    have ht0 : 0 < t := by linarith
    rw [← div_le_iff₀ hε, h, div_le_iff₀ (by positivity)]
    nlinarith [mul_pos ht0 ht0, mul_nonneg (sq_nonneg t) (by nlinarith : (0 : ℝ) ≤ t ^ 2 - 1)]

 
theorem tendsto_lossEnvelope_div : Tendsto (fun ε => lossEnvelope ε / ε) (𝓝[>] 0) (𝓝 8) := by
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo (0 : ℝ) (1 / 4) :=
    Ioo_mem_nhdsGT (by norm_num)
  have hex (ε : ℝ) : ∃ t : ℝ, ε ∈ Ioo (0 : ℝ) (1 / 4) → 1 < t ∧ (t - 1) ^ 2 ≤ 38 * ε ∧
      lossEnvelope ε / ε = 8 * (t ^ 2 + t + 1) ^ 2 / ((2 * t ^ 3 + 1) * (2 * t + 1)) := by
    by_cases h : ε ∈ Ioo (0 : ℝ) (1 / 4)
    · obtain ⟨t, ht, h1, h2, h3⟩ := exists_root_lossEnvelope_div h.1 (by linarith [h.2])
      refine ⟨t, fun _ => ⟨ht, ?_, h3⟩⟩
      have h4 : t ≤ 3 := by
        have h5 : 3 / (1 - 2 * ε) ≤ 6 := by
          rw [div_le_iff₀ (by linarith [h.2])]
          linarith [h.2]
        linarith
      rw [h1, div_le_iff₀ (by linarith)]
      have h7 : 0 < t := zero_lt_one.trans ht
      have h6 : 2 * t ^ 3 + 1 ≤ 19 * (2 * t + 1) := by nlinarith [mul_pos h7 h7]
      nlinarith [mul_le_mul_of_nonneg_left h6 h.1.le]
    · exact ⟨0, fun h' => absurd h' h⟩
  choose t ht using hex
  have h1 : Tendsto (fun ε => (t ε - 1) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun ε : ℝ => 38 * ε) (𝓝[>] 0) (𝓝 0) := by
      have h3 : Tendsto (fun ε : ℝ => 38 * ε) (𝓝 0) (𝓝 (38 * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun ε => sq_nonneg _) ?_ h2
    filter_upwards [hev] with ε hε
    exact (ht ε hε).2.1
  have h2 : Tendsto (fun ε => t ε - 1) (𝓝[>] 0) (𝓝 0) := by
    have h3 := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at h3
    exact squeeze_zero_norm (fun ε => (Real.sqrt_sq_eq_abs _).ge) h3
  have h3 : Tendsto t (𝓝[>] 0) (𝓝 1) := by
    have h4 := h2.add_const 1
    simpa using h4
  have hn : ContinuousAt (fun t : ℝ => 8 * (t ^ 2 + t + 1) ^ 2) 1 := by fun_prop
  have hd : ContinuousAt (fun t : ℝ => (2 * t ^ 3 + 1) * (2 * t + 1)) 1 := by fun_prop
  have h5 := (hn.div hd (by norm_num)).tendsto.comp h3
  norm_num at h5
  refine h5.congr' ?_
  filter_upwards [hev] with ε hε
  exact (ht ε hε).2.2.symm

end Envelope

end CovarianceLoss.GaussianInterval

import CovarianceLoss.SpectralCollapse.RefreshDecay














namespace CovarianceLoss.SmallGain

open Filter Finset
open scoped Topology




structure Restoring (M : ℝ → ℝ) (θ : ℝ) : Prop where
  separated : ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ m > 0, ∀ x, δ ≤ |x - θ| → |x - θ| ≤ δ⁻¹ → m ≤ M x * (x - θ)
  growth : ∃ c d : ℝ, ∀ x, |M x| ≤ c * |x| + d

variable {M : ℝ → ℝ} {θ : ℝ}

theorem Restoring.mul_pos (h : Restoring M θ) {x : ℝ} (hx : x ≠ θ) : 0 < M x * (x - θ) := by
  have h1 : 0 < |x - θ| := abs_pos.2 (sub_ne_zero.2 hx)
  obtain ⟨m, hm, h2⟩ := h.separated (min (1 / 2) (min |x - θ| |x - θ|⁻¹)) (by positivity)
    ((min_le_left _ _).trans_lt (by norm_num))
  refine hm.trans_le (h2 x ((min_le_right _ _).trans (min_le_left _ _)) ?_)
  rw [le_inv_comm₀ h1 (by positivity)]
  exact (min_le_right _ _).trans (min_le_right _ _)

theorem Restoring.exists_growth (h : Restoring M θ) :
    ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∀ x, |M x| ≤ c * |x - θ| + d := by
  obtain ⟨c, d, h1⟩ := h.growth
  refine ⟨|c|, |c| * |θ| + |d|, abs_nonneg _, by positivity, fun x => (h1 x).trans ?_⟩
  have h2 : |x| ≤ |x - θ| + |θ| := by simpa using abs_add_le (x - θ) θ
  have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg c)
  have h4 : c * |x| ≤ |c| * |x| := mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg x)
  have h5 := le_abs_self d
  rw [mul_add] at h3
  linarith

theorem abs_sub_mul_of_mul_nonneg {u v a : ℝ} (huv : 0 ≤ u * v) (h : a * |v| ≤ |u|) :
    |u - a * v| = |u| - a * |v| := by
  have h1 : |u| * |v| = u * v := by rw [← abs_mul, abs_of_nonneg huv]
  have h2 : (u - a * v) ^ 2 = (|u| - a * |v|) ^ 2 := by
    linear_combination (-1 : ℝ) * sq_abs u + 2 * a * h1 - a ^ 2 * sq_abs v
  rw [← abs_of_nonneg (sub_nonneg.2 h)]
  exact (sq_eq_sq_iff_abs_eq_abs _ _).1 h2

 
theorem tendsto_of_restoring (hM : Restoring M θ) {x a z : ℕ → ℝ} {l : ℝ}
    (hrec : ∀ i, x (i + 1) = x i - a i * M (x i) - z i) (ha : ∀ᶠ i in atTop, 0 ≤ a i)
    (ha0 : Tendsto a atTop (𝓝 0)) (hdiv : Tendsto (fun n => ∑ i ∈ range n, a i) atTop atTop)
    (hz : Tendsto (fun n => ∑ i ∈ range n, z i) atTop (𝓝 l)) : Tendsto x atTop (𝓝 θ) := by
  obtain ⟨c, d, hc, hd, hcd⟩ := hM.exists_growth
  set R : ℕ → ℝ := fun n => l - ∑ i ∈ range n, z i with hRdef
  have hR : Tendsto R atTop (𝓝 0) := by simpa using hz.const_sub l
  set y : ℕ → ℝ := fun n => x n - θ - R n with hydef
  have hy (n : ℕ) : y (n + 1) = y n - a n * M (x n) := by
    simp only [hydef, hRdef, hrec, sum_range_succ]
    ring
  have hxy (n : ℕ) : x n - θ = y n + R n := by
    simp only [hydef]
    ring
  have key : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᶠ n in atTop, |y n| ≤ 2 * δ := by
    intro δ hδ hδ1
    have e2 : ∀ᶠ n in atTop, |R n| ≤ δ / 2 :=
      ((tendsto_zero_iff_abs_tendsto_zero R).1 hR).eventually_le_const (by positivity)
    have e3 : ∀ᶠ n in atTop, a n * (c * (2 * δ) + d) ≤ δ := by
      have h1 := ha0.mul_const (c * (2 * δ) + d)
      rw [zero_mul] at h1
      exact h1.eventually_le_const hδ
    have e4 : ∀ᶠ n in atTop, a n * (2 * c + d / δ) ≤ 1 := by
      have h1 := ha0.mul_const (2 * c + d / δ)
      rw [zero_mul] at h1
      exact h1.eventually_le_const one_pos
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ha.and (e2.and (e3.and e4)))
    have out (n : ℕ) (hn : N ≤ n) (h1 : δ ≤ |y n|) :
        |y (n + 1)| = |y n| - a n * |M (x n)| := by
      obtain ⟨han, hRn, -, h4⟩ := hN n hn
      rw [hy]
      refine abs_sub_mul_of_mul_nonneg ?_ ?_
      · have h3 := abs_le.1 hRn
        have hne : x n ≠ θ := by
          intro h
          have h2 := hxy n
          rw [h, sub_self] at h2
          rw [show y n = -R n by linarith, abs_neg] at h1
          linarith
        have h2 := hM.mul_pos hne
        rw [hxy] at h2
        rcases le_total 0 (y n) with h5 | h5
        · rw [abs_of_nonneg h5] at h1
          exact mul_nonneg h5 (pos_of_mul_pos_left h2 (by linarith)).le
        · rw [abs_of_nonpos h5] at h1
          have h6 : 0 < -M (x n) * -(y n + R n) := by linarith
          have h7 := pos_of_mul_pos_left h6 (by linarith)
          exact mul_nonneg_of_nonpos_of_nonpos h5 (by linarith)
      · have h2 := hcd (x n)
        rw [hxy] at h2
        have h3 : |y n + R n| ≤ 2 * |y n| := (abs_add_le _ _).trans (by linarith)
        have h5 : d ≤ d / δ * |y n| := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
          exact mul_le_mul_of_nonneg_left h1 hd
        have h6 : |M (x n)| ≤ (2 * c + d / δ) * |y n| := by
          have h7 := mul_le_mul_of_nonneg_left h3 hc
          rw [add_mul]
          linarith
        calc a n * |M (x n)| ≤ a n * ((2 * c + d / δ) * |y n|) := mul_le_mul_of_nonneg_left h6 han
          _ = a n * (2 * c + d / δ) * |y n| := by ring
          _ ≤ 1 * |y n| := mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
          _ = |y n| := one_mul _
    have inside (n : ℕ) (hn : N ≤ n) (h1 : |y n| < δ) : |y (n + 1)| ≤ 2 * δ := by
      obtain ⟨han, hRn, h3, -⟩ := hN n hn
      have h2 := hcd (x n)
      rw [hxy] at h2
      have h4 : |y n + R n| ≤ 2 * δ := (abs_add_le _ _).trans (by linarith)
      have h5 : a n * |M (x n)| ≤ δ :=
        (mul_le_mul_of_nonneg_left (h2.trans (add_le_add_left
          (mul_le_mul_of_nonneg_left h4 hc) d)) han).trans h3
      rw [hy]
      calc |y n - a n * M (x n)| ≤ |y n| + |a n * M (x n)| := abs_sub _ _
        _ ≤ δ + δ := by
          rw [abs_mul, abs_of_nonneg han]
          linarith
        _ = 2 * δ := by ring
    have step (n : ℕ) (hn : N ≤ n) : |y (n + 1)| ≤ max |y n| (2 * δ) := by
      rcases lt_or_ge |y n| δ with h1 | h1
      · exact (inside n hn h1).trans (le_max_right _ _)
      · rw [out n hn h1]
        exact (sub_le_self _ (mul_nonneg (hN n hn).1 (abs_nonneg _))).trans (le_max_left _ _)
    set C : ℝ := max |y N| (2 * δ) with hCdef
    have bdd (n : ℕ) (hn : N ≤ n) : |y n| ≤ C := by
      induction n, hn using Nat.le_induction with
      | base => exact le_max_left _ _
      | succ n hn ih => exact (step n hn).trans (max_le ih (le_max_right _ _))
    have hC : 0 < C := lt_max_of_lt_right (by positivity)
    obtain ⟨m, hm, hsep⟩ := hM.separated (min (δ / 2) (C + 1)⁻¹) (by positivity)
      ((min_le_left _ _).trans_lt (by linarith))
    have low (n : ℕ) (hn : N ≤ n) (h1 : δ ≤ |y n|) : m / (C + 1) ≤ |M (x n)| := by
      have hRn := (hN n hn).2.1
      have h2 : δ / 2 ≤ |x n - θ| := by
        rw [hxy]
        have h3 := abs_sub_abs_le_abs_sub (y n) (-R n)
        rw [abs_neg, sub_neg_eq_add] at h3
        linarith
      have h3 : |x n - θ| ≤ C + 1 := by
        rw [hxy]
        exact (abs_add_le _ _).trans (by linarith [bdd n hn])
      have h4 := hsep (x n) ((min_le_left _ _).trans h2) (h3.trans (by
        rw [le_inv_comm₀ (by linarith) (by positivity)]
        exact min_le_right _ _))
      rw [div_le_iff₀ (by linarith)]
      calc m ≤ M (x n) * (x n - θ) := h4
        _ ≤ |M (x n)| * |x n - θ| := by
          rw [← abs_mul]
          exact le_abs_self _
        _ ≤ |M (x n)| * (C + 1) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    obtain ⟨n₀, hn₀, h0⟩ : ∃ n ≥ N, |y n| < δ := by
      by_contra hcon
      push Not at hcon
      have hκ : 0 < m / (C + 1) := by positivity
      have hdec (n : ℕ) (hn : N ≤ n) : |y n| ≤
          |y N| - m / (C + 1) * (∑ i ∈ range n, a i - ∑ i ∈ range N, a i) := by
        induction n, hn using Nat.le_induction with
        | base => simp
        | succ n hn ih =>
          have h1 := mul_le_mul_of_nonneg_left (low n hn (hcon n hn)) (hN n hn).1
          have h2 : m / (C + 1) * (∑ i ∈ range (n + 1), a i - ∑ i ∈ range N, a i) =
              m / (C + 1) * (∑ i ∈ range n, a i - ∑ i ∈ range N, a i) + a n * (m / (C + 1)) := by
            rw [sum_range_succ]
            ring
          rw [out n hn (hcon n hn), h2]
          linarith
      obtain ⟨n, hn, hn'⟩ := ((hdiv.eventually_ge_atTop
        (∑ i ∈ range N, a i + |y N| / (m / (C + 1)))).and (eventually_ge_atTop N)).exists
      have h1 := hdec n hn'
      have h2 : |y N| ≤ m / (C + 1) * (∑ i ∈ range n, a i - ∑ i ∈ range N, a i) := by
        rw [mul_comm, ← div_le_iff₀ hκ]
        linarith
      linarith [hcon n hn']
    refine eventually_atTop.2 ⟨n₀, fun n hn => ?_⟩
    induction n, hn using Nat.le_induction with
    | base => linarith
    | succ n hn ih => exact (step n (hn₀.le.trans hn)).trans (max_le ih le_rfl)
  have hy0 : Tendsto y atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [key (min 1 (ε / 4)) (by positivity) (min_le_left _ _)] with n hn
    rw [Real.dist_eq, sub_zero]
    have h1 := min_le_right 1 (ε / 4)
    linarith
  have h := (hy0.add hR).add_const θ
  simp only [add_zero, zero_add] at h
  exact h.congr fun n => by rw [← hxy, sub_add_cancel]

theorem restoring_id : Restoring (fun x : ℝ => x) 0 where
  separated := fun δ hδ _ => ⟨δ ^ 2, by positivity, fun x h1 _ => by
    rw [sub_zero] at h1 ⊢
    rw [← pow_two, ← sq_abs x]
    exact pow_le_pow_left₀ hδ.le h1 2⟩
  growth := ⟨1, 0, fun x => by simp⟩

 
theorem tendsto_zero_of_stable {g r z : ℕ → ℝ} {l : ℝ}
    (hrec : ∀ i, g (i + 1) = (1 + r i) * g i - z i) (hr : ∀ᶠ i in atTop, r i ≤ 0)
    (hr0 : Tendsto r atTop (𝓝 0)) (hdiv : Tendsto (fun n => ∑ i ∈ range n, -r i) atTop atTop)
    (hz : Tendsto (fun n => ∑ i ∈ range n, z i) atTop (𝓝 l)) : Tendsto g atTop (𝓝 0) :=
  tendsto_of_restoring restoring_id (a := fun i => -r i)
    (fun i => by rw [hrec]; ring) (hr.mono fun i hi => neg_nonneg.2 hi)
    (by simpa using hr0.neg) hdiv hz

 
theorem exists_tendsto_add_sum {g r z : ℕ → ℝ} (hrec : ∀ i, g (i + 1) = (1 + r i) * g i - z i)
    (hr : Summable fun i => r i * g i) :
    ∃ L, Tendsto (fun n => g n + ∑ i ∈ range n, z i) atTop (𝓝 L) := by
  have h (n : ℕ) : g n + ∑ i ∈ range n, z i = g 0 + ∑ i ∈ range n, r i * g i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ, hrec]
      linarith
  simp only [h]
  exact ⟨_, hr.hasSum.tendsto_sum_nat.const_add _⟩

section Expansion

variable {ζ t d : ℝ}

 
theorem abs_rpow_one_add_sub_le (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1) (ht : 0 ≤ t) :
    |(1 + t) ^ ζ - 1 - ζ * t| ≤ t ^ 2 := by
  have h2 := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ t) h0 h1
  have h3 : 1 + ζ * (t - t ^ 2) ≤ (1 + t) ^ ζ := by
    have h4 : 1 - (1 + t)⁻¹ ≤ Real.log (1 + t) := Real.one_sub_inv_le_log_of_pos (by linarith)
    have h5 : t - t ^ 2 ≤ 1 - (1 + t)⁻¹ := by
      have h6 : 1 - (1 + t)⁻¹ - (t - t ^ 2) = t ^ 3 / (1 + t) := by
        field_simp
        ring
      have h7 : 0 ≤ t ^ 3 / (1 + t) := by positivity
      linarith
    have h8 := Real.add_one_le_exp (Real.log (1 + t) * ζ)
    rw [← Real.rpow_def_of_pos (by linarith)] at h8
    have h9 := mul_le_mul_of_nonneg_left (h5.trans h4) h0
    linarith
  have h4 : ζ * t ^ 2 ≤ t ^ 2 := by
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg t)
    linarith
  rw [abs_le]
  constructor
  · linarith
  · have := sq_nonneg t
    linarith

 
theorem abs_factor_sub_le (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    |(1 + t) ^ ζ * (1 - d * t) - 1 - (ζ - d) * t| ≤ (1 + 2 * |d|) * t ^ 2 := by
  have h2 := abs_rpow_one_add_sub_le h0 h1 ht
  set ρ := (1 + t) ^ ζ - 1 - ζ * t with hρ
  have h3 : (1 + t) ^ ζ * (1 - d * t) - 1 - (ζ - d) * t = ρ - ζ * d * t ^ 2 - ρ * (d * t) := by
    rw [hρ]
    ring
  rw [h3]
  have h4 : |ζ * d * t ^ 2| ≤ |d| * t ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (sq_nonneg t)]
    have := mul_le_mul_of_nonneg_right h1 (mul_nonneg (abs_nonneg d) (sq_nonneg t))
    linarith
  have h5 : |ρ * (d * t)| ≤ |d| * t ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg ht]
    have h6 : |d| * t ≤ |d| := mul_le_of_le_one_right (abs_nonneg d) ht1
    calc |ρ| * (|d| * t) ≤ t ^ 2 * |d| :=
          mul_le_mul h2 h6 (mul_nonneg (abs_nonneg d) ht) (sq_nonneg t)
      _ = |d| * t ^ 2 := mul_comm _ _
  have h6 := abs_sub (ρ - ζ * d * t ^ 2) (ρ * (d * t))
  have h7 := abs_sub ρ (ζ * d * t ^ 2)
  linarith

end Expansion

end CovarianceLoss.SmallGain

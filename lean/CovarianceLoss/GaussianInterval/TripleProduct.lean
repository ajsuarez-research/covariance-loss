import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt











namespace CovarianceLoss.GaussianInterval

open Filter Finset

open scoped Topology

variable {q : ℝ}

 
noncomputable def evenProd (q : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ range n, (1 - q ^ (2 * (i + 1)))

 
noncomputable def oddProd (q s : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ range n, ((1 + s * q ^ (2 * i + 1)) * (1 + s⁻¹ * q ^ (2 * i + 1)))

 
noncomputable def evenProdInv (q : ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then (evenProd q k.toNat)⁻¹ else 0

theorem evenProd_succ (q : ℝ) (n : ℕ) :
    evenProd q (n + 1) = evenProd q n * (1 - q ^ (2 * (n + 1))) :=
  prod_range_succ _ _

theorem pow_lt_one_of_even (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) : q ^ (2 * (n + 1)) < 1 :=
  pow_lt_one₀ hq0.le hq1 (by omega)

theorem evenProd_pos (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) : 0 < evenProd q n :=
  prod_pos fun i _ => sub_pos.2 (pow_lt_one_of_even hq0 hq1 i)

theorem evenProdInv_natCast (q : ℝ) (n : ℕ) : evenProdInv q n = (evenProd q n)⁻¹ := by
  rw [evenProdInv, ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast]

theorem evenProdInv_of_neg (q : ℝ) {k : ℤ} (hk : k < 0) : evenProdInv q k = 0 :=
  ite_eq_right (not_le.2 hk)

 
theorem evenProdInv_sub_one (hq0 : 0 < q) (hq1 : q < 1) (k : ℤ) :
    evenProdInv q (k - 1) = (1 - q ^ (2 * k)) * evenProdInv q k := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [evenProdInv_of_neg q hk, evenProdInv_of_neg q (by omega), mul_zero]
  · rw [evenProdInv_of_neg q (by omega), mul_zero, zpow_zero, sub_self, zero_mul]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = (n + 1 : ℕ) := ⟨(k - 1).toNat, by omega⟩
    have h1 : ((n + 1 : ℕ) : ℤ) - 1 = n := by
      push_cast
      ring
    have h2 : q ^ (2 * ((n + 1 : ℕ) : ℤ)) = q ^ (2 * (n + 1)) := by
      rw [← zpow_natCast]
      push_cast
      rfl
    have h3 := sub_pos.2 (pow_lt_one_of_even hq0 hq1 n)
    rw [h1, h2, evenProdInv_natCast, evenProdInv_natCast, evenProd_succ, mul_inv,
      mul_comm (evenProd q n)⁻¹, mul_inv_cancel_left₀ h3.ne']

 
noncomputable def tripleCoeff (q : ℝ) (N : ℕ) (m : ℤ) : ℝ :=
  evenProd q (2 * N) * evenProdInv q (N - m) * evenProdInv q (N + m)

 
theorem tripleCoeff_succ (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) (m : ℤ) :
    tripleCoeff q (N + 1) m = (1 + q ^ (4 * N + 2)) * tripleCoeff q N m +
      q ^ (2 * N + 2) * (q ^ (-(2 * m)) * tripleCoeff q N (m - 1) +
        q ^ (2 * m) * tripleCoeff q N (m + 1)) := by
  have hq : q ≠ 0 := hq0.ne'
  set X : ℝ := q ^ (2 * N) with hX
  set Y : ℝ := q ^ (2 * m) with hY
  have hY0 : Y ≠ 0 := zpow_ne_zero _ hq
  have hXz : (q : ℝ) ^ (2 * (N : ℤ)) = X := by
    rw [hX, ← zpow_natCast]
    push_cast
    rfl
  have h1 : q ^ (2 * ((N : ℤ) + 1 - m)) = X * q ^ 2 / Y := by
    rw [show 2 * ((N : ℤ) + 1 - m) = 2 * N + 2 - 2 * m by ring, zpow_sub₀ hq, zpow_add₀ hq, hXz]
    rfl
  have h2 : q ^ (2 * ((N : ℤ) + 1 + m)) = X * q ^ 2 * Y := by
    rw [show 2 * ((N : ℤ) + 1 + m) = 2 * N + 2 + 2 * m by ring, zpow_add₀ hq, zpow_add₀ hq, hXz]
    rfl
  have h3 : q ^ (2 * ((N : ℤ) - m)) = X / Y := by
    rw [show 2 * ((N : ℤ) - m) = 2 * N - 2 * m by ring, zpow_sub₀ hq, hXz]
  have h4 : q ^ (2 * ((N : ℤ) + m)) = X * Y := by
    rw [show 2 * ((N : ℤ) + m) = 2 * N + 2 * m by ring, zpow_add₀ hq, hXz]
  have e1 : evenProdInv q (N - m) = (1 - X * q ^ 2 / Y) * evenProdInv q (N + 1 - m) := by
    rw [← h1, ← evenProdInv_sub_one hq0 hq1]
    congr 1
    ring
  have e2 : evenProdInv q (N + m) = (1 - X * q ^ 2 * Y) * evenProdInv q (N + 1 + m) := by
    rw [← h2, ← evenProdInv_sub_one hq0 hq1]
    congr 1
    ring
  have e3 : evenProdInv q (N - (m + 1)) =
      (1 - X / Y) * ((1 - X * q ^ 2 / Y) * evenProdInv q (N + 1 - m)) := by
    rw [← e1, ← h3, ← evenProdInv_sub_one hq0 hq1]
    congr 1
    ring
  have e4 : evenProdInv q (N + (m - 1)) =
      (1 - X * Y) * ((1 - X * q ^ 2 * Y) * evenProdInv q (N + 1 + m)) := by
    rw [← e2, ← h4, ← evenProdInv_sub_one hq0 hq1]
    congr 1
    ring
  have e5 : evenProdInv q (N - (m - 1)) = evenProdInv q (N + 1 - m) := by
    congr 1
    ring
  have e6 : evenProdInv q (N + (m + 1)) = evenProdInv q (N + 1 + m) := by
    congr 1
    ring
  have e7 : evenProd q (2 * (N + 1)) =
      evenProd q (2 * N) * (1 - X ^ 2 * q ^ 2) * (1 - X ^ 2 * q ^ 4) := by
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, evenProd_succ, evenProd_succ, hX]
    ring
  have e8 : q ^ (4 * N + 2) = X ^ 2 * q ^ 2 := by
    rw [hX]
    ring
  have e9 : q ^ (2 * N + 2) = X * q ^ 2 := by
    rw [hX]
    ring
  rw [tripleCoeff, tripleCoeff, tripleCoeff, tripleCoeff, e5, e6, e1, e2, e3, e4, e7, e8, e9,
    zpow_neg, ← hY]
  push_cast
  field_simp
  ring

 
theorem hasSum_oddProd (hq0 : 0 < q) (hq1 : q < 1) {s : ℝ} (hs : s ≠ 0) (N : ℕ) :
    HasSum (fun m : ℤ => s ^ m * q ^ (m ^ 2) * tripleCoeff q N m) (oddProd q s N) := by
  have hq : q ≠ 0 := hq0.ne'
  induction N with
  | zero =>
    have h1 : ∀ m : ℤ, m ≠ 0 → s ^ m * q ^ (m ^ 2) * tripleCoeff q 0 m = 0 := fun m hm => by
      rcases lt_or_gt_of_ne hm with h | h
      · rw [tripleCoeff, evenProdInv_of_neg q (k := ((0 : ℕ) : ℤ) + m) (by simpa using h),
          mul_zero, mul_zero]
      · rw [tripleCoeff, evenProdInv_of_neg q (k := ((0 : ℕ) : ℤ) - m) (by simpa using h),
          mul_zero, zero_mul, mul_zero]
    have h2 := hasSum_single (f := fun m : ℤ => s ^ m * q ^ (m ^ 2) * tripleCoeff q 0 m) 0 h1
    have h3 : s ^ (0 : ℤ) * q ^ ((0 : ℤ) ^ 2) * tripleCoeff q 0 0 = oddProd q s 0 := by
      simp [tripleCoeff, evenProdInv, evenProd, oddProd]
    rwa [h3] at h2
  | succ N ih =>
    have h1 := (Equiv.subRight (1 : ℤ)).hasSum_iff.2 ih
    have h2 := (Equiv.addRight (1 : ℤ)).hasSum_iff.2 ih
    have h3 := (ih.mul_left (1 + q ^ (4 * N + 2))).add
      (((h1.mul_left s).add (h2.mul_left s⁻¹)).mul_left (q ^ (2 * N + 1)))
    have h4 : oddProd q s (N + 1) = (1 + q ^ (4 * N + 2)) * oddProd q s N +
        q ^ (2 * N + 1) * (s * oddProd q s N + s⁻¹ * oddProd q s N) := by
      rw [oddProd, prod_range_succ, ← oddProd]
      have h5 : (1 + s * q ^ (2 * N + 1)) * (1 + s⁻¹ * q ^ (2 * N + 1)) =
          1 + q ^ (4 * N + 2) + q ^ (2 * N + 1) * (s + s⁻¹) := by
        field_simp
        ring
      rw [h5]
      ring
    rw [h4]
    refine h3.congr_fun ?_
    intro m
    simp only [Function.comp_apply, Equiv.subRight_apply, Equiv.coe_addRight]
    have h6 : s * (s ^ (m - 1) * q ^ ((m - 1) ^ 2) * tripleCoeff q N (m - 1)) =
        s ^ m * q ^ (m ^ 2) * (q * q ^ (-(2 * m)) * tripleCoeff q N (m - 1)) := by
      rw [zpow_sub_one₀ hs, show (m - 1) ^ 2 = m ^ 2 + 1 + -(2 * m) by ring, zpow_add₀ hq,
        zpow_add₀ hq, zpow_one]
      field_simp
    have h7 : s⁻¹ * (s ^ (m + 1) * q ^ ((m + 1) ^ 2) * tripleCoeff q N (m + 1)) =
        s ^ m * q ^ (m ^ 2) * (q * q ^ (2 * m) * tripleCoeff q N (m + 1)) := by
      rw [zpow_add_one₀ hs, show (m + 1) ^ 2 = m ^ 2 + 1 + 2 * m by ring, zpow_add₀ hq,
        zpow_add₀ hq, zpow_one]
      field_simp
    rw [h6, h7, tripleCoeff_succ hq0 hq1]
    ring



theorem exists_tendsto_prod_one_sub {a : ℕ → ℝ} (ha : Summable a) (h0 : ∀ i, 0 ≤ a i)
    (h1 : ∀ i, a i < 1) :
    ∃ c, 0 < c ∧ Tendsto (fun n => ∏ i ∈ range n, (1 - a i)) atTop (𝓝 c) ∧
      ∀ n, c ≤ ∏ i ∈ range n, (1 - a i) := by
  have h2 : Summable fun i => Real.log (1 - a i) := by
    simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable ha.neg
  have h3 := (Real.hasProd_of_hasSum_log (fun i => sub_pos.2 (h1 i)) h2.hasSum).tendsto_prod_nat
  refine ⟨_, Real.exp_pos _, h3, fun n => ?_⟩
  refine Antitone.le_of_tendsto (antitone_nat_of_succ_le fun n => ?_) h3 n
  rw [prod_range_succ]
  exact mul_le_of_le_one_right (prod_nonneg fun i _ => sub_nonneg.2 (h1 i).le)
    (sub_le_self _ (h0 n))

theorem summable_pow_even (hq0 : 0 < q) (hq1 : q < 1) :
    Summable fun i : ℕ => q ^ (2 * (i + 1)) := by
  have h : Summable fun i : ℕ => (q ^ 2) ^ i :=
    summable_geometric_of_lt_one (by positivity) (pow_lt_one₀ hq0.le hq1 two_ne_zero)
  refine (h.mul_left (q ^ 2)).congr fun i => ?_
  ring

theorem summable_pow_odd (hq0 : 0 < q) (hq1 : q < 1) (w : ℝ) :
    Summable fun i : ℕ => w * q ^ (2 * i + 1) := by
  have h : Summable fun i : ℕ => (q ^ 2) ^ i :=
    summable_geometric_of_lt_one (by positivity) (pow_lt_one₀ hq0.le hq1 two_ne_zero)
  refine (h.mul_left (w * q)).congr fun i => ?_
  ring

 
theorem summable_zpow_mul_zpow_sq (hq0 : 0 < q) (hq1 : q < 1) {r : ℝ} (hr : 0 < r) :
    Summable fun m : ℤ => r ^ m * q ^ (m ^ 2) := by
  have key : ∀ r : ℝ, 0 < r → Summable fun n : ℕ => r ^ (n : ℤ) * q ^ ((n : ℤ) ^ 2) := by
    intro r hr
    have h1 : Tendsto (fun n : ℕ => r * q ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul r
    refine Summable.of_norm_bounded_eventually_nat summable_geometric_two ?_
    filter_upwards [h1.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)] with n hn
    have h2 : r ^ (n : ℤ) * q ^ ((n : ℤ) ^ 2) = (r * q ^ n) ^ n := by
      rw [mul_pow, ← pow_mul, ← pow_two, zpow_natCast]
      congr 1
    rw [h2, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by positivity) hn n
  refine Summable.of_nat_of_neg (key r hr) ((key r⁻¹ (inv_pos.2 hr)).congr fun n => ?_)
  rw [inv_zpow', neg_sq]

theorem evenProdInv_nonneg (hq0 : 0 < q) (hq1 : q < 1) (k : ℤ) : 0 ≤ evenProdInv q k := by
  rw [evenProdInv]
  split_ifs
  · exact inv_nonneg.2 (evenProd_pos hq0 hq1 _).le
  · exact le_rfl

theorem evenProd_le_one (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) : evenProd q n ≤ 1 :=
  prod_le_one₀ (fun i _ => sub_nonneg.2 (pow_lt_one_of_even hq0 hq1 i).le)
    fun _ _ => sub_le_self _ (by positivity)



theorem tendsto_evenProd_mul_oddProd (hq0 : 0 < q) (hq1 : q < 1) {s : ℝ} (hs : s ≠ 0) :
    Tendsto (fun N => evenProd q N * oddProd q s N) atTop
      (𝓝 (∑' m : ℤ, s ^ m * q ^ (m ^ 2))) := by
  obtain ⟨c, hc, hlim, hle⟩ := exists_tendsto_prod_one_sub (summable_pow_even hq0 hq1)
    (fun i => by positivity) (pow_lt_one_of_even hq0 hq1)
  have hD : Tendsto (evenProd q) atTop (𝓝 c) := hlim
  have hDc : ∀ n, c ≤ evenProd q n := hle
  have hE : ∀ k : ℤ, evenProdInv q k ≤ c⁻¹ := fun k => by
    rw [evenProdInv]
    split_ifs
    · exact inv_anti₀ hc (hDc _)
    · exact (inv_pos.2 hc).le
  have hEt : ∀ {f : ℕ → ℤ}, Tendsto f atTop atTop →
      Tendsto (fun N => evenProdInv q (f N)) atTop (𝓝 c⁻¹) := fun {f} hf => by
    have h0 : Tendsto (fun N => (f N).toNat) atTop atTop :=
      tendsto_atTop.2 fun b => (hf.eventually_ge_atTop (b : ℤ)).mono fun N hN => by omega
    have h1 : Tendsto (fun N => (evenProd q (f N).toNat)⁻¹) atTop (𝓝 c⁻¹) :=
      (hD.comp h0).inv₀ hc.ne'
    refine h1.congr' ?_
    filter_upwards [hf.eventually_ge_atTop 0] with N hN
    rw [evenProdInv, ite_eq_left hN]
  have h1 : Tendsto (fun N : ℕ => ∑' m : ℤ, s ^ m * q ^ (m ^ 2) * tripleCoeff q N m) atTop
      (𝓝 (∑' m : ℤ, s ^ m * q ^ (m ^ 2) * (c * c⁻¹ * c⁻¹))) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun m : ℤ => |s| ^ m * q ^ (m ^ 2) * (1 * c⁻¹ * c⁻¹))
      ((summable_zpow_mul_zpow_sq hq0 hq1 (abs_pos.2 hs)).mul_right _) (fun m => ?_)
      (Eventually.of_forall fun N m => ?_)
    · refine Tendsto.const_mul _ (((hD.comp ?_).mul (hEt ?_)).mul (hEt ?_))
      · exact tendsto_id.const_mul_atTop' two_pos
      · exact tendsto_atTop_add_const_right _ (-m) tendsto_natCast_atTop_atTop
      · exact tendsto_atTop_add_const_right _ m tendsto_natCast_atTop_atTop
    · rw [norm_mul, norm_mul, norm_zpow, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (zpow_pos hq0 _), tripleCoeff, Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (mul_nonneg (evenProd_pos hq0 hq1 _).le (evenProdInv_nonneg hq0 hq1 _))
            (evenProdInv_nonneg hq0 hq1 _))]
      have h2 := evenProdInv_nonneg hq0 hq1 ((N : ℤ) - m)
      have h3 := evenProdInv_nonneg hq0 hq1 ((N : ℤ) + m)
      have h4 := evenProd_le_one hq0 hq1 (2 * N)
      have h5 := (evenProd_pos hq0 hq1 (2 * N)).le
      have h6 := inv_pos.2 hc
      gcongr
      · exact hE _
      · exact hE _
  have h2 := hD.mul h1
  rw [tsum_mul_right, mul_inv_cancel₀ hc.ne', one_mul, mul_comm c, inv_mul_cancel_right₀ hc.ne']
    at h2
  refine h2.congr fun N => ?_
  rw [(hasSum_oddProd hq0 hq1 hs N).tsum_eq]



theorem tsum_neg_zpow_mem_Ioo (hq0 : 0 < q) (hq1 : q < 1) {w : ℝ} (hw : 0 < w) (h1 : w * q < 1)
    (h2 : w⁻¹ * q < 1) : ∑' m : ℤ, (-w) ^ m * q ^ (m ^ 2) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hodd : ∀ {v : ℝ}, 0 < v → v * q < 1 → ∀ i : ℕ, v * q ^ (2 * i + 1) < 1 :=
    fun {v} hv hvq i => by
      refine lt_of_le_of_lt ?_ hvq
      rw [pow_succ]
      have h3 : q ^ (2 * i) ≤ 1 := pow_le_one₀ hq0.le hq1.le
      have h4 : q ^ (2 * i) * q ≤ 1 * q := by gcongr
      calc v * (q ^ (2 * i) * q) ≤ v * (1 * q) := by gcongr
        _ = v * q := by rw [one_mul]
  obtain ⟨c, hc, hclim, hcle⟩ := exists_tendsto_prod_one_sub (summable_pow_even hq0 hq1)
    (fun i => by positivity) (pow_lt_one_of_even hq0 hq1)
  obtain ⟨c₁, hc₁, hlim₁, hle₁⟩ := exists_tendsto_prod_one_sub (summable_pow_odd hq0 hq1 w)
    (fun i => by positivity) (hodd hw h1)
  obtain ⟨c₂, hc₂, hlim₂, hle₂⟩ := exists_tendsto_prod_one_sub (summable_pow_odd hq0 hq1 w⁻¹)
    (fun i => by positivity) (hodd (inv_pos.2 hw) h2)
  have h3 := tendsto_evenProd_mul_oddProd hq0 hq1 (neg_ne_zero.2 hw.ne')
  have h4 : ∀ N, oddProd q (-w) N = (∏ i ∈ range N, (1 - w * q ^ (2 * i + 1))) *
      ∏ i ∈ range N, (1 - w⁻¹ * q ^ (2 * i + 1)) := fun N => by
    rw [oddProd, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [inv_neg]
    ring
  simp only [h4] at h3
  have h9 : Tendsto (evenProd q) atTop (𝓝 c) := hclim
  rw [tendsto_nhds_unique h3 (h9.mul (hlim₁.mul hlim₂))]
  have h5 : c < 1 := by
    refine (hcle 1).trans_lt ?_
    rw [prod_range_one]
    exact sub_lt_self _ (by positivity)
  have h6 : c₁ ≤ 1 := by simpa using hle₁ 0
  have h7 : c₂ ≤ 1 := by simpa using hle₂ 0
  refine ⟨by positivity, ?_⟩
  have h8 : c₁ * c₂ ≤ 1 := (mul_le_of_le_one_left hc₂.le h6).trans h7
  calc c * (c₁ * c₂) ≤ c * 1 := by gcongr
    _ < 1 := by rwa [mul_one]

end CovarianceLoss.GaussianInterval

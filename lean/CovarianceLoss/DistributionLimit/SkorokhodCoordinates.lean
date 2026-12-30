import CovarianceLoss.GaussianInterval.SkorokhodPath













namespace CovarianceLoss.DistributionLimit

open MeasureTheory Set Filter unitInterval
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

section Floor

 
noncomputable def floorIndex (k : ℕ) (t : I) : ℕ := ⌊(k : ℝ) * t⌋₊

theorem floorIndex_le (k : ℕ) (t : I) : floorIndex k t ≤ k := by
  refine Nat.floor_le_of_le ?_
  exact mul_le_of_le_one_right (Nat.cast_nonneg k) t.2.2

theorem isCadlag_floorIndex (k : ℕ) : IsCadlag (floorIndex k) := by
  refine isCadlag_of_monotone (fun t u htu => Nat.floor_mono ?_) fun t => ?_
  · exact mul_le_mul_of_nonneg_left htu (Nat.cast_nonneg k)
  · have h1 : ∀ᶠ u : I in 𝓝[>] t, (k : ℝ) * t ≤ k * u := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact mul_le_mul_of_nonneg_left (le_of_lt hu) (Nat.cast_nonneg k)
    exact eventually_floor_eq (ψ := fun u : I => (k : ℝ) * u) h1
      (by fun_prop : Continuous fun u : I => (k : ℝ) * u).continuousWithinAt



noncomputable def floorPath (k : ℕ) (f : SkorokhodSpace) : SkorokhodSpace :=
  stepPath (floorIndex k) (isCadlag_floorIndex k) fun j => f (gridPoint k j)

theorem floorPath_apply (k : ℕ) (f : SkorokhodSpace) (t : I) :
    floorPath k f t = f (gridPoint k (floorIndex k t)) :=
  rfl

end Floor

section TimeChange

variable {f : I → ℝ} {ε : ℝ}




def Reachable (f : I → ℝ) (ε : ℝ) (y : I) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∃ l : ℝ → ℝ, StrictMonoOn l (Icc 0 (y : ℝ)) ∧ ContinuousOn l (Icc 0 (y : ℝ)) ∧
    l 0 = 0 ∧ l y = ⌈(k : ℝ) * y⌉₊ / k ∧ (∀ t ∈ Icc 0 (y : ℝ), |l t - t| ≤ 1 / k) ∧
    ∀ t : I, t < y → |f (gridPoint k ⌊(k : ℝ) * l t⌋₊) - f t| ≤ ε

theorem reachable_zero : Reachable f ε 0 := by
  refine Eventually.of_forall fun k => ⟨id, strictMonoOn_id, continuousOn_id, rfl, ?_,
    fun t _ => ?_, fun t ht => absurd ht (not_lt.2 t.2.1)⟩
  · simp
  · rw [id, sub_self, abs_zero]
    positivity

 
theorem Reachable.step {x y : I} (h : Reachable f ε x) (hxy : x < y)
    (hosc : ∀ s ∈ Ico x y, ∀ t ∈ Ico x y, |f s - f t| ≤ ε) : Reachable f ε y := by
  have hxy' : (x : ℝ) < y := hxy
  have hx0 : 0 ≤ (x : ℝ) := x.2.1
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ((y : ℝ) - x))
  filter_upwards [h, eventually_ge_atTop (max N 1)] with k ⟨l, hmono, hcont, hl0, hlx, hdist, hf⟩ hk
  have hk0 : 0 < k := (le_max_right N 1).trans hk
  have hkr : (0 : ℝ) < k := Nat.cast_pos.2 hk0
  have hkd : 1 < k * ((y : ℝ) - x) := by
    have h1 : 1 / ((y : ℝ) - x) < k := hN.trans_le (Nat.cast_le.2 ((le_max_left N 1).trans hk))
    rwa [div_lt_iff₀ (sub_pos.2 hxy')] at h1
  set gx : ℝ := ⌈(k : ℝ) * x⌉₊ / k with hgx
  set gy : ℝ := ⌈(k : ℝ) * y⌉₊ / k with hgy
  have hcx1 := Nat.le_ceil ((k : ℝ) * x)
  have hcx2 := Nat.ceil_lt_add_one (mul_nonneg hkr.le hx0)
  have hcy1 := Nat.le_ceil ((k : ℝ) * y)
  have hcy2 := Nat.ceil_lt_add_one (mul_nonneg hkr.le y.2.1)
  have hgxy : gx < gy := by
    rw [hgx, hgy, div_lt_div_iff_of_pos_right hkr]
    linarith
  have hgx1 : (x : ℝ) ≤ gx := by rw [hgx, le_div_iff₀ hkr, mul_comm]; exact hcx1
  have hgx2 : gx ≤ x + 1 / k := by
    rw [hgx, div_le_iff₀ hkr, add_mul, one_div_mul_cancel hkr.ne', mul_comm (x : ℝ)]
    exact hcx2.le
  have hgy1 : (y : ℝ) ≤ gy := by rw [hgy, le_div_iff₀ hkr, mul_comm]; exact hcy1
  have hgy2 : gy ≤ y + 1 / k := by
    rw [hgy, div_le_iff₀ hkr, add_mul, one_div_mul_cancel hkr.ne', mul_comm (y : ℝ)]
    exact hcy2.le
  set ρ : ℝ := (gy - gx) / (y - x) with hρ
  have hd : 0 < (y : ℝ) - x := sub_pos.2 hxy'
  have hρ0 : 0 < ρ := div_pos (sub_pos.2 hgxy) hd
  have hρd : ρ * (y - x) = gy - gx := div_mul_cancel₀ _ hd.ne'
  let l' : ℝ → ℝ := fun t => if t ≤ x then l t else gx + ρ * (t - x)
  have hl1 {t : ℝ} (ht : t ≤ x) : l' t = l t := ite_eq_left ht
  have hl2 {t : ℝ} (ht : (x : ℝ) ≤ t) : l' t = gx + ρ * (t - x) := by
    rcases ht.eq_or_lt with h1 | h1
    · rw [← h1, hl1 le_rfl, hlx, sub_self, mul_zero, add_zero]
    · exact ite_eq_right (not_le.2 h1)
  refine ⟨l', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs t ht hst
    rcases le_total t x with h1 | h1
    · rw [hl1 h1, hl1 (hst.le.trans h1)]
      exact hmono ⟨hs.1, hst.le.trans h1⟩ ⟨ht.1, h1⟩ hst
    · rw [hl2 h1]
      rcases le_total s x with h2 | h2
      · rw [hl1 h2]
        rcases h2.eq_or_lt with h3 | h3
        · rw [h3, hlx]
          have : 0 < ρ * (t - x) := mul_pos hρ0 (by linarith)
          linarith
        · have h4 := hmono ⟨hs.1, h2⟩ ⟨hx0, le_rfl⟩ h3
          rw [hlx] at h4
          have : 0 ≤ ρ * (t - x) := mul_nonneg hρ0.le (by linarith)
          linarith
      · rw [hl2 h2]
        have := mul_lt_mul_of_pos_left (sub_lt_sub_right hst (x : ℝ)) hρ0
        linarith
  · have h1 : ContinuousOn l' (Icc 0 (x : ℝ)) := hcont.congr fun t ht => hl1 ht.2
    have h2 : ContinuousOn l' (Icc (x : ℝ) y) :=
      (by fun_prop : Continuous fun t : ℝ => gx + ρ * (t - x)).continuousOn.congr
        fun t ht => hl2 ht.1
    have h3 := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc hx0 hxy'.le] at h3
  · rw [hl1 hx0, hl0]
  · rw [hl2 hxy'.le, hρd]
    ring
  · intro t ht
    rcases le_total t x with h1 | h1
    · rw [hl1 h1]
      exact hdist t ⟨ht.1, h1⟩
    · rw [hl2 h1]
      set θ : ℝ := (t - x) / (y - x) with hθ
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hd.le
      have hθ1 : θ ≤ 1 := (div_le_one hd).2 (by linarith [ht.2])
      have h2 : gx + ρ * (t - x) - t = (1 - θ) * (gx - x) + θ * (gy - y) := by
        rw [hρ, hθ]
        field_simp
        ring
      rw [h2, abs_le]
      have h3 : 0 ≤ 1 / (k : ℝ) := by positivity
      constructor
      · have h4 : 0 ≤ (1 - θ) * (gx - x) + θ * (gy - y) :=
          add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hθ0 (by linarith))
        linarith
      · nlinarith [mul_le_mul_of_nonneg_left (by linarith : gx - x ≤ 1 / k)
          (by linarith : 0 ≤ 1 - θ), mul_le_mul_of_nonneg_left (by linarith : gy - y ≤ 1 / k) hθ0]
  · intro t hty
    have hty' : (t : ℝ) < y := hty
    rcases lt_or_ge t x with h1 | h1
    · rw [hl1 (le_of_lt h1 : (t : ℝ) ≤ x)]
      exact hf t h1
    · have h1' : (x : ℝ) ≤ t := h1
      rw [hl2 h1']
      set z : ℝ := gx + ρ * (t - x) with hz
      have hz1 : gx ≤ z := le_add_of_nonneg_right (mul_nonneg hρ0.le (by linarith))
      have hz2 : z < gy := by
        have h2 := mul_lt_mul_of_pos_left (sub_lt_sub_right hty' (x : ℝ)) hρ0
        rw [hρd] at h2
        linarith
      have hz3 : (⌈(k : ℝ) * x⌉₊ : ℝ) ≤ k * z := by
        rw [hgx, div_le_iff₀ hkr] at hz1
        linarith
      have hz4 : k * z < ⌈(k : ℝ) * y⌉₊ := by
        rw [hgy, lt_div_iff₀ hkr] at hz2
        linarith
      have hj1 : ⌈(k : ℝ) * x⌉₊ ≤ ⌊k * z⌋₊ := Nat.le_floor hz3
      have hj2 : ⌊k * z⌋₊ < ⌈(k : ℝ) * y⌉₊ := by
        refine (Nat.floor_lt (((Nat.cast_nonneg _).trans hz3))).2 hz4
      have hj3 : ⌊k * z⌋₊ ≤ k := by
        refine hj2.le.trans (Nat.ceil_le.2 (mul_le_of_le_one_right hkr.le y.2.2))
      have hj4 : (⌊k * z⌋₊ : ℝ) < k * y := Nat.lt_ceil.1 hj2
      refine hosc _ ⟨?_, ?_⟩ _ ⟨h1, hty⟩
      · refine Subtype.coe_le_coe.1 ?_
        rw [coe_gridPoint hj3, le_div_iff₀ hkr, mul_comm]
        exact hcx1.trans (Nat.cast_le.2 hj1)
      · refine Subtype.coe_lt_coe.1 ?_
        rw [coe_gridPoint hj3, div_lt_iff₀ hkr, mul_comm (y : ℝ)]
        exact hj4

 
theorem reachable_one (hf : IsCadlag f) (hε : 0 < ε) : Reachable f ε 1 := by
  set A : Set I := {y | Reachable f ε y} with hA
  have hA0 : (0 : I) ∈ A := reachable_zero
  obtain ⟨c, hc⟩ : ∃ c, IsLUB A c := ⟨sSup A, isLUB_sSup A⟩
  have hc1 : c ∈ A := by
    rcases (unitInterval.nonneg' (t := c)).eq_or_lt with h0 | h0
    · rwa [← h0]
    obtain ⟨L, hL⟩ := hf.tendsto_nhdsLT c
    have h1 : ∀ᶠ s in 𝓝[<] c, |f s - L| < ε / 2 := by
      have := Metric.tendsto_nhds.1 hL (ε / 2) (half_pos hε)
      simpa only [Real.dist_eq] using this
    obtain ⟨d, hd, h2⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h0).1 h1
    obtain ⟨x, hx, hdx⟩ := (lt_isLUB_iff hc).1 hd
    rcases (hc.1 hx).eq_or_lt with h3 | h3
    · rwa [← h3]
    refine Reachable.step hx h3 fun s hs t ht => ?_
    have h4 : |f s - L| < ε / 2 := h2 ⟨hdx.trans_le hs.1, hs.2⟩
    have h5 : |f t - L| < ε / 2 := h2 ⟨hdx.trans_le ht.1, ht.2⟩
    have h6 := abs_sub_le (f s) L (f t)
    rw [abs_sub_comm L] at h6
    linarith
  rcases (unitInterval.le_one' (t := c)).eq_or_lt with h1 | h1
  · rwa [← h1]
  exfalso
  have h2 : ∀ᶠ s in 𝓝[>] c, |f s - f c| < ε / 2 := by
    have := Metric.tendsto_nhds.1 (hf.isRightContinuous c).tendsto (ε / 2) (half_pos hε)
    simpa only [Real.dist_eq] using this
  obtain ⟨d, hd, h3⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' h1).1 h2
  have h4 : ∀ s ∈ Ico c d, |f s - f c| < ε / 2 := fun s hs => by
    rcases hs.1.eq_or_lt with h5 | h5
    · rw [← h5, sub_self, abs_zero]
      exact half_pos hε
    · exact h3 ⟨h5, hs.2⟩
  have h5 : d ∈ A := Reachable.step hc1 hd fun s hs t ht => by
    have h6 := abs_sub_le (f s) (f c) (f t)
    rw [abs_sub_comm (f c)] at h6
    linarith [h4 s hs, h4 t ht]
  exact absurd (hc.1 h5) (not_le.2 hd)

 
theorem tendsto_floorPath (f : SkorokhodSpace) :
    Tendsto (fun k => floorPath k f) atTop (𝓝 f) := by
  refine EMetric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η < ε := by
    obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    exact ⟨δ, by exact_mod_cast hδ, by rwa [ENNReal.ofReal_coe_nnreal]⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  filter_upwards [reachable_one f.isCadlag hη, eventually_ge_atTop (max N 1)] with k
    ⟨l, hmono, hcont, hl0, hl1, hdist, hf⟩ hk
  have hk0 : 0 < k := (le_max_right N 1).trans hk
  have hkr : (0 : ℝ) < k := Nat.cast_pos.2 hk0
  have hkη : 1 / (k : ℝ) ≤ η := by
    rw [div_le_iff₀ hkr]
    have h1 : 1 / η < k := hN.trans_le (Nat.cast_le.2 ((le_max_left N 1).trans hk))
    rw [div_lt_iff₀ hη] at h1
    linarith
  have hl1' : l 1 = 1 := by
    have h1 : ((1 : I) : ℝ) = 1 := rfl
    rw [h1, mul_one, Nat.ceil_natCast, div_self hkr.ne'] at hl1
    exact hl1
  have hmem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : l t ∈ Icc (0 : ℝ) 1 := by
    constructor
    · rw [← hl0]
      exact hmono.monotoneOn ⟨le_rfl, zero_le_one⟩ ht ht.1
    · rw [← hl1']
      exact hmono.monotoneOn ht ⟨zero_le_one, le_rfl⟩ ht.2
  let e : I → I := fun t => ⟨l t, hmem t.2⟩
  have he : StrictMono e := fun s t hst => Subtype.coe_lt_coe.1 (hmono s.2 t.2 hst)
  have hes : Function.Surjective e := fun y => by
    have h1 := intermediate_value_Icc zero_le_one hcont
    rw [hl0, hl1'] at h1
    obtain ⟨t, ht, hty⟩ := h1 y.2
    exact ⟨⟨t, ht⟩, Subtype.ext hty⟩
  let L : I ≃o I := he.orderIsoOfSurjective e hes
  have hL (t : I) : (L t : ℝ) = l t := rfl
  refine (iInf_le _ L).trans_lt (lt_of_le_of_lt (max_le (iSup_le fun t => ?_)
    (iSup_le fun t => ?_)) hηε)
  · rw [edist_dist, Subtype.dist_eq, Real.dist_eq, hL]
    exact ENNReal.ofReal_le_ofReal ((hdist t t.2).trans hkη)
  · rw [edist_dist, Real.dist_eq, floorPath_apply, floorIndex, hL]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases (unitInterval.le_one' (t := t)).eq_or_lt with h1 | h1
    · have h2 : gridPoint k ⌊(k : ℝ) * l t⌋₊ = t := by
        refine Subtype.ext ?_
        rw [h1, Set.Icc.coe_one, hl1', mul_one, Nat.floor_natCast, coe_gridPoint le_rfl,
          div_self hkr.ne']
      rw [h2, sub_self, abs_zero]
      exact hη.le
    · exact hf t h1

end TimeChange

section Measurable

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_floorPath {F : Ω → SkorokhodSpace} (hF : ∀ t, Measurable fun ω => F ω t)
    (k : ℕ) : Measurable fun ω => floorPath k (F ω) :=
  measurable_stepPath (isCadlag_floorIndex k) (floorIndex_le k) fun _ => hF _

 
theorem measurable_of_coordinates {F : Ω → SkorokhodSpace} (hF : ∀ t, Measurable fun ω => F ω t) :
    Measurable F :=
  measurable_of_tendsto_metrizable (measurable_floorPath hF)
    (tendsto_pi_nhds.2 fun ω => tendsto_floorPath (F ω))

end Measurable

end CovarianceLoss.DistributionLimit

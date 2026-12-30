import CovarianceLoss.GaussianInterval.SkorokhodPath
import CovarianceLoss.GaussianInterval.StoppedFunctional












namespace CovarianceLoss.SparseBarriers

open CovarianceLoss.GaussianInterval
open Set Filter unitInterval
open scoped Topology

section Clock

variable {s : ℝ}

 
noncomputable def clockPoint (s : ℝ) (k : ℕ) : I :=
  projIcc 0 1 zero_le_one ((k : ℝ) / (s + k))

theorem coe_clockPoint (hs : 0 < s) (k : ℕ) : (clockPoint s k : ℝ) = k / (s + k) := by
  have h1 : (0 : ℝ) < s + k := by positivity
  rw [clockPoint, projIcc_of_mem zero_le_one
    ⟨by positivity, (div_le_one h1).2 (by linarith)⟩]

theorem monotone_clockPoint (hs : 0 < s) : Monotone (clockPoint s) := fun i j hij => by
  rw [← Subtype.coe_le_coe, coe_clockPoint hs, coe_clockPoint hs]
  exact (div_add_le_iff hs).2 hij

theorem clockPoint_succ_le (hs : 0 < s) (k : ℕ) :
    (clockPoint s (k + 1) : ℝ) ≤ clockPoint s k + 1 / (s + 1) := by
  have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : (0 : ℝ) < s + k := by positivity
  have h2 : (0 : ℝ) < s + (k + 1) := by positivity
  rw [coe_clockPoint hs, coe_clockPoint hs, ← sub_le_iff_le_add', Nat.cast_succ,
    div_sub_div _ _ h2.ne' h1.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg h0 hs.le, mul_nonneg h0 h0]

theorem dist_clockPoint_succ_le (hs : 0 < s) (k : ℕ) :
    dist (clockPoint s (k + 1)) (clockPoint s k) ≤ 1 / (s + 1) := by
  rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg
    (sub_nonneg.2 (Subtype.coe_le_coe.2 (monotone_clockPoint hs k.le_succ)))]
  linarith [clockPoint_succ_le hs k]

 
theorem exists_clockPoint (hs : 0 < s) {u : I} (hu : u < 1) :
    ∃ k, clockPoint s k ≤ u ∧ dist (clockPoint s k) u ≤ 1 / (s + 1) := by
  have h1 : (0 : ℝ) < 1 - u := sub_pos.2 hu
  have h0 : (0 : ℝ) ≤ u := u.2.1
  set k := ⌊s * u / (1 - u)⌋₊ with hk
  have h2 : (k : ℝ) ≤ s * u / (1 - u) := Nat.floor_le (by positivity)
  have h3 : s * u / (1 - u) < k + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ h1] at h2
  rw [div_lt_iff₀ h1] at h3
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h4 : clockPoint s k ≤ u := by
    rw [← Subtype.coe_le_coe, coe_clockPoint hs, div_le_iff₀ (by positivity)]
    linarith
  have h5 : (u : ℝ) < clockPoint s (k + 1) := by
    rw [coe_clockPoint hs, lt_div_iff₀ (by positivity), Nat.cast_succ]
    linarith
  refine ⟨k, h4, ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 h4))]
  linarith [clockPoint_succ_le hs k]



theorem exists_first_clockPoint (hs : 0 < s) {u : I} (hu : u < 1) :
    ∃ k, u ≤ clockPoint s k ∧ (∀ j < k, clockPoint s j < u) ∧
      (clockPoint s k : ℝ) ≤ u + 1 / (s + 1) := by
  classical
  have h1 : (0 : ℝ) < 1 - u := sub_pos.2 hu
  have hex : ∃ k, u ≤ clockPoint s k := by
    refine ⟨⌈s * u / (1 - u)⌉₊, ?_⟩
    have h2 := Nat.le_ceil (s * u / (1 - u) : ℝ)
    rw [div_le_iff₀ h1] at h2
    rw [← Subtype.coe_le_coe, coe_clockPoint hs, le_div_iff₀ (by positivity)]
    linarith
  refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj => not_le.1 (Nat.find_min hex hj), ?_⟩
  rcases h2 : Nat.find hex with - | j
  · rw [coe_clockPoint hs, Nat.cast_zero, zero_div]
    exact add_nonneg u.2.1 (by positivity)
  · have h3 : clockPoint s j < u := not_le.1 (Nat.find_min hex (h2 ▸ j.lt_succ_self))
    have h4 : (clockPoint s j : ℝ) < u := Subtype.coe_lt_coe.2 h3
    linarith [clockPoint_succ_le hs j]

end Clock

section Meets

variable {K : Set ℝ} {c s : ℝ} {x : ℕ → ℝ} {l : ℝ}



def Meets (K : Set ℝ) (c s : ℝ) (x : ℕ → ℝ) (k : ℕ) : Prop :=
  c ≤ k / (s + k) ∧ (uIcc (x k) (x (k + 1)) ∩ K).Nonempty

open Classical in
 
noncomputable def barrierValue (K : Set ℝ) (c s : ℝ) (x : ℕ → ℝ) (l : ℝ) : ℝ :=
  if h : ∃ k, Meets K c s x k then x (Nat.find h + 1) else l

open Classical in
 
noncomputable def barrierTime (K : Set ℝ) (c s : ℝ) (x : ℕ → ℝ) : I :=
  if h : ∃ k, Meets K c s x k then clockPoint s (Nat.find h + 1) else 1

theorem barrierValue_clockPoint (K : Set ℝ) (c s : ℝ) (f : I → ℝ) :
    barrierValue K c s (fun k => f (clockPoint s k)) (f 1) =
      f (barrierTime K c s fun k => f (clockPoint s k)) := by
  by_cases h : ∃ k, Meets K c s (fun k => f (clockPoint s k)) k
  · rw [barrierValue, barrierTime, dite_eq_left h, dite_eq_left h]
  · rw [barrierValue, barrierTime, dite_eq_right h, dite_eq_right h]

 
theorem exists_mem_uIcc_of_not_iff {κ : ℝ} {m n : ℕ} (hmn : m ≤ n)
    (h : ¬(κ < x m ↔ κ < x n)) : ∃ k, m ≤ k ∧ k < n ∧ κ ∈ uIcc (x k) (x (k + 1)) := by
  by_contra hc
  push Not at hc
  refine h ?_
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    refine (by_contra fun h1 => h1 (ih h1 fun k hk hkn =>
      hc k hk (hkn.trans n.lt_succ_self))).trans ?_
    have h2 := hc n hmn n.lt_succ_self
    rw [mem_uIcc] at h2
    push Not at h2
    constructor
    · intro h3
      by_contra h4
      exact absurd h3 (not_lt.2 (h2.2 (not_lt.1 h4)).le)
    · intro h3
      by_contra h4
      exact absurd h3 (not_lt.2 (h2.1 (not_lt.1 h4)).le)

end Meets

section Limit

variable {ι : Type*} {p : Filter ι} {K : Set ℝ} {c : ℝ} {β : I → ℝ} {T : I} {s : ι → ℝ}
  {F : ι → I → ℝ}

theorem eventually_mesh (hs : Tendsto s p atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in p, 0 < s i ∧ 1 / (s i + 1) < δ := by
  have h1 : Tendsto (fun i => 1 / (s i + 1)) p (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_atTop_add_const_right _ _ hs)
  exact (hs.eventually_gt_atTop 0).and (h1.eventually_lt_const hδ)



theorem eventually_not_meets (hK : IsClosed K) (hβ : Continuous β) {u : I}
    (h : ∀ t : I, c ≤ t → t ≤ u → β t ∉ K) (hs : Tendsto s p atTop)
    (hF : TendstoUniformly F β p) :
    ∀ᶠ i in p, ∀ k, clockPoint (s i) k ≤ u →
      ¬Meets K c (s i) (fun k => F i (clockPoint (s i) k)) k := by
  have hC : IsCompact {t : I | c ≤ t ∧ t ≤ u} :=
    ((isClosed_le continuous_const continuous_subtypeVal).inter
      (isClosed_le continuous_id continuous_const)).isCompact
  have hd : Disjoint (β '' {t : I | c ≤ t ∧ t ≤ u}) K := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht.1 ht.2
  obtain ⟨δ, hδ, hdis⟩ := hd.exists_thickenings (hC.image hβ) hK
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hβ) (δ / 2) (half_pos hδ)
  filter_upwards [eventually_mesh hs hη, Metric.tendstoUniformly_iff.1 hF (δ / 2) (half_pos hδ)]
    with i hi hFi k hk hm
  obtain ⟨hck, w, hw, hwK⟩ := hm
  rw [← coe_clockPoint hi.1] at hck
  have h1 : dist (F i (clockPoint (s i) k)) (β (clockPoint (s i) k)) < δ := by
    rw [dist_comm]
    exact (hFi _).trans (half_lt_self hδ)
  have h2 : dist (F i (clockPoint (s i) (k + 1))) (β (clockPoint (s i) k)) < δ := by
    have h3 := hu ((dist_clockPoint_succ_le hi.1 k).trans_lt hi.2)
    have h4 := hFi (clockPoint (s i) (k + 1))
    rw [dist_comm] at h4
    linarith [dist_triangle (F i (clockPoint (s i) (k + 1))) (β (clockPoint (s i) (k + 1)))
      (β (clockPoint (s i) k))]
  have h3 : w ∈ Metric.ball (β (clockPoint (s i) k)) δ :=
    (convex_ball _ _).ordConnected.uIcc_subset (Metric.mem_ball.2 h1) (Metric.mem_ball.2 h2) hw
  exact Set.disjoint_left.1 hdis
    (Metric.mem_thickening_iff.2 ⟨_, ⟨_, ⟨hck, hk⟩, rfl⟩, Metric.mem_ball.1 h3⟩)
    (Metric.self_subset_thickening hδ K hwK)



theorem eventually_exists_meets (hβ : Continuous β) (hcT : c ≤ T) (hT : β T ∈ K)
    (hx : ∀ v, T < v → (∃ u ∈ Ioo T v, β T < β u) ∧ ∃ u ∈ Ioo T v, β u < β T)
    (hs : Tendsto s p atTop) (hF : TendstoUniformly F β p) {v : I} (hv : T < v) :
    ∀ᶠ i in p, ∃ k, Meets K c (s i) (fun k => F i (clockPoint (s i) k)) k ∧
      clockPoint (s i) (k + 1) < v := by
  obtain ⟨⟨u₁, hu₁, h1⟩, u₂, hu₂, h2⟩ := hx v hv
  have hu₁1 : u₁ < 1 := hu₁.2.trans_le le_one'
  have hu₂1 : u₂ < 1 := hu₂.2.trans_le le_one'
  set ε := min (β u₁ - β T) (β T - β u₂) with hε
  have hε0 : 0 < ε := lt_min (sub_pos.2 h1) (sub_pos.2 h2)
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hβ) (ε / 2) (half_pos hε0)
  have hd : (0 : ℝ) < min ((u₁ : ℝ) - T) ((u₂ : ℝ) - T) :=
    lt_min (sub_pos.2 hu₁.1) (sub_pos.2 hu₂.1)
  filter_upwards [eventually_mesh hs (lt_min hη hd),
    Metric.tendstoUniformly_iff.1 hF (ε / 2) (half_pos hε0)] with i hi hFi
  have hmesh := lt_min_iff.1 hi.2
  have hmesh2 := lt_min_iff.1 hmesh.2
  have hval {k : ℕ} {u : I} (hk : dist (clockPoint (s i) k) u ≤ 1 / (s i + 1)) :
      |F i (clockPoint (s i) k) - β u| < ε := by
    have h3 := hu (hk.trans_lt hmesh.1)
    have h4 := hFi (clockPoint (s i) k)
    rw [dist_comm] at h4
    rw [← Real.dist_eq]
    linarith [dist_triangle (F i (clockPoint (s i) k)) (β (clockPoint (s i) k)) (β u)]
  have hafter {k : ℕ} {u : I} (hk : dist (clockPoint (s i) k) u ≤ 1 / (s i + 1))
      (hTu : 1 / (s i + 1) < (u : ℝ) - T) : T < clockPoint (s i) k := by
    rw [Subtype.dist_eq, Real.dist_eq] at hk
    rw [← Subtype.coe_lt_coe]
    linarith [(abs_le.1 hk).1]
  obtain ⟨k₁, hk₁, hk₁'⟩ := exists_clockPoint hi.1 hu₁1
  obtain ⟨k₂, hk₂, hk₂'⟩ := exists_clockPoint hi.1 hu₂1
  have h3 : β T < F i (clockPoint (s i) k₁) := by
    linarith [(abs_lt.1 (hval hk₁')).1, min_le_left (β u₁ - β T) (β T - β u₂)]
  have h4 : F i (clockPoint (s i) k₂) < β T := by
    linarith [(abs_lt.1 (hval hk₂')).2, min_le_right (β u₁ - β T) (β T - β u₂)]
  have h5 : T < clockPoint (s i) k₁ := hafter hk₁' hmesh2.1
  have h6 : T < clockPoint (s i) k₂ := hafter hk₂' hmesh2.2
  have hmono := monotone_clockPoint hi.1
  have hfin {m n : ℕ} (hmn : m ≤ n) (hm : T < clockPoint (s i) m) (hn : clockPoint (s i) n < v)
      (h7 : ¬(β T < F i (clockPoint (s i) m) ↔ β T < F i (clockPoint (s i) n))) :
      ∃ k, Meets K c (s i) (fun k => F i (clockPoint (s i) k)) k ∧
        clockPoint (s i) (k + 1) < v := by
    obtain ⟨k, hk, hkn, h8⟩ := exists_mem_uIcc_of_not_iff
      (x := fun k => F i (clockPoint (s i) k)) hmn h7
    refine ⟨k, ⟨?_, _, h8, hT⟩, (hmono (Nat.succ_le_of_lt hkn)).trans_lt hn⟩
    rw [← coe_clockPoint hi.1]
    exact hcT.trans (Subtype.coe_le_coe.2 (hm.le.trans (hmono hk)))
  rcases le_total k₁ k₂ with hk | hk
  · exact hfin hk h5 (hk₂.trans_lt hu₂.2) fun h7 => lt_asymm h4 (h7.1 h3)
  · exact hfin hk h6 (hk₁.trans_lt hu₁.2) fun h7 => lt_asymm h4 (h7.2 h3)



theorem tendsto_barrierTime (hK : IsClosed K) (hβ : Continuous β) (hcT : c ≤ T)
    (hbefore : ∀ t : I, c ≤ t → t < T → β t ∉ K)
    (hafter : T < 1 → β T ∈ K ∧
      ∀ v, T < v → (∃ u ∈ Ioo T v, β T < β u) ∧ ∃ u ∈ Ioo T v, β u < β T)
    (hs : Tendsto s p atTop) (hF : TendstoUniformly F β p) :
    Tendsto (fun i => barrierTime K c (s i) fun k => F i (clockPoint (s i) k)) p (𝓝 T) := by
  classical
  refine tendsto_order.2 ⟨fun u hu => ?_, fun v hv => ?_⟩
  · filter_upwards [eventually_not_meets hK hβ (u := u)
      (fun t h1 h2 => hbefore t h1 (h2.trans_lt hu)) hs hF, hs.eventually_gt_atTop 0] with i hi hsi
    by_cases h : ∃ k, Meets K c (s i) (fun k => F i (clockPoint (s i) k)) k
    · rw [barrierTime, dite_eq_left h]
      refine lt_of_lt_of_le (not_le.1 fun h1 => hi _ h1 (Nat.find_spec h))
        (monotone_clockPoint hsi (Nat.le_succ _))
    · rw [barrierTime, dite_eq_right h]
      exact hu.trans_le le_one'
  · obtain ⟨hT, hx⟩ := hafter (hv.trans_le le_one')
    filter_upwards [eventually_exists_meets hβ hcT hT hx hs hF hv, hs.eventually_gt_atTop 0]
      with i hi hsi
    obtain ⟨k, hk, hkv⟩ := hi
    have h : ∃ k, Meets K c (s i) (fun k => F i (clockPoint (s i) k)) k := ⟨k, hk⟩
    rw [barrierTime, dite_eq_left h]
    exact (monotone_clockPoint hsi (Nat.succ_le_succ (Nat.find_min' h hk))).trans_lt hkv

 
theorem tendsto_barrierValue (hK : IsClosed K) (hβ : Continuous β) (hcT : c ≤ T)
    (hbefore : ∀ t : I, c ≤ t → t < T → β t ∉ K)
    (hafter : T < 1 → β T ∈ K ∧
      ∀ v, T < v → (∃ u ∈ Ioo T v, β T < β u) ∧ ∃ u ∈ Ioo T v, β u < β T)
    (hs : Tendsto s p atTop) (hF : TendstoUniformly F β p) :
    Tendsto (fun i => barrierValue K c (s i) (fun k => F i (clockPoint (s i) k)) (F i 1)) p
      (𝓝 (β T)) := by
  simp only [barrierValue_clockPoint]
  exact hF.tendsto_comp hβ.continuousAt (tendsto_barrierTime hK hβ hcT hbefore hafter hs hF)

end Limit

end CovarianceLoss.SparseBarriers

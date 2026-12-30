import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Sequences















namespace CovarianceLoss.FixedPartition

open Set Filter
open scoped Topology



theorem eventually_forall_abs_sub_le_of_antitoneOn {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℝ}
    (hF : ∀ i, AntitoneOn (F i) (Ioo 0 1)) (h0 : ∀ i α, 0 ≤ F i α) (h1 : ∀ i α, F i α ≤ 1)
    (hlim : ∀ α ∈ Ioo (0 : ℝ) 1, Tendsto (fun i => F i α) l (𝓝 (1 - α))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ α ∈ Ioo (0 : ℝ) 1, |F i α - (1 - α)| ≤ ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
  have hM0 : (0 : ℝ) < M := (by positivity : (0 : ℝ) < 2 / ε).trans hM
  set δ : ℝ := (M : ℝ)⁻¹ with hδ
  have hδ0 : 0 < δ := inv_pos.2 hM0
  have hMδ : (M : ℝ) * δ = 1 := mul_inv_cancel₀ hM0.ne'
  have hδε : δ ≤ ε / 2 := by
    rw [div_lt_iff₀ hε] at hM
    rw [hδ, inv_le_iff_one_le_mul₀ hM0]
    linarith
  have hgrid : ∀ᶠ i in l, ∀ j ∈ Finset.Ico 1 M, |F i (j * δ) - (1 - j * δ)| < ε / 2 := by
    refine (Filter.eventually_all_finset _).2 fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have h2 : (1 : ℝ) ≤ j := by exact_mod_cast hj.1
    have h3 : (j : ℝ) + 1 ≤ M := by exact_mod_cast hj.2
    have h4 : (j : ℝ) * δ ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by nlinarith⟩
    exact (Metric.tendsto_nhds.1 (hlim _ h4) _ (half_pos hε)).mono fun i hi => by
      rwa [Real.dist_eq] at hi
  filter_upwards [hgrid] with i hi α hα
  set j : ℕ := ⌊α * M⌋₊ with hj
  have hαM : 0 ≤ α * M := mul_nonneg hα.1.le hM0.le
  have h2 : (j : ℝ) ≤ α * M := Nat.floor_le hαM
  have h3 : α * M < j + 1 := Nat.lt_floor_add_one _
  have h4 : j < M := by
    have h5 : (j : ℝ) < M := h2.trans_lt (by nlinarith [hα.2])
    exact_mod_cast h5
  have h5 : (j : ℝ) * δ ≤ α := by
    have h6 := mul_le_mul_of_nonneg_right h2 hδ0.le
    rwa [mul_assoc, hMδ, mul_one] at h6
  have h6 : α < (j + 1) * δ := by
    have h7 := mul_lt_mul_of_pos_right h3 hδ0
    rwa [mul_assoc, hMδ, mul_one] at h7
  rw [abs_le]
  constructor
  · rcases Nat.lt_or_ge (j + 1) M with h7 | h7
    · have h8 : ((j + 1 : ℕ) : ℝ) * δ ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨by positivity, ?_⟩
        rw [← hMδ]
        exact mul_lt_mul_of_pos_right (by exact_mod_cast h7) hδ0
      have h9 := hi (j + 1) (Finset.mem_Ico.2 ⟨Nat.succ_pos j, h7⟩)
      have h10 := hF i hα h8 (by push_cast; exact h6.le)
      rw [abs_lt] at h9
      push_cast at h9 h10
      linarith [h9.1]
    · have h8 : (M : ℝ) = j + 1 := by exact_mod_cast le_antisymm h7 h4
      have h9 : (j : ℝ) * δ + δ = 1 := by rw [← hMδ, h8]; ring
      linarith [h0 i α]
  · rcases Nat.eq_zero_or_pos j with h7 | h7
    · rw [h7, Nat.cast_zero, zero_add, one_mul] at h6
      linarith [h1 i α]
    · have h8 : (j : ℝ) * δ ∈ Ioo (0 : ℝ) 1 :=
        ⟨mul_pos (by exact_mod_cast h7) hδ0, h5.trans_lt hα.2⟩
      have h9 := hi j (Finset.mem_Ico.2 ⟨h7, h4⟩)
      have h10 := hF i h8 hα h5
      rw [abs_lt] at h9
      linarith [h9.2]

 
theorem exists_tendsto_section {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧ ∀ k, κ (φ k) = k := by
  have hex (n : ℕ) : ∃ k, n ≤ φ k := ⟨n, hφ.le_apply⟩
  refine ⟨fun n => Nat.find (hex n), ?_, fun k => ?_⟩
  · refine tendsto_atTop.2 fun K => ?_
    filter_upwards [eventually_gt_atTop (φ K)] with n hn
    by_contra h
    rw [not_le] at h
    exact absurd (hn.trans_le (Nat.find_spec (hex n))) (not_lt.2 (hφ.monotone h.le))
  · refine le_antisymm (Nat.find_min' _ le_rfl) ?_
    exact hφ.le_iff_le.1 (Nat.find_spec (hex (φ k)))




theorem eventually_forall_abs_lt_of_sequences {ι : Type*} {S : Set ι} {V : ι → ℝ} {C : Set ℝ}
    (hC : IsCompact C) (hV : ∀ i ∈ S, V i ∈ C) {F : ℕ → ι → ℝ}
    (h : ∀ R : ℕ → ι, (∀ n, R n ∈ S) → ∀ v ∈ C, Tendsto (fun n => V (R n)) atTop (𝓝 v) →
      Tendsto (fun n => F n (R n)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i ∈ S, |F n i| < ε := by
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hcon
  have h1 (k : ℕ) : ∃ i ∈ S, ε ≤ |F (φ k) i| := by
    have h2 := hbad k
    push Not at h2
    exact h2
  choose r hrS hr using h1
  obtain ⟨v, hv, ψ, hψ, hlim⟩ := hC.tendsto_subseq fun k => hV _ (hrS k)
  obtain ⟨κ, hκ, hκφ⟩ := exists_tendsto_section (hφ.comp hψ)
  have h2 := h (fun n => r (ψ (κ n))) (fun n => hrS _) v hv (hlim.comp hκ)
  have h3 := (h2.comp (hφ.comp hψ).tendsto_atTop).abs
  rw [abs_zero] at h3
  obtain ⟨k, hk⟩ := (h3.eventually_lt_const hε).exists
  simp only [Function.comp_apply] at hk hκφ
  rw [hκφ] at hk
  exact absurd hk (not_lt.2 (hr (ψ k)))

end CovarianceLoss.FixedPartition

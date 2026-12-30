import CovarianceLoss.GaussianInterval.SkorokhodSpace
import Mathlib.Data.ENat.Lattice
import Mathlib.Topology.Instances.ENat












namespace CovarianceLoss.GaussianInterval

open MeasureTheory Set Filter unitInterval

open scoped ENNReal Topology

section Extend

 
noncomputable def extendSeq (x : ℕ → ℝ) (l : ℝ) (k : ℕ∞) : ℝ :=
  if k = ⊤ then l else x k.toNat

theorem extendSeq_top (x : ℕ → ℝ) (l : ℝ) : extendSeq x l ⊤ = l :=
  ite_eq_left rfl

theorem extendSeq_natCast (x : ℕ → ℝ) (l : ℝ) (k : ℕ) : extendSeq x l k = x k := by
  rw [extendSeq, ite_eq_right (ENat.natCast_ne_top k), ENat.toNat_natCast]

theorem continuous_extendSeq {x : ℕ → ℝ} {l : ℝ} (h : Tendsto x atTop (𝓝 l)) :
    Continuous (extendSeq x l) := by
  refine continuous_iff_continuousAt.2 fun k => ?_
  by_cases hk : k = ⊤
  · rw [hk, ContinuousAt, extendSeq_top]
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 h ε hε)
    filter_upwards [Ioi_mem_nhds (ENat.natCast_lt_top N)] with j hj
    induction j using ENat.recTopCoe with
    | top => rwa [extendSeq_top, dist_self]
    | coe j =>
      rw [extendSeq_natCast]
      exact hN j (Nat.cast_lt.1 (mem_Ioi.1 hj)).le
  · rw [ContinuousAt, ENat.nhds_eq_pure hk]
    exact tendsto_pure_nhds _ _

end Extend

section Clock

variable {s : ℝ}

 
noncomputable def clockIndex (s : ℝ) (t : I) : ℕ∞ :=
  if (t : ℝ) < 1 then ((⌊s * t / (1 - t)⌋₊ : ℕ) : ℕ∞) else ⊤

theorem clockIndex_of_lt {t : I} (ht : (t : ℝ) < 1) :
    clockIndex s t = ((⌊s * t / (1 - t)⌋₊ : ℕ) : ℕ∞) :=
  ite_eq_left ht

theorem clockIndex_one : clockIndex s 1 = ⊤ :=
  ite_eq_right (by simp)

 
theorem natCast_le_clockIndex_iff (hs : 0 < s) {k : ℕ} {t : I} :
    (k : ℕ∞) ≤ clockIndex s t ↔ (k : ℝ) / (s + k) ≤ t := by
  have h1 : 0 < s + k := by positivity
  by_cases ht : (t : ℝ) < 1
  · have h2 : 0 < 1 - (t : ℝ) := by linarith
    rw [clockIndex_of_lt ht, Nat.cast_le,
      Nat.le_floor_iff (div_nonneg (mul_nonneg hs.le t.2.1) h2.le), le_div_iff₀ h2,
      div_le_iff₀ h1]
    constructor <;> intro h <;> nlinarith
  · have h2 : (t : ℝ) = 1 := le_antisymm t.2.2 (not_lt.1 ht)
    rw [clockIndex, ite_eq_right ht, h2]
    exact iff_of_true le_top (div_le_one_of_le₀ (by linarith) h1.le)

theorem monotone_clockIndex (hs : 0 < s) : Monotone (clockIndex s) := fun t u htu => by
  refine ENat.forall_natCast_le_iff_le.1 fun k hk => ?_
  exact (natCast_le_clockIndex_iff hs).2 (((natCast_le_clockIndex_iff hs).1 hk).trans htu)

theorem eventually_clockIndex_eq (hs : 0 < s) (t : I) :
    ∀ᶠ u in 𝓝[>] t, clockIndex s u = clockIndex s t := by
  by_cases ht : (t : ℝ) < 1
  · have h1 : ∀ᶠ u : I in 𝓝[>] t, (u : ℝ) < 1 :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_subtypeVal continuous_const).mem_nhds ht)
    have h2 : ∀ᶠ u : I in 𝓝[>] t, s * t / (1 - t) ≤ s * u / (1 - u) := by
      filter_upwards [h1, self_mem_nhdsWithin] with u hu htu
      have h3 : (t : ℝ) < u := htu
      have h4 := t.2.1
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have h3 : ContinuousWithinAt (fun u : I => s * u / (1 - u)) (Ioi t) t := by
      have h4 : ContinuousAt (fun u : I => s * (u : ℝ)) t := by fun_prop
      have h5 : ContinuousAt (fun u : I => 1 - (u : ℝ)) t := by fun_prop
      have h6 : 1 - (t : ℝ) ≠ 0 := by linarith
      exact (h4.div h5 h6).continuousWithinAt
    filter_upwards [h1, eventually_floor_eq (ψ := fun u : I => s * u / (1 - u)) h2 h3] with u hu h4
    rw [clockIndex_of_lt hu, clockIndex_of_lt ht, h4]
  · have h1 : (t : ℝ) = 1 := le_antisymm t.2.2 (not_lt.1 ht)
    filter_upwards [self_mem_nhdsWithin] with u hu
    have h2 : (t : ℝ) < u := hu
    linarith [u.2.2]

theorem isCadlag_clockIndex (hs : 0 < s) : IsCadlag (clockIndex s) :=
  isCadlag_of_monotone (monotone_clockIndex hs) (eventually_clockIndex_eq hs)



noncomputable def embedPath (s : ℝ) (x : ℕ → ℝ) (l : ℝ) : SkorokhodSpace :=
  open Classical in
  if h : 0 < s ∧ Tendsto x atTop (𝓝 l) then
    ⟨extendSeq x l ∘ clockIndex s,
      (isCadlag_clockIndex h.1).continuous_comp (continuous_extendSeq h.2)⟩
  else ⟨fun _ => 0, IsCadlag.const⟩

theorem embedPath_apply (hs : 0 < s) {x : ℕ → ℝ} {l : ℝ} (h : Tendsto x atTop (𝓝 l)) (t : I) :
    embedPath s x l t = extendSeq x l (clockIndex s t) := by
  rw [embedPath, dite_eq_left ⟨hs, h⟩]
  rfl

theorem embedPath_one (hs : 0 < s) {x : ℕ → ℝ} {l : ℝ} (h : Tendsto x atTop (𝓝 l)) :
    embedPath s x l 1 = l := by
  rw [embedPath_apply hs h, clockIndex_one, extendSeq_top]

 
noncomputable def truncIndex (s : ℝ) (K : ℕ) (t : I) : ℕ :=
  (min (clockIndex s t) K).toNat

theorem truncIndex_le (s : ℝ) (K : ℕ) (t : I) : truncIndex s K t ≤ K := by
  have h := ENat.toNat_le_toNat (min_le_right (clockIndex s t) K) (ENat.natCast_ne_top K)
  rwa [ENat.toNat_natCast] at h

theorem isCadlag_truncIndex (hs : 0 < s) (K : ℕ) : IsCadlag (truncIndex s K) := by
  refine isCadlag_of_monotone (fun t u htu => ?_) fun t => ?_
  · exact ENat.toNat_le_toNat (min_le_min_right _ (monotone_clockIndex hs htu))
      (ne_top_of_le_ne_top (ENat.natCast_ne_top K) (min_le_right _ _))
  · filter_upwards [eventually_clockIndex_eq hs t] with u hu
    rw [truncIndex, truncIndex, hu]

 
theorem tendsto_truncPath (hs : 0 < s) {x : ℕ → ℝ} {l : ℝ} (h : Tendsto x atTop (𝓝 l)) :
    Tendsto (fun K => stepPath (truncIndex s K) (isCadlag_truncIndex hs K) x) atTop
      (𝓝 (embedPath s x l)) := by
  refine SkorokhodSpace.tendsto_of_tendstoUniformly (Metric.tendstoUniformly_iff.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 h (ε / 2) (half_pos hε))
  filter_upwards [eventually_ge_atTop N] with K hK t
  rw [embedPath_apply hs h, stepPath_apply, truncIndex]
  have h1 {y : ℝ} (hy : dist y l < ε / 2) : dist y (x K) < ε := by
    have h2 := hN K hK
    rw [dist_comm] at h2
    linarith [dist_triangle y l (x K)]
  induction hj : clockIndex s t using ENat.recTopCoe with
  | top =>
    rw [extendSeq_top, min_eq_right le_top, ENat.toNat_natCast]
    exact h1 (by rw [dist_self]; exact half_pos hε)
  | coe j =>
    rw [extendSeq_natCast]
    rcases le_total j K with h3 | h3
    · rwa [min_eq_left (Nat.cast_le.2 h3), ENat.toNat_natCast, dist_self]
    · rw [min_eq_right (Nat.cast_le.2 h3), ENat.toNat_natCast]
      exact h1 (hN j (hK.trans h3))

end Clock

section Grid

 
noncomputable def blockIndex (k : ℕ) (t : I) : ℕ :=
  min ⌊(k : ℝ) * t⌋₊ (k - 1)

theorem blockIndex_le (k : ℕ) (t : I) : blockIndex k t ≤ k - 1 :=
  min_le_right _ _

theorem isCadlag_blockIndex (k : ℕ) : IsCadlag (blockIndex k) := by
  refine isCadlag_of_monotone (fun t u htu => min_le_min_right _ (Nat.floor_mono ?_)) fun t => ?_
  · exact mul_le_mul_of_nonneg_left htu (Nat.cast_nonneg k)
  · have h1 : ∀ᶠ u : I in 𝓝[>] t, (k : ℝ) * t ≤ k * u := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact mul_le_mul_of_nonneg_left (le_of_lt hu) (Nat.cast_nonneg k)
    filter_upwards [eventually_floor_eq (ψ := fun u : I => (k : ℝ) * u) h1
      (by fun_prop : Continuous fun u : I => (k : ℝ) * u).continuousWithinAt] with u hu
    rw [blockIndex, blockIndex, hu]

 
noncomputable def gridPoint (k j : ℕ) : I :=
  projIcc 0 1 zero_le_one ((j : ℝ) / k)

theorem coe_gridPoint {k j : ℕ} (hj : j ≤ k) : (gridPoint k j : ℝ) = j / k := by
  rw [gridPoint, projIcc_of_mem zero_le_one ⟨by positivity,
    div_le_one_of_le₀ (by exact_mod_cast hj) (by positivity)⟩]

theorem gridPoint_blockIndex_mem {k : ℕ} (hk : 0 < k) (t : I) :
    (gridPoint k (blockIndex k t) : ℝ) ≤ t ∧
      (t : ℝ) ≤ gridPoint k (blockIndex k t) + 1 / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h0 : 0 ≤ (k : ℝ) * t := mul_nonneg hk'.le t.2.1
  rw [coe_gridPoint ((blockIndex_le k t).trans (Nat.sub_le k 1)), ← add_div, div_le_iff₀ hk',
    le_div_iff₀ hk', mul_comm (t : ℝ)]
  constructor
  · exact (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le h0)
  · rcases le_total ⌊(k : ℝ) * t⌋₊ (k - 1) with h | h
    · rw [blockIndex, min_eq_left h]
      exact (Nat.lt_floor_add_one _).le
    · rw [blockIndex, min_eq_right h, Nat.cast_sub hk, Nat.cast_one, sub_add_cancel]
      exact mul_le_of_le_one_right hk'.le t.2.2

 
noncomputable def gridPath (k : ℕ) (f : SkorokhodSpace) : SkorokhodSpace :=
  stepPath (blockIndex k) (isCadlag_blockIndex k) fun j => f (gridPoint k j)

theorem gridPath_apply (k : ℕ) (f : SkorokhodSpace) (t : I) :
    gridPath k f t = f (gridPoint k (blockIndex k t)) :=
  rfl

 
theorem tendsto_gridPath {f : SkorokhodSpace} (hf : Continuous f) :
    Tendsto (fun k => gridPath k f) atTop (𝓝 f) := by
  refine SkorokhodSpace.tendsto_of_tendstoUniformly (Metric.tendstoUniformly_iff.2 fun ε hε => ?_)
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hf) ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
  filter_upwards [eventually_ge_atTop (max N 1)] with k hk t
  have hk0 : 0 < k := (le_max_right N 1).trans hk
  have h2 := gridPoint_blockIndex_mem hk0 t
  rw [gridPath_apply]
  refine h1 ?_
  rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]
  have h3 : (1 : ℝ) / k < δ := by
    rw [one_div]
    refine inv_lt_of_inv_lt₀ hδ (hN.trans_le ?_)
    exact_mod_cast (le_max_left N 1).trans hk
  linarith

end Grid

section Measurable

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem measurable_stepPath {φ : I → ℕ} (hφ : IsCadlag φ) {K : ℕ} (hK : ∀ t, φ t ≤ K)
    {X : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j)) :
    Measurable fun ω => stepPath φ hφ fun j => X j ω :=
  (continuous_stepPath hφ hK).measurable.comp (Measurable.of_eval hX)

theorem measurable_gridPath {F : Ω → SkorokhodSpace} (hF : ∀ t, Measurable fun ω => F ω t)
    (k : ℕ) : Measurable fun ω => gridPath k (F ω) :=
  measurable_stepPath (isCadlag_blockIndex k) (blockIndex_le k) fun _ => hF _



theorem measurable_of_continuous_paths {F : Ω → SkorokhodSpace} (hc : ∀ ω, Continuous (F ω))
    (hF : ∀ t, Measurable fun ω => F ω t) : Measurable F :=
  measurable_of_tendsto_metrizable (measurable_gridPath hF)
    (tendsto_pi_nhds.2 fun ω => tendsto_gridPath (hc ω))



theorem aemeasurable_embedPath {s : ℝ} (hs : 0 < s) {X : ℕ → Ω → ℝ} {Θ : Ω → ℝ}
    (hX : ∀ k, Measurable (X k))
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (Θ ω))) :
    AEMeasurable (fun ω => embedPath s (fun k => X k ω) (Θ ω)) μ :=
  aemeasurable_of_tendsto_metrizable_ae atTop
    (fun K => (measurable_stepPath (isCadlag_truncIndex hs K) (truncIndex_le s K) hX).aemeasurable)
    (hΘ.mono fun _ hω => tendsto_truncPath hs hω)

end Measurable

end CovarianceLoss.GaussianInterval

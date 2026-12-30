import CovarianceLoss.GaussianInterval.FunctionalLimit
import CovarianceLoss.GaussianInterval.SkorokhodPath
import CovarianceLoss.SparseBarriers.BarrierValue
import CovarianceLoss.SparseBarriers.HitFrom










namespace CovarianceLoss.SparseBarriers

open CovarianceLoss.GaussianInterval
open MeasureTheory Set Filter unitInterval
open scoped NNReal Topology

section Functional

variable {K : Set ℝ} {s : ℝ} {x : ℕ → ℝ} {l : ℝ}

 
noncomputable def pathBarrierValue (K : Set ℝ) (c s : ℝ) (f : SkorokhodSpace) : ℝ :=
  barrierValue K c s (fun k => f (clockPoint s k)) (f 1)

theorem pathBarrierValue_embedPath (hs : 0 < s) (h : Tendsto x atTop (𝓝 l)) (c : ℝ) :
    pathBarrierValue K c s (embedPath s x l) = barrierValue K c s x l := by
  have h1 (k : ℕ) : embedPath s x l (clockPoint s k) = x k := by
    have h2 : clockIndex s (clockPoint s k) = k := eq_of_forall_natCast_le_iff fun i => by
      rw [natCast_le_clockIndex_iff hs, coe_clockPoint hs, div_add_le_iff hs, Nat.cast_le]
    rw [embedPath_apply hs h, h2, extendSeq_natCast]
  simp only [pathBarrierValue, h1, embedPath_one hs h]



theorem tendsto_pathBarrierValue (hK : IsClosed K) {b : ℝ≥0 → ℝ} (hb : Continuous b) {c : ℝ≥0}
    (hc : c ≤ 1) (hx : ∀ v, hitFrom c K b < v →
      (∃ u ∈ Ioo (hitFrom c K b) v, b (hitFrom c K b) < b u) ∧
        ∃ u ∈ Ioo (hitFrom c K b) v, b u < b (hitFrom c K b))
    {f : SkorokhodSpace} (hf : ∀ t : I, f t = b (toNNReal t)) {ι : Type*} {p : Filter ι}
    {s : ι → ℝ} (hs : Tendsto s p atTop) :
    Tendsto (fun q : ι × SkorokhodSpace => pathBarrierValue K c (s q.1) q.2) (p ×ˢ 𝓝 f)
      (𝓝 (hitValue c K b)) := by
  set T : I := ⟨hitFrom c K b, NNReal.coe_nonneg _, by exact_mod_cast hitFrom_le_one c K b⟩ with hT
  have hTn : toNNReal T = hitFrom c K b := NNReal.eq rfl
  have hβ : Continuous fun t : I => b (toNNReal t) := hb.comp (by fun_prop)
  have hfβ : f.toFun = fun t : I => b (toNNReal t) := funext hf
  have hF : TendstoUniformly (fun (q : ι × SkorokhodSpace) (t : I) => q.2 t)
      (fun t : I => b (toNNReal t)) (p ×ˢ 𝓝 f) := by
    rw [← hfβ]
    exact SkorokhodSpace.tendstoUniformly_of_tendsto tendsto_snd (by rw [hfβ]; exact hβ)
  have h1 := tendsto_barrierValue (K := K) (c := c) (T := T)
    (F := fun (q : ι × SkorokhodSpace) (t : I) => q.2 t) hK hβ
    (by exact_mod_cast le_hitFrom hc)
    (fun t h1 h2 => notMem_of_lt_hitFrom (u := toNNReal t) (by exact_mod_cast h1)
      (by rw [← hTn]; exact_mod_cast h2))
    (fun hT1 => ?_) (hs.comp tendsto_fst) hF
  · simp only [hTn] at h1
    exact h1
  · have hlt : hitFrom c K b < 1 := by exact_mod_cast hT1
    simp only [hTn]
    refine ⟨hitFrom_mem_of_lt hK hb hlt, fun v hv => ?_⟩
    have hv' : hitFrom c K b < toNNReal v := by exact_mod_cast hv
    have hle {u : ℝ≥0} (hu : u < toNNReal v) : (u : ℝ) ≤ 1 :=
      (show (u : ℝ) < v by exact_mod_cast hu).le.trans v.2.2
    obtain ⟨⟨u, hu, h2⟩, w, hw, h3⟩ := hx _ hv'
    exact ⟨⟨⟨u, u.2, hle hu.2⟩, ⟨by exact_mod_cast hu.1, by exact_mod_cast hu.2⟩, h2⟩,
      ⟨w, w.2, hle hw.2⟩, ⟨by exact_mod_cast hw.1, by exact_mod_cast hw.2⟩, h3⟩

 
theorem ae_tendsto_pathBarrierValue (hK : IsClosed K) {c : ℝ≥0} (hc : c ≤ 1) {ι : Type*}
    {p : Filter ι} {s : ι → ℝ} (hs : Tendsto s p atTop) {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsNormalizedBrownian W P) :
    ∀ᵐ ω ∂P, Tendsto (fun q : ι × SkorokhodSpace => pathBarrierValue K c (s q.1) q.2)
      (p ×ˢ 𝓝 (hW.unitPath √1 ω)) (𝓝 (hitValue c K fun t => W t ω)) := by
  have hf (ω : Ω) (t : I) : hW.unitPath √1 ω t = W (toNNReal t) ω := by
    rw [hW.unitPath_apply, Real.sqrt_one, one_mul]
  filter_upwards [ae_crosses_after hW (isStoppingTime_hitFrom hW hK hc)] with ω hω
  exact tendsto_pathBarrierValue hK (hW.continuous ω) hc hω (hf ω) hs

end Functional

end CovarianceLoss.SparseBarriers

import CovarianceLoss.SparseBarriers.BarrierValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

namespace CovarianceLoss.SparseBarriers

open CovarianceLoss.GaussianInterval MeasureTheory Set Filter unitInterval
open scoped Topology

noncomputable section

variable {s : ℝ} {x : ℕ → ℝ} {l : ℝ}

theorem clockPoint_lt_one (hs : 0 < s) (k : ℕ) : clockPoint s k < 1 := by
  change (clockPoint s k : ℝ) < 1
  rw [coe_clockPoint hs, div_lt_one (by positivity)]
  linarith

theorem strictMono_clockPoint (hs : 0 < s) : StrictMono (clockPoint s) := by
  intro i j hij
  apply lt_of_not_ge
  rw [← Subtype.coe_le_coe, coe_clockPoint hs, coe_clockPoint hs, div_add_le_iff hs]
  exact not_le.mpr hij

theorem clockPoint_le_iff_index (hs : 0 < s) {k : ℕ} {t : I} :
    clockPoint s k ≤ t ↔ (k : ℕ∞) ≤ clockIndex s t := by
  rw [← Subtype.coe_le_coe, coe_clockPoint hs, natCast_le_clockIndex_iff hs]

def cell (s : ℝ) (t : I) : ℕ := (clockIndex s t).toNat

theorem cell_index {t : I} (ht : t < 1) : clockIndex s t = (cell s t : ℕ∞) := by
  rw [cell, clockIndex_of_lt (show (t : ℝ) < 1 from ht), ENat.toNat_natCast]

theorem mem_cell (hs : 0 < s) {t : I} (ht : t < 1) :
    t ∈ Ico (clockPoint s (cell s t)) (clockPoint s (cell s t + 1)) := by
  rw [mem_Ico, clockPoint_le_iff_index hs, ← not_le, clockPoint_le_iff_index hs,
    cell_index ht, Nat.cast_le, Nat.cast_le]
  exact ⟨le_rfl, Nat.not_succ_le_self _⟩

theorem cell_of_mem (hs : 0 < s) {k : ℕ} {t : I}
    (ht : t ∈ Ico (clockPoint s k) (clockPoint s (k + 1))) : cell s t = k := by
  have hu := ht.2.trans (clockPoint_lt_one hs _)
  rw [mem_Ico, clockPoint_le_iff_index hs, ← not_le, clockPoint_le_iff_index hs,
    cell_index hu, Nat.cast_le, Nat.cast_le] at ht
  exact le_antisymm (Nat.lt_succ_iff.mp (lt_of_not_ge ht.2)) ht.1

theorem cell_clockPoint (hs : 0 < s) (k : ℕ) : cell s (clockPoint s k) = k :=
  cell_of_mem hs ⟨le_rfl, strictMono_clockPoint hs (Nat.lt_succ_self k)⟩

theorem tendsto_clockPoint (hs : 0 < s) : Tendsto (clockPoint s) atTop (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_, ?_⟩,
    Eventually.of_forall (clockPoint_lt_one hs)⟩
  · intro t ht
    filter_upwards [eventually_ge_atTop (cell s t + 1)] with k hk
    exact (mem_cell hs ht).2.trans_le (monotone_clockPoint hs hk)
  · intro t ht
    exact Eventually.of_forall fun k => (clockPoint_lt_one hs k).trans ht

def weight (s : ℝ) (k : ℕ) (t : I) : ℝ :=
  (t - (clockPoint s k : ℝ)) / (clockPoint s (k + 1) - (clockPoint s k : ℝ))

def segment (s : ℝ) (x : ℕ → ℝ) (k : ℕ) (t : I) : ℝ :=
  x k + weight s k t * (x (k + 1) - x k)

def polygon (s : ℝ) (x : ℕ → ℝ) (l : ℝ) (t : I) : ℝ :=
  if t < 1 then segment s x (cell s t) t else l

theorem polygon_one (s : ℝ) (x : ℕ → ℝ) (l : ℝ) : polygon s x l 1 = l := by
  simp [polygon]

theorem polygon_clockPoint (hs : 0 < s) (x : ℕ → ℝ) (l : ℝ) (k : ℕ) :
    polygon s x l (clockPoint s k) = x k := by
  simp [polygon, clockPoint_lt_one hs, cell_clockPoint hs, segment, weight]

theorem polygon_eq_segment (hs : 0 < s) (x : ℕ → ℝ) (l : ℝ) {k : ℕ} {t : I}
    (ht : t ∈ Icc (clockPoint s k) (clockPoint s (k + 1))) :
    polygon s x l t = segment s x k t := by
  rcases ht.2.eq_or_lt with rfl | ht'
  · have h : (clockPoint s k : ℝ) < clockPoint s (k + 1) :=
      strictMono_clockPoint hs (Nat.lt_succ_self k)
    rw [polygon_clockPoint hs, segment, weight, div_self (sub_pos.mpr h).ne', one_mul]
    ring
  · rw [polygon, ite_eq_left (ht'.trans (clockPoint_lt_one hs _)), cell_of_mem hs ⟨ht.1, ht'⟩]

theorem weight_mem (hs : 0 < s) {k : ℕ} {t : I}
    (ht : t ∈ Icc (clockPoint s k) (clockPoint s (k + 1))) :
    weight s k t ∈ Icc (0 : ℝ) 1 := by
  have h : (clockPoint s k : ℝ) < clockPoint s (k + 1) :=
    strictMono_clockPoint hs (Nat.lt_succ_self k)
  rw [weight]
  exact ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr h).le,
    (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub ht.2 le_rfl)⟩

theorem segment_dist_lt (hs : 0 < s) {k : ℕ} {t : I}
    (ht : t ∈ Icc (clockPoint s k) (clockPoint s (k + 1))) {b ε : ℝ}
    (h₁ : dist (x k) b < ε) (h₂ : dist (x (k + 1)) b < ε) :
    dist (segment s x k t) b < ε := by
  obtain ⟨hu, hv⟩ := weight_mem hs ht
  rw [Real.dist_eq, abs_lt] at h₁ h₂
  rw [Real.dist_eq, abs_lt, segment]
  rcases le_total (x k) (x (k + 1)) with h | h
  · have hb := mul_nonneg hu (sub_nonneg.mpr h)
    have hc := mul_le_of_le_one_left (sub_nonneg.mpr h) hv
    constructor <;> linarith
  · have hb := mul_nonpos_of_nonneg_of_nonpos hu (sub_nonpos.mpr h)
    have hc := mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr h)
    constructor <;> linarith

theorem continuousOn_polygon (hs : 0 < s) (x : ℕ → ℝ) (l : ℝ) (k : ℕ) :
    ContinuousOn (polygon s x l) (Iic (clockPoint s k)) := by
  induction k with
  | zero =>
    have h : clockPoint s 0 = 0 := Subtype.ext (by rw [coe_clockPoint hs]; simp)
    rw [h, show Iic (0 : I) = {0} from Set.ext fun t => by simp]
    exact continuousOn_singleton _ _
  | succ k ih =>
    rw [← Iic_union_Icc_eq_Iic (monotone_clockPoint hs k.le_succ)]
    have hc : Continuous (segment s x k) := by unfold segment weight; fun_prop
    exact ih.union_of_isClosed (hc.continuousOn.congr fun _ ht => polygon_eq_segment hs x l ht)
      isClosed_Iic isClosed_Icc

theorem continuous_polygon (hs : 0 < s) (hx : Tendsto x atTop (𝓝 l)) :
    Continuous (polygon s x l) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  rcases (show t ≤ 1 from t.2.2).eq_or_lt with rfl | ht
  · rw [ContinuousAt, polygon_one]
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hx ε hε)
    filter_upwards [Ici_mem_nhds (clockPoint_lt_one hs N)] with t ht
    rcases (show t ≤ 1 from t.2.2).eq_or_lt with rfl | h
    · rwa [polygon_one, dist_self]
    have hN' : N ≤ cell s t := by
      have h' := (clockPoint_le_iff_index hs).mp ht
      rwa [cell_index h, Nat.cast_le] at h'
    rw [polygon, ite_eq_left h]
    exact segment_dist_lt hs (Ico_subset_Icc_self (mem_cell hs h)) (hN _ hN')
      (hN _ (Nat.le_succ_of_le hN'))
  · exact (continuousOn_polygon hs x l _).continuousAt (Iic_mem_nhds (mem_cell hs ht).2)

def joinClock (hs : 0 < s) (f : SkorokhodSpace) : C(I, ℝ) :=
  ⟨polygon s (fun k => f (clockPoint s k)) (Function.leftLim f.toFun 1),
    continuous_polygon hs ((f.isCadlag.tendsto_nhdsLT_leftLim 1).comp (tendsto_clockPoint hs))⟩

theorem joinClock_apply (hs : 0 < s) (f : SkorokhodSpace) (k : ℕ) :
    joinClock hs f (clockPoint s k) = f (clockPoint s k) :=
  polygon_clockPoint hs _ _ _

theorem joinClock_embedPath (hs : 0 < s) (hx : Tendsto x atTop (𝓝 l)) (t : I) :
    joinClock hs (embedPath s x l) t = polygon s x l t := by
  have he (k : ℕ) : embedPath s x l (clockPoint s k) = x k := by
    rw [embedPath_apply hs hx, cell_index (clockPoint_lt_one hs k), cell_clockPoint hs,
      extendSeq_natCast]
  have ht := ((embedPath s x l).isCadlag.tendsto_nhdsLT_leftLim 1).comp (tendsto_clockPoint hs)
  have he' : (embedPath s x l).toFun ∘ clockPoint s = x := funext he
  rw [he'] at ht
  change polygon s _ _ t = _
  rw [show (fun k => embedPath s x l (clockPoint s k)) = x from funext he,
    tendsto_nhds_unique ht hx]

theorem polygon_dist_le (hs : 0 < s) (hx : Tendsto x atTop (𝓝 l)) {b : ℝ} (hb : 0 ≤ b)
    (hj : ∀ k, |x (k + 1) - x k| ≤ b) (t : I) :
    dist (polygon s x l t) (embedPath s x l t) ≤ b := by
  rcases (show t ≤ 1 from t.2.2).eq_or_lt with rfl | ht
  · rwa [polygon_one, embedPath_one hs hx, dist_self]
  obtain ⟨hu, hv⟩ := weight_mem hs (Ico_subset_Icc_self (mem_cell hs ht))
  rw [polygon, ite_eq_left ht, segment, embedPath_apply hs hx, cell_index ht,
    extendSeq_natCast, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg hu]
  exact (mul_le_of_le_one_left (abs_nonneg _) hv).trans (hj _)


theorem joinClock_close (hs : 0 < s) {f : SkorokhodSpace} {g : C(I, ℝ)} {ε δ : ℝ}
    (hm : 1 / (s + 1) < δ) (hf : ∀ t, dist (g t) (f t) < ε)
    (hg : ∀ u v, dist u v < δ → dist (g u) (g v) < ε) (t : I) :
    dist (g t) (joinClock hs f t) ≤ 2 * ε := by
  rcases (show t ≤ 1 from t.2.2).eq_or_lt with rfl | ht
  · have hc := tendsto_nhdsWithin_iff.mp (tendsto_clockPoint hs) |>.1
    apply le_of_tendsto (((g.continuous.tendsto _).comp hc).dist
      (((joinClock hs f).continuous.tendsto _).comp hc))
    refine Eventually.of_forall fun k => ?_
    simp only [Function.comp_apply, joinClock_apply]
    linarith [hf (clockPoint s k), dist_nonneg (x := g (clockPoint s k)) (y := f (clockPoint s k))]
  · let k := cell s t
    have hc : t ∈ Icc (clockPoint s k) (clockPoint s (k + 1)) :=
      Ico_subset_Icc_self (mem_cell hs ht)
    have hclose (u : I) (hu : u ∈ Icc (clockPoint s k) (clockPoint s (k + 1))) :
        dist (f u) (g t) < 2 * ε := by
      have hd : dist u t < δ := by
        refine lt_of_le_of_lt ?_ ((dist_clockPoint_succ_le hs k).trans_lt hm)
        rw [Subtype.dist_eq, Subtype.dist_eq, dist_comm (clockPoint s (k + 1) : ℝ)]
        exact Real.dist_le_of_mem_uIcc (Icc_subset_uIcc hu) (Icc_subset_uIcc hc)
      rw [two_mul]
      exact (dist_triangle_right _ _ (g u)).trans_lt
        (add_lt_add (by rw [dist_comm]; exact hf u) (by rw [dist_comm]; exact hg u t hd))
    rw [dist_comm]
    change dist (polygon s _ _ t) _ ≤ _
    rw [polygon_eq_segment hs _ _ hc]
    exact (segment_dist_lt hs hc (hclose _ ⟨le_rfl, hc.1.trans hc.2⟩)
      (hclose _ ⟨hc.1.trans hc.2, le_rfl⟩)).le

theorem tendsto_joinClock {ι : Type*} {p : Filter ι} {s : ι → ℝ} (hs : ∀ i, 0 < s i)
    (hs' : Tendsto s p atTop) {f : SkorokhodSpace} (hf : Continuous f) :
    Tendsto (fun q : ι × SkorokhodSpace => joinClock (hs q.1) q.2)
      (p ×ˢ 𝓝 f) (𝓝 (⟨f.toFun, hf⟩ : C(I, ℝ))) := by
  apply ContinuousMap.tendsto_iff_tendstoUniformly.mpr
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  have he : 0 < ε / 3 := by positivity
  obtain ⟨δ, hδ, hg⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) (ε / 3) he
  have hu : TendstoUniformly (fun q : ι × SkorokhodSpace => q.2.toFun) f.toFun (p ×ˢ 𝓝 f) :=
    SkorokhodSpace.tendstoUniformly_of_tendsto tendsto_snd hf
  filter_upwards [tendsto_fst.eventually (eventually_mesh hs' hδ),
    Metric.tendstoUniformly_iff.mp hu _ he] with q hq hq' t
  exact (joinClock_close (g := ⟨f.toFun, hf⟩) (hs q.1) hq.2 hq'
    (fun _ _ h => hg h) t).trans_lt (by linarith)

end

end CovarianceLoss.SparseBarriers

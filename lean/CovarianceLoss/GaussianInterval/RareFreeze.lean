import CovarianceLoss.GaussianInterval.ContinuationBlocks
import CovarianceLoss.GaussianInterval.CountTail
import CovarianceLoss.GaussianInterval.OpinionMass
import CovarianceLoss.GaussianInterval.RareRule












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.Intervention CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology RealInnerProductSpace

section Large

 
def largeSeen (n : ℕ) (x : Fin n → ℕ) : Set ℕ := {v | (2 * n) ^ 8 < v + 1 ∧ v ∈ range x}

theorem measurableSet_largeSeen (n : ℕ) (x : Fin n → ℕ) : MeasurableSet (largeSeen n x) :=
  MeasurableSet.of_discrete

open scoped Classical in
 
theorem hitCount_largeSeen (n : ℕ) (x : Fin n → ℕ) :
    hitCount (largeSeen n x) x = hitCount (Ici ((2 * n) ^ 8)) x := by
  refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
  constructor
  · exact fun h => Nat.lt_succ_iff.1 h.1
  · exact fun h => ⟨Nat.lt_succ_iff.2 h, i, rfl⟩

 
theorem joinedHistory_mem_rareFrozen {n : ℕ} {x : Fin n → ℕ} {y : ℕ → ℕ} {r i k : ℕ} (hr : r ≤ n)
    (hi : i < r) (hy : y i ∈ largeSeen n x) (hk : r ≤ k) (hk2 : n + k < n ^ 2) :
    HarmonicRule.joinedHistory x k y ∈ rareFrozen (n + k) := by
  have h0 : samplePrefix (n + k) (joinedPath x y) = HarmonicRule.joinedHistory x k y :=
    Interior.samplePrefix_joinedPath x y k
  rw [← h0, samplePrefix_mem_rareFrozen]
  obtain ⟨h1, l, hl⟩ := hy
  refine ⟨n + i, by omega, hk2.trans_le (Nat.pow_le_pow_left (by omega) 2), ?_, l,
    l.2.trans_le (Nat.le_add_right n i), ?_⟩
  · rw [joinedPath_tail]
    exact (Nat.pow_le_pow_left (by omega) 8).trans_lt h1
  · rw [joinedPath_tail, ← hl]
    simp [joinedPath]

end Large

namespace HarmonicRule

variable {a : ℝ} (Q₀ : Measure ℕ) [IsProbabilityMeasure Q₀] (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : ℕ → H} {B : ℝ}

 
theorem le_real_largeSeen {n : ℕ} {x : Fin n → ℕ} {δ : ℝ}
    (hδ : δ * (a + 2 * n) ≤ (a + n) * ((rareRule Q₀ ha).opinion n x).real (largeSeen n x))
    {k : ℕ} (hk : k ≤ n) (y : ℕ → ℕ) :
    δ ≤ ((rareRule Q₀ ha).opinion (n + k) (joinedHistory x k y)).real (largeSeen n x) := by
  have h1 := (rareRule Q₀ ha).mul_real_opinion_mono ha.le (measurableSet_largeSeen n x)
    (joinedPath x y) (Nat.le_add_right n k)
  rw [Interior.samplePrefix_joinedPath_self, Interior.samplePrefix_joinedPath] at h1
  have h2 := hδ.trans h1
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  have h3 : (a + ((n + k : ℕ) : ℝ)) ≤ a + 2 * n := by
    push_cast
    linarith
  have hpos : (0 : ℝ) < a + 2 * n := by positivity
  have h4 := h2.trans (mul_le_mul_of_nonneg_right h3 (measureReal_nonneg
    (μ := (rareRule Q₀ ha).opinion (n + k) (joinedHistory x k y)) (s := largeSeen n x)))
  rw [mul_comm] at h4
  exact le_of_mul_le_mul_left h4 hpos



theorem real_avoids_largeSeen_le {n : ℕ} {x : Fin n → ℕ} {δ : ℝ}
    (hδ : δ * (a + 2 * n) ≤ (a + n) * ((rareRule Q₀ ha).opinion n x).real (largeSeen n x))
    {r : ℕ} (hr : r ≤ n) :
    (continuation ((rareRule Q₀ ha).future n) x).real {y | ∀ i < r, y i ∉ largeSeen n x} ≤
      Real.exp (-(δ * r)) := by
  have hδ1 : δ ≤ 1 := (le_real_largeSeen Q₀ ha hδ (Nat.zero_le n) fun _ => 0).trans
    measureReal_le_one
  refine ((rareRule Q₀ ha).real_avoids_le (measurableSet_largeSeen n x) hδ1 fun k hk y =>
    le_real_largeSeen Q₀ ha hδ (hk.le.trans hr) y).trans ?_
  have h1 : 1 - δ ≤ Real.exp (-δ) := by
    have := Real.add_one_le_exp (-δ)
    linarith
  refine (pow_le_pow_left₀ (sub_nonneg.2 hδ1) h1 r).trans_eq ?_
  rw [← Real.exp_natCast_mul]
  ring_nf

 
theorem integral_sq_terminal_error_rareRule_le (hB : ∀ y, ‖Φ y‖ ≤ B) {n : ℕ} {x : Fin n → ℕ}
    {δ : ℝ} (hδ : δ * (a + 2 * n) ≤ (a + n) * ((rareRule Q₀ ha).opinion n x).real (largeSeen n x))
    {r : ℕ} (hr : r ≤ n) (hr2 : n + r ≤ n ^ 2) :
    ∫ y, ‖(rareRule Q₀ ha).terminalFeature Φ n x y - ∫ z, Φ z ∂(rareRule Q₀ ha).opinion n x‖ ^ 2
      ∂(continuation ((rareRule Q₀ ha).future n) x) ≤
      4 * B ^ 2 * r / (a + n + 1) ^ 2 + B ^ 2 * Real.exp (-(δ * r)) / (a + n + r + 1) +
        B ^ 2 / (a + (n : ℝ) ^ 2 + 1) := by
  have hN : n + (n ^ 2 - n) = n ^ 2 := by omega
  have h1 := (rareRule Q₀ ha).integral_sq_terminal_error_le_blocks (Φ := Φ) ha
    StronglyMeasurable.of_discrete hB (n := n) (x := x) (r := r) (N := n ^ 2 - n) (by omega)
    (G := {z | ∃ i : Fin r, z (Fin.natAdd n i) ∈ largeSeen n x}) ((to_countable _).measurableSet)
    (fun y ⟨i, hi⟩ k hk1 hk2 => by
      have h2 : joinedHistory x r y (Fin.natAdd n i) = y i := Fin.append_right _ _ _
      rw [h2] at hi
      rw [joinedHistory_succ]
      exact refreshOn_opinion_snoc_of_mem Q₀ ha.le measurableSet_rareFrozen
        (joinedHistory_mem_rareFrozen hr i.2 hi hk1 (by omega)) (y k))
  have h3 : {y : ℕ → ℕ | joinedHistory x r y ∉
      {z : Fin (n + r) → ℕ | ∃ i : Fin r, z (Fin.natAdd n i) ∈ largeSeen n x}} =
        {y | ∀ i < r, y i ∉ largeSeen n x} := by
    ext y
    have h2 (i : Fin r) : joinedHistory x r y (Fin.natAdd n i) = y i := Fin.append_right _ _ _
    simp only [mem_ofPred_eq, h2, not_exists]
    exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.2⟩
  rw [h3] at h1
  have h4 : a + (n : ℝ) + ((n ^ 2 - n : ℕ) : ℝ) = a + (n : ℝ) ^ 2 := by
    rw [add_assoc, ← Nat.cast_add, hN, Nat.cast_pow]
  rw [h4] at h1
  refine h1.trans ?_
  have h5 := mul_le_mul_of_nonneg_left (real_avoids_largeSeen_le Q₀ ha hδ hr) (sq_nonneg B)
  gcongr

end HarmonicRule

end CovarianceLoss.GaussianInterval

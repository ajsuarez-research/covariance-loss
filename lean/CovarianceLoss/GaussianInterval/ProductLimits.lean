import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau














namespace CovarianceLoss.GaussianInterval

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology BoundedContinuousFunction

section Approximation

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]



theorem exists_inner_approx [HasOuterApproxClosed S] {A : Set S} (hA : IsOpen A) :
    ∃ f : ℕ → S →ᵇ ℝ, (∀ k x, 0 ≤ f k x) ∧ (∀ k x, f k x ≤ 1) ∧ (∀ k, ∀ x ∉ A, f k x = 0) ∧
      ∀ x ∈ A, Tendsto (fun k => f k x) atTop (𝓝 1) := by
  have hF : IsClosed Aᶜ := hA.isClosed_compl
  have h1 (k : ℕ) (x : S) : (hF.apprSeq k x : ℝ) ≤ 1 :=
    NNReal.coe_le_one.2 (HasOuterApproxClosed.apprSeq_apply_le_one hF k x)
  refine ⟨fun k => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => 1 - (hF.apprSeq k x : ℝ)) (by fun_prop) 1 fun x => ?_, fun k x => ?_, fun k x => ?_,
    fun k x hx => ?_, fun x hx => ?_⟩
  · rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith [h1 k x], by linarith [(hF.apprSeq k x).coe_nonneg]⟩
  · exact sub_nonneg.2 (h1 k x)
  · exact sub_le_self _ (hF.apprSeq k x).coe_nonneg
  · change 1 - (hF.apprSeq k x : ℝ) = 0
    rw [HasOuterApproxClosed.apprSeq_apply_eq_one hF k hx, NNReal.coe_one, sub_self]
  · have h2 := (tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq hF)) x
    rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx)] at h2
    have h3 := ((NNReal.continuous_coe.tendsto _).comp h2).const_sub 1
    rw [NNReal.coe_zero, sub_zero] at h3
    exact h3

 
theorem exists_open_rectangles [SecondCountableTopology S] [SecondCountableTopology T]
    {G : Set (S × T)} (hG : IsOpen G) : ∃ (A : ℕ → Set S) (B : ℕ → Set T),
      (∀ i, IsOpen (A i)) ∧ (∀ i, IsOpen (B i)) ∧ G = ⋃ i, A i ×ˢ B i := by
  let R := {p : Set S × Set T // IsOpen p.1 ∧ IsOpen p.2 ∧ p.1 ×ˢ p.2 ⊆ G}
  let r : R → Set (S × T) := fun p => p.1.1 ×ˢ p.1.2
  let p₀ : R := ⟨(∅, ∅), isOpen_empty, isOpen_empty, by simp⟩
  obtain ⟨V, hV, h1⟩ := TopologicalSpace.isOpen_iUnion_countable r fun p => p.2.1.prod p.2.2.1
  obtain ⟨e, he⟩ := (hV.insert p₀).exists_eq_range (Set.insert_nonempty _ _)
  refine ⟨fun i => (e i).1.1, fun i => (e i).1.2, fun i => (e i).2.1, fun i => (e i).2.2.1, ?_⟩
  refine Set.Subset.antisymm (fun z hz => ?_) (Set.iUnion_subset fun i => (e i).2.2.2)
  obtain ⟨A, B, hA, hB, hzA, hzB, hAB⟩ := isOpen_prod_iff.1 hG z.1 z.2 hz
  have h2 : z ∈ ⋃ p, r p := Set.mem_iUnion.2 ⟨⟨(A, B), hA, hB, hAB⟩, hzA, hzB⟩
  rw [← h1] at h2
  obtain ⟨p, hp, hzp⟩ := Set.mem_iUnion₂.1 h2
  obtain ⟨i, hi⟩ : p ∈ Set.range e := he ▸ Set.mem_insert_of_mem _ hp
  have h3 : z ∈ r (e i) := by
    rw [hi]
    exact hzp
  exact Set.mem_iUnion.2 ⟨i, h3⟩

 
def prodFun (f : S →ᵇ ℝ) (g : T →ᵇ ℝ) : S × T →ᵇ ℝ :=
  f.compContinuous ⟨Prod.fst, continuous_fst⟩ * g.compContinuous ⟨Prod.snd, continuous_snd⟩

@[simp]
theorem prodFun_apply (f : S →ᵇ ℝ) (g : T →ᵇ ℝ) (z : S × T) : prodFun f g z = f z.1 * g z.2 := rfl

theorem prodFun_mul (f f' : S →ᵇ ℝ) (g g' : T →ᵇ ℝ) :
    prodFun f g * prodFun f' g' = prodFun (f * f') (g * g') := by
  ext z
  change f z.1 * g z.2 * (f' z.1 * g' z.2) = f z.1 * f' z.1 * (g z.2 * g' z.2)
  ring

theorem prod_apply_range {X : Type*} [TopologicalSpace X] (F : ℕ → X →ᵇ ℝ) (m : ℕ) (x : X) :
    (∏ i ∈ range m, F i) x = ∏ i ∈ range m, F i x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [prod_range_succ, prod_range_succ, mul_apply, ih]

end Approximation

section Limit

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] [MeasurableSpace S]
  [MeasurableSpace T] [OpensMeasurableSpace (S × T)] {Q : ℕ → ProbabilityMeasure (S × T)}
  {Q' : ProbabilityMeasure (S × T)}



theorem tendsto_integral_prod_compl
    (h : ∀ (f : S →ᵇ ℝ) (g : T →ᵇ ℝ), Tendsto (fun n => ∫ z, f z.1 * g z.2 ∂(Q n : Measure (S × T)))
      atTop (𝓝 (∫ z, f z.1 * g z.2 ∂(Q' : Measure (S × T)))))
    (f : ℕ → S →ᵇ ℝ) (g : ℕ → T →ᵇ ℝ) (m : ℕ) : ∀ (f₀ : S →ᵇ ℝ) (g₀ : T →ᵇ ℝ),
      Tendsto (fun n => ∫ z, (prodFun f₀ g₀ * ∏ i ∈ range m, (1 - prodFun (f i) (g i))) z
        ∂(Q n : Measure (S × T))) atTop
        (𝓝 (∫ z, (prodFun f₀ g₀ * ∏ i ∈ range m, (1 - prodFun (f i) (g i))) z
          ∂(Q' : Measure (S × T)))) := by
  induction m with
  | zero =>
    intro f₀ g₀
    simpa only [range_zero, prod_empty, mul_one, prodFun_apply] using h f₀ g₀
  | succ m ih =>
    intro f₀ g₀
    have h1 : prodFun f₀ g₀ * ∏ i ∈ range (m + 1), (1 - prodFun (f i) (g i)) =
        prodFun f₀ g₀ * ∏ i ∈ range m, (1 - prodFun (f i) (g i)) -
          prodFun (f₀ * f m) (g₀ * g m) * ∏ i ∈ range m, (1 - prodFun (f i) (g i)) := by
      rw [prod_range_succ, ← prodFun_mul]
      ring
    have h2 (ρ : ProbabilityMeasure (S × T)) :
        ∫ z, (prodFun f₀ g₀ * ∏ i ∈ range (m + 1), (1 - prodFun (f i) (g i))) z
          ∂(ρ : Measure (S × T)) =
        ∫ z, (prodFun f₀ g₀ * ∏ i ∈ range m, (1 - prodFun (f i) (g i))) z ∂(ρ : Measure (S × T)) -
          ∫ z, (prodFun (f₀ * f m) (g₀ * g m) * ∏ i ∈ range m, (1 - prodFun (f i) (g i))) z
            ∂(ρ : Measure (S × T)) := by
      rw [h1, ← integral_sub (BoundedContinuousFunction.integrable _ _)
        (BoundedContinuousFunction.integrable _ _)]
      rfl
    simp only [h2]
    exact (ih f₀ g₀).sub (ih (f₀ * f m) (g₀ * g m))



theorem tendsto_of_integral_prod_mul [SecondCountableTopology S] [SecondCountableTopology T]
    [HasOuterApproxClosed S] [HasOuterApproxClosed T]
    (h : ∀ (f : S →ᵇ ℝ) (g : T →ᵇ ℝ), Tendsto (fun n => ∫ z, f z.1 * g z.2 ∂(Q n : Measure (S × T)))
      atTop (𝓝 (∫ z, f z.1 * g z.2 ∂(Q' : Measure (S × T))))) : Tendsto Q atTop (𝓝 Q') := by
  refine tendsto_of_forall_isOpen_le_liminf_nat' fun G hG => ?_
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_open_rectangles hG
  choose f hf0 hf1 hf2 hf3 using fun i => exists_inner_approx (hA i)
  choose g hg0 hg1 hg2 hg3 using fun i => exists_inner_approx (hB i)
  obtain ⟨H, hH⟩ : ∃ H : ℕ → S × T →ᵇ ℝ,
      H = fun k => 1 - ∏ i ∈ range k, (1 - prodFun (f i k) (g i k)) := ⟨_, rfl⟩
  have hHz (k : ℕ) (z : S × T) :
      H k z = 1 - ∏ i ∈ range k, (1 - f i k z.1 * g i k z.2) := by
    rw [hH]
    change 1 - (∏ i ∈ range k, (1 - prodFun (f i k) (g i k))) z = _
    rw [prod_apply_range]
    rfl
  have h01 (i k : ℕ) (z : S × T) :
      0 ≤ 1 - f i k z.1 * g i k z.2 ∧ 1 - f i k z.1 * g i k z.2 ≤ 1 :=
    ⟨sub_nonneg.2 ((mul_le_of_le_one_left (hg0 i k _) (hf1 i k _)).trans (hg1 i k _)),
      sub_le_self _ (mul_nonneg (hf0 i k _) (hg0 i k _))⟩
  have hH0 (k : ℕ) (z : S × T) : 0 ≤ H k z := by
    rw [hHz]
    exact sub_nonneg.2 (prod_le_one₀ (fun i _ => (h01 i k z).1) fun i _ => (h01 i k z).2)
  have hH1 (k : ℕ) (z : S × T) : H k z ≤ 1 := by
    rw [hHz]
    exact sub_le_self _ (prod_nonneg fun i _ => (h01 i k z).1)
  have hoff (k : ℕ) (z : S × T) (hz : z ∉ G) : H k z = 0 := by
    rw [hHz, prod_eq_one fun i _ => ?_, sub_self]
    have h1 : z ∉ A i ×ˢ B i := fun h1 => hz (hAB ▸ Set.mem_iUnion.2 ⟨i, h1⟩)
    rcases not_and_or.1 h1 with h2 | h2
    · rw [hf2 i k _ h2, zero_mul, sub_zero]
    · rw [hg2 i k _ h2, mul_zero, sub_zero]
  have hon (z : S × T) (hz : z ∈ G) : Tendsto (fun k => H k z) atTop (𝓝 1) := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hAB ▸ hz : z ∈ ⋃ i, A i ×ˢ B i)
    have h1 : Tendsto (fun k => f i k z.1 * g i k z.2) atTop (𝓝 1) := by
      simpa using (hf3 i _ hi.1).mul (hg3 i _ hi.2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_
      (Eventually.of_forall fun k => hH1 k z)
    filter_upwards [eventually_gt_atTop i] with k hk
    rw [hHz, ← mul_prod_erase _ _ (mem_range.2 hk)]
    have h2 : ∏ j ∈ (range k).erase i, (1 - f j k z.1 * g j k z.2) ≤ 1 :=
      prod_le_one₀ (fun j _ => (h01 j k z).1) fun j _ => (h01 j k z).2
    linarith [mul_le_of_le_one_right (h01 i k z).1 h2]
  have hind (k : ℕ) (z : S × T) : H k z ≤ G.indicator (fun _ => (1 : ℝ)) z := by
    by_cases hz : z ∈ G
    · rw [Set.indicator_of_mem hz]
      exact hH1 k z
    · rw [Set.indicator_of_notMem hz, hoff k z hz]
  have hGi (ρ : ProbabilityMeasure (S × T)) : ∫ z, G.indicator (fun _ => (1 : ℝ)) z
      ∂(ρ : Measure (S × T)) = ((ρ : Measure (S × T)) G).toReal := by
    rw [integral_indicator hG.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have hlim (k : ℕ) : Tendsto (fun n => ∫ z, H k z ∂(Q n : Measure (S × T))) atTop
      (𝓝 (∫ z, H k z ∂(Q' : Measure (S × T)))) := by
    have h1 := tendsto_integral_prod_compl h (fun i => f i k) (fun i => g i k) k 1 1
    have h2 : prodFun (1 : S →ᵇ ℝ) (1 : T →ᵇ ℝ) = 1 := by
      ext z
      exact mul_one _
    rw [h2, one_mul] at h1
    have h3 (ρ : ProbabilityMeasure (S × T)) : ∫ z, H k z ∂(ρ : Measure (S × T)) =
        1 - ∫ z, (∏ i ∈ range k, (1 - prodFun (f i k) (g i k))) z ∂(ρ : Measure (S × T)) := by
      have h4 : ∫ _, (1 : ℝ) ∂(ρ : Measure (S × T)) = 1 := by simp
      rw [← h4, ← integral_sub (integrable_const _) (BoundedContinuousFunction.integrable _ _), hH]
      rfl
    simp only [h3]
    exact h1.const_sub 1
  have h1 : Tendsto (fun k => ENNReal.ofReal (∫ z, H k z ∂(Q' : Measure (S × T)))) atTop
      (𝓝 ((Q' : Measure (S × T)) G)) := by
    have h2 : Tendsto (fun k => ∫ z, H k z ∂(Q' : Measure (S × T))) atTop
        (𝓝 (∫ z, G.indicator (fun _ => (1 : ℝ)) z ∂(Q' : Measure (S × T)))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun k => (BoundedContinuousFunction.integrable _ (H k)).aestronglyMeasurable)
        (integrable_const _) (fun k => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (hH0 k z)]
        exact hH1 k z
      · by_cases hz : z ∈ G
        · rw [Set.indicator_of_mem hz]
          exact hon z hz
        · rw [Set.indicator_of_notMem hz]
          simp only [hoff _ z hz]
          exact tendsto_const_nhds
    rw [hGi] at h2
    have h3 := (ENNReal.continuous_ofReal.tendsto _).comp h2
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _)] at h3
    exact h3
  refine le_of_tendsto' h1 fun k => ?_
  have h2 := (ENNReal.continuous_ofReal.tendsto _).comp (hlim k)
  rw [← h2.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
  refine ENNReal.ofReal_le_of_le_toReal ?_
  rw [← hGi]
  exact integral_mono (BoundedContinuousFunction.integrable _ (H k))
    ((integrable_const (1 : ℝ)).indicator hG.measurableSet) (hind k)

end Limit

end CovarianceLoss.GaussianInterval

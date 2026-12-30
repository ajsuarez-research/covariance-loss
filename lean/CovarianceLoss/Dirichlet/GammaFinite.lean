import CovarianceLoss.Dirichlet.GammaZero

namespace CovarianceLoss.Dirichlet

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BigOperators

noncomputable def gammaVectorMeasure {ι : Type*} [Fintype ι] (α : ι → ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun i => gammaMeasure0 (α i) 1

def gammaTotal {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := ∑ i, x i

noncomputable def gammaNormalized {ι : Type*} [Fintype ι] (x : ι → ℝ) : ι → ℝ :=
  fun i => x i / gammaTotal x

noncomputable def gammaJoint {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ × (ι → ℝ) :=
  (gammaTotal x, gammaNormalized x)

noncomputable def gammaNormalizedLaw {ι : Type*} [Fintype ι] (α : ι → ℝ) : Measure (ι → ℝ) :=
  (gammaVectorMeasure α).map gammaNormalized

def FiniteGammaAggregation {ι : Type*} [Fintype ι] (α : ι → ℝ) : Prop :=
  (gammaVectorMeasure α).map gammaJoint =
    (gammaMeasure0 (gammaTotal α) 1).prod (gammaNormalizedLaw α)

lemma isProbabilityMeasure_gammaMeasure0 {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    IsProbabilityMeasure (gammaMeasure0 a r) := by
  by_cases h : a = 0
  · subst a
    simp [gammaMeasure0]
    infer_instance
  · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm h)
    simp [gammaMeasure0, h]
    exact isProbabilityMeasure_gammaMeasure ha' hr

lemma isProbabilityMeasure_betaMeasure0 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) : IsProbabilityMeasure (betaMeasure0 a b) := by
  rcases ha.eq_or_lt with ha0 | ha
  · have ha0' : a = 0 := ha0.symm
    subst a
    simp [betaMeasure0]
    infer_instance
  · rcases hb.eq_or_lt with hb0 | hb
    · have hb0' : b = 0 := hb0.symm
      subst b
      simp [betaMeasure0, ha.ne']
      infer_instance
    · simp [betaMeasure0, ha.ne', hb.ne']
      exact isProbabilityMeasureBeta ha hb

noncomputable def gammaPairSumRatio (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + p.2, p.1 / (p.1 + p.2))

noncomputable def gammaEmbed {n : ℕ} (p : ℝ × (Fin n → ℝ)) : Fin (n + 1) → ℝ :=
  Fin.cons p.1 fun i => (1 - p.1) * p.2 i

noncomputable def gammaRebuild {n : ℕ} (p : (ℝ × ℝ) × (Fin n → ℝ)) :
    ℝ × (Fin (n + 1) → ℝ) :=
  (p.1.1, gammaEmbed (p.1.2, p.2))

lemma measurable_gammaPairSumRatio : Measurable gammaPairSumRatio :=
  (measurable_fst.add measurable_snd).prodMk
    (measurable_fst.div (measurable_fst.add measurable_snd))

lemma measurable_gammaEmbed {n : ℕ} : Measurable (gammaEmbed (n := n)) := by
  apply Measurable.of_eval
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [gammaEmbed] using
      (measurable_fst : Measurable (fun p : ℝ × (Fin n → ℝ) => p.1))
  · change Measurable (fun p : ℝ × (Fin n → ℝ) => (1 - p.1) * p.2 j)
    exact (measurable_const.sub measurable_fst).mul ((measurable_pi_apply j).comp measurable_snd)

lemma measurable_gammaRebuild {n : ℕ} : Measurable (gammaRebuild (n := n)) :=
  (measurable_fst.comp measurable_fst).prodMk
    (measurable_gammaEmbed.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

lemma map_gammaPairSumRatio0 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    ((gammaMeasure0 a 1).prod (gammaMeasure0 b 1)).map gammaPairSumRatio =
      (gammaMeasure0 (a + b) 1).prod (betaMeasure0 a b) := by
  let _ := isProbabilityMeasure_gammaMeasure0 ha zero_lt_one
  let _ := isProbabilityMeasure_gammaMeasure0 hb zero_lt_one
  let _ := isProbabilityMeasure_gammaMeasure0 (le_of_lt hab) zero_lt_one
  let _ := isProbabilityMeasure_betaMeasure0 ha hb hab
  let e := MeasurableEquiv.finTwoArrow (α := ℝ)
  have hsource := (measurePreserving_finTwoArrow_vec (gammaMeasure0 a 1)
    (gammaMeasure0 b 1)).map_eq
  have htarget := (measurePreserving_finTwoArrow_vec (gammaMeasure0 (a + b) 1)
    (betaMeasure0 a b)).map_eq
  calc
    ((gammaMeasure0 a 1).prod (gammaMeasure0 b 1)).map gammaPairSumRatio =
        ((Measure.pi ![gammaMeasure0 a 1, gammaMeasure0 b 1]).map e).map
          gammaPairSumRatio := by rw [hsource]
    _ = (Measure.pi ![gammaMeasure0 a 1, gammaMeasure0 b 1]).map
          (gammaPairSumRatio ∘ e) := Measure.map_map measurable_gammaPairSumRatio e.measurable
    _ = (Measure.pi ![gammaMeasure0 a 1, gammaMeasure0 b 1]).map
          (e ∘ gammaSumRatio) := by congr 1
    _ = ((Measure.pi ![gammaMeasure0 a 1, gammaMeasure0 b 1]).map gammaSumRatio).map e :=
      (Measure.map_map e.measurable measurable_gammaSumRatio).symm
    _ = (gammaBetaIndependentMeasure0 a b).map e :=
      congrArg (fun μ : Measure GammaPlane => μ.map e) (map_gammaSumRatio0 ha hb hab)
    _ = (gammaMeasure0 (a + b) 1).prod (betaMeasure0 a b) := htarget

lemma measurable_gammaTotal {ι : Type*} [Fintype ι] : Measurable (gammaTotal (ι := ι)) := by
  exact Finset.univ.measurable_sum fun i _ => measurable_pi_apply i

lemma measurable_gammaNormalized {ι : Type*} [Fintype ι] :
    Measurable (gammaNormalized (ι := ι)) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_pi_apply i).div measurable_gammaTotal

lemma measurable_gammaJoint {ι : Type*} [Fintype ι] : Measurable (gammaJoint (ι := ι)) :=
  measurable_gammaTotal.prodMk measurable_gammaNormalized

lemma gammaVectorMeasure_map_eval {ι : Type*} [Fintype ι] {α : ι → ℝ}
    (hα : ∀ i, 0 ≤ α i) (j : ι) :
    (gammaVectorMeasure α).map (Function.eval j) = gammaMeasure0 (α j) 1 := by
  classical
  let _ : ∀ i, IsProbabilityMeasure (gammaMeasure0 (α i) 1) :=
    fun i => isProbabilityMeasure_gammaMeasure0 (hα i) zero_lt_one
  let _ : ∀ i, SigmaFinite (gammaMeasure0 (α i) 1) := fun i => inferInstance
  rw [gammaVectorMeasure, Measure.pi_map_eval]
  have hprod : (∏ k ∈ Finset.univ.erase j, (gammaMeasure0 (α k) 1) Set.univ) = 1 := by
    exact Finset.prod_eq_one fun k hk => measure_univ
  rw [hprod, one_smul]

lemma gammaMeasure0_Iio_eq_zero {a : ℝ} (ha : 0 ≤ a) : gammaMeasure0 a 1 (Iio 0) = 0 := by
  by_cases h : a = 0
  · subst a
    simp [gammaMeasure0]
  · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm h)
    rw [gammaMeasure0, ite_eq_right h]
    exact measure_mono_null Iio_subset_Iic_self (gammaMeasure_Iic_eq_zero' ha' zero_lt_one)

lemma ae_gammaVector_nonneg {ι : Type*} [Fintype ι] {α : ι → ℝ}
    (hα : ∀ i, 0 ≤ α i) (j : ι) : ∀ᵐ x ∂gammaVectorMeasure α, 0 ≤ x j := by
  have hz : (gammaVectorMeasure α) ((fun x => x j) ⁻¹' Iio 0) = 0 := by
    rw [← Measure.map_apply (measurable_pi_apply j) measurableSet_Iio,
      gammaVectorMeasure_map_eval hα j]
    exact gammaMeasure0_Iio_eq_zero (hα j)
  exact (measure_eq_zero_iff_ae_notMem.mp hz).mono fun x hx => not_lt.mp hx

lemma ae_gammaVector_pos {ι : Type*} [Fintype ι] {α : ι → ℝ}
    (hα : ∀ i, 0 ≤ α i) {j : ι} (hj : 0 < α j) : ∀ᵐ x ∂gammaVectorMeasure α, 0 < x j := by
  have hz : (gammaVectorMeasure α) ((fun x => x j) ⁻¹' Iic 0) = 0 := by
    rw [← Measure.map_apply (measurable_pi_apply j) measurableSet_Iic,
      gammaVectorMeasure_map_eval hα j, gammaMeasure0, ite_eq_right hj.ne']
    exact gammaMeasure_Iic_eq_zero' hj zero_lt_one
  exact (measure_eq_zero_iff_ae_notMem.mp hz).mono fun x hx => not_le.mp hx

lemma ae_gammaTotal_pos {ι : Type*} [Fintype ι] {α : ι → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hsum : 0 < gammaTotal α) : ∀ᵐ x ∂gammaVectorMeasure α, 0 < gammaTotal x := by
  change 0 < ∑ i, α i at hsum
  obtain ⟨j, _, hj⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => hα i)).mp hsum
  have hnonneg : ∀ᵐ x ∂gammaVectorMeasure α, ∀ i, 0 ≤ x i := by
    exact ae_all_iff.mpr fun i => ae_gammaVector_nonneg hα i
  filter_upwards [hnonneg, ae_gammaVector_pos hα hj] with x hx hxj
  exact Finset.sum_pos' (fun i _ => hx i) ⟨j, Finset.mem_univ _, hxj⟩

lemma gammaJoint_cons {n : ℕ} (x : ℝ) (y : Fin n → ℝ) (hy : ∀ i, 0 ≤ y i)
    (hs : 0 < x + gammaTotal y) :
    gammaJoint (Fin.cons x y) =
      gammaRebuild (gammaPairSumRatio (x, gammaTotal y), gammaNormalized y) := by
  have hsum : gammaTotal (Fin.cons x y) = x + gammaTotal y := Fin.sum_univ_succ _
  apply Prod.ext
  · exact hsum
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change x / gammaTotal (Fin.cons x y) = x / (x + gammaTotal y)
      rw [hsum]
    · change y j / gammaTotal (Fin.cons x y) =
        (1 - x / (x + gammaTotal y)) * (y j / gammaTotal y)
      rw [hsum]
      by_cases hy0 : y j = 0
      · simp [hy0]
      · have hle : y j ≤ gammaTotal y :=
          Finset.single_le_sum (fun i _ => hy i) (Finset.mem_univ j)
        have ht0 : gammaTotal y ≠ 0 := by
          intro ht0
          rw [ht0] at hle
          exact hy0 (le_antisymm hle (hy j))
        field_simp [hs.ne', ht0]
        ring

lemma gammaVectorMeasure_eq_dirac_of_sum_eq_zero {ι : Type*} [Fintype ι] {α : ι → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hsum : gammaTotal α = 0) :
    gammaVectorMeasure α = Measure.dirac (fun _ => 0) := by
  classical
  have hzero : ∀ i, α i = 0 := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hα i)).mp hsum
    exact fun i => hz i (Finset.mem_univ i)
  rw [gammaVectorMeasure]
  simp_rw [hzero, gammaMeasure0, ite_true]
  apply Measure.pi_eq
  intro s hs
  simp only [Measure.dirac_apply' _ (hs _), Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  by_cases h : ∀ i, (0 : ℝ) ∈ s i
  · have hm : (fun _ => 0) ∈ Set.univ.pi s := fun i _ => h i
    rw [Set.indicator_of_mem hm]
    symm
    exact Finset.prod_eq_one fun i _ => Set.indicator_of_mem (h i) _
  · push Not at h
    obtain ⟨j, hj⟩ := h
    have hm : (fun _ => 0) ∉ Set.univ.pi s := fun hm => hj (hm j (Set.mem_univ j))
    rw [Set.indicator_of_notMem hm]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)

lemma finiteGammaAggregation_of_sum_eq_zero {ι : Type*} [Fintype ι] {α : ι → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hsum : gammaTotal α = 0) : FiniteGammaAggregation α := by
  have hvec := gammaVectorMeasure_eq_dirac_of_sum_eq_zero hα hsum
  have hn : gammaNormalized (fun _ : ι => 0) = (fun _ => 0) := by
    funext i
    simp [gammaNormalized, gammaTotal]
  have hnorm : gammaNormalizedLaw α = Measure.dirac (fun _ => 0) := by
    rw [gammaNormalizedLaw, hvec, Measure.map_dirac' measurable_gammaNormalized, hn]
  unfold FiniteGammaAggregation
  rw [hvec, Measure.map_dirac' measurable_gammaJoint, hnorm, hsum]
  simp [gammaMeasure0, gammaJoint, gammaTotal, Measure.dirac_prod_dirac, hn]

theorem finiteGammaAggregation : ∀ {n : ℕ} (α : Fin n → ℝ),
    (∀ i, 0 ≤ α i) → FiniteGammaAggregation α := by
  intro n
  induction n with
  | zero =>
      intro α hα
      apply finiteGammaAggregation_of_sum_eq_zero hα
      simp [gammaTotal]
  | succ n ih =>
      intro α hα
      by_cases hzero : gammaTotal α = 0
      · exact finiteGammaAggregation_of_sum_eq_zero hα hzero
      have hsum : 0 < gammaTotal α :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hα i) (Ne.symm hzero)
      let β : Fin n → ℝ := fun i => α i.succ
      have hβ : ∀ i, 0 ≤ β i := fun i => hα i.succ
      have htail : FiniteGammaAggregation β := ih β hβ
      have hβtotal : 0 ≤ gammaTotal β := Finset.sum_nonneg fun i _ => hβ i
      have hαtotal : gammaTotal α = α 0 + gammaTotal β := by
        simpa [gammaTotal, β] using Fin.sum_univ_succ (fun i => α i)
      have hab : 0 < α 0 + gammaTotal β := by rwa [← hαtotal]
      let _ : ∀ i, IsProbabilityMeasure (gammaMeasure0 (α i) 1) :=
        fun i => isProbabilityMeasure_gammaMeasure0 (hα i) zero_lt_one
      let _ : ∀ i, IsProbabilityMeasure (gammaMeasure0 (β i) 1) :=
        fun i => isProbabilityMeasure_gammaMeasure0 (hβ i) zero_lt_one
      let _ : IsProbabilityMeasure (gammaVectorMeasure β) := by
        unfold gammaVectorMeasure
        infer_instance
      let _ : IsProbabilityMeasure (gammaNormalizedLaw β) := ⟨by
        rw [gammaNormalizedLaw, Measure.map_apply measurable_gammaNormalized MeasurableSet.univ]
        simp⟩
      let _ := isProbabilityMeasure_gammaMeasure0 hβtotal zero_lt_one
      let _ := isProbabilityMeasure_gammaMeasure0 (le_of_lt hsum) zero_lt_one
      let _ := isProbabilityMeasure_betaMeasure0 (hα 0) hβtotal hab
      let _ : IsProbabilityMeasure
          (((betaMeasure0 (α 0) (gammaTotal β)).prod (gammaNormalizedLaw β)).map gammaEmbed) := ⟨by
        rw [Measure.map_apply measurable_gammaEmbed MeasurableSet.univ]
        simp⟩
      let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
      have hmp : MeasurePreserving e (gammaVectorMeasure α)
          ((gammaMeasure0 (α 0) 1).prod (gammaVectorMeasure β)) := by
        simpa [e, gammaVectorMeasure, β, Fin.succAbove_zero] using
          (measurePreserving_piFinSuccAbove (fun i => gammaMeasure0 (α i) 1) 0)
      have heq (p : ℝ × (Fin n → ℝ)) : e.symm p = Fin.cons p.1 p.2 := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      have hgood : ∀ᵐ p ∂(gammaMeasure0 (α 0) 1).prod (gammaVectorMeasure β),
          0 < p.1 + gammaTotal p.2 ∧ ∀ i, 0 ≤ p.2 i := by
        have hae : ∀ᵐ x ∂gammaVectorMeasure α,
            0 < gammaTotal x ∧ ∀ (i : Fin n), 0 ≤ x i.succ := by
          filter_upwards [ae_gammaTotal_pos hα hsum,
            ae_all_iff.mpr fun (i : Fin n) => ae_gammaVector_nonneg hα i.succ] with x hx hxi
          exact ⟨hx, hxi⟩
        have htr := hmp.symm.quasiMeasurePreserving.ae hae
        filter_upwards [htr] with p hp
        rw [heq] at hp
        simpa only [gammaTotal, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] using hp
      have hK : Measurable (Prod.map (id : ℝ → ℝ) (gammaJoint (ι := Fin n))) :=
        measurable_id.prodMap measurable_gammaJoint
      have hH : Measurable (MeasurableEquiv.prodAssoc.symm :
          (ℝ × (ℝ × (Fin n → ℝ))) ≃ᵐ ((ℝ × ℝ) × (Fin n → ℝ))) :=
        MeasurableEquiv.prodAssoc.symm.measurable
      have hG : Measurable (Prod.map gammaPairSumRatio (id : (Fin n → ℝ) → (Fin n → ℝ))) :=
        measurable_gammaPairSumRatio.prodMap measurable_id
      have hF : Measurable (gammaRebuild (n := n)) := measurable_gammaRebuild
      have hcomp : (gammaJoint ∘ e.symm) =ᵐ[(gammaMeasure0 (α 0) 1).prod (gammaVectorMeasure β)]
          ((gammaRebuild ∘ Prod.map gammaPairSumRatio id) ∘ MeasurableEquiv.prodAssoc.symm) ∘
            Prod.map id gammaJoint := by
        filter_upwards [hgood] with p hp
        change gammaJoint (e.symm p) =
          gammaRebuild (gammaPairSumRatio (p.1, gammaTotal p.2), gammaNormalized p.2)
        rw [heq]
        exact gammaJoint_cons p.1 p.2 hp.2 hp.1
      have hmapK : ((gammaMeasure0 (α 0) 1).prod (gammaVectorMeasure β)).map
          (Prod.map id gammaJoint) =
          (gammaMeasure0 (α 0) 1).prod ((gammaVectorMeasure β).map gammaJoint) := by
        rw [← Measure.map_prod_map _ _ measurable_id measurable_gammaJoint, Measure.map_id]
      have hassoc : ((gammaMeasure0 (α 0) 1).prod
          ((gammaMeasure0 (gammaTotal β) 1).prod (gammaNormalizedLaw β))).map
            MeasurableEquiv.prodAssoc.symm =
          ((gammaMeasure0 (α 0) 1).prod (gammaMeasure0 (gammaTotal β) 1)).prod
            (gammaNormalizedLaw β) :=
        (measurePreserving_prodAssoc (gammaMeasure0 (α 0) 1) (gammaMeasure0 (gammaTotal β) 1)
          (gammaNormalizedLaw β)).symm.map_eq
      have hmapG : (((gammaMeasure0 (α 0) 1).prod (gammaMeasure0 (gammaTotal β) 1)).prod
          (gammaNormalizedLaw β)).map (Prod.map gammaPairSumRatio id) =
          ((gammaMeasure0 (gammaTotal α) 1).prod (betaMeasure0 (α 0) (gammaTotal β))).prod
            (gammaNormalizedLaw β) := by
        rw [← Measure.map_prod_map _ _ measurable_gammaPairSumRatio measurable_id,
          map_gammaPairSumRatio0 (hα 0) hβtotal hab, Measure.map_id, ← hαtotal]
      have hfull : (gammaVectorMeasure α).map gammaJoint =
          (gammaMeasure0 (gammaTotal α) 1).prod
            (((betaMeasure0 (α 0) (gammaTotal β)).prod (gammaNormalizedLaw β)).map gammaEmbed) := by
        calc
          (gammaVectorMeasure α).map gammaJoint =
              ((gammaVectorMeasure α).map e).map (gammaJoint ∘ e.symm) := by
            rw [Measure.map_map (measurable_gammaJoint.comp e.symm.measurable) e.measurable]
            apply Measure.map_congr
            filter_upwards with x
            simp
          _ = ((gammaMeasure0 (α 0) 1).prod (gammaVectorMeasure β)).map
                (gammaJoint ∘ e.symm) := by rw [hmp.map_eq]
          _ = ((gammaMeasure0 (α 0) 1).prod (gammaVectorMeasure β)).map
                (((gammaRebuild ∘ Prod.map gammaPairSumRatio id) ∘
                  MeasurableEquiv.prodAssoc.symm) ∘ Prod.map id gammaJoint) :=
            Measure.map_congr hcomp
          _ = (((((gammaMeasure0 (α 0) 1).prod (gammaVectorMeasure β)).map
                  (Prod.map id gammaJoint)).map MeasurableEquiv.prodAssoc.symm).map
                  (Prod.map gammaPairSumRatio id)).map gammaRebuild := by
            rw [Measure.map_map hF hG, Measure.map_map (hF.comp hG) hH,
              Measure.map_map ((hF.comp hG).comp hH) hK]
          _ = (((((gammaMeasure0 (α 0) 1).prod ((gammaVectorMeasure β).map gammaJoint)).map
                  MeasurableEquiv.prodAssoc.symm).map (Prod.map gammaPairSumRatio id)).map
                  gammaRebuild) := by rw [hmapK]
          _ = (((((gammaMeasure0 (α 0) 1).prod
                  ((gammaMeasure0 (gammaTotal β) 1).prod (gammaNormalizedLaw β))).map
                  MeasurableEquiv.prodAssoc.symm).map (Prod.map gammaPairSumRatio id)).map
                  gammaRebuild) := by rw [show (gammaVectorMeasure β).map gammaJoint =
                    (gammaMeasure0 (gammaTotal β) 1).prod (gammaNormalizedLaw β) from htail]
          _ = ((((gammaMeasure0 (α 0) 1).prod (gammaMeasure0 (gammaTotal β) 1)).prod
                  (gammaNormalizedLaw β)).map (Prod.map gammaPairSumRatio id)).map
                  gammaRebuild := by rw [hassoc]
          _ = (((gammaMeasure0 (gammaTotal α) 1).prod
                  (betaMeasure0 (α 0) (gammaTotal β))).prod (gammaNormalizedLaw β)).map
                  gammaRebuild := by rw [hmapG]
          _ = (((gammaMeasure0 (gammaTotal α) 1).prod
                  (betaMeasure0 (α 0) (gammaTotal β))).prod (gammaNormalizedLaw β)).map
                  ((Prod.map id gammaEmbed) ∘ MeasurableEquiv.prodAssoc) := by
            apply Measure.map_congr
            filter_upwards with p
            rfl
          _ = ((((gammaMeasure0 (gammaTotal α) 1).prod
                  (betaMeasure0 (α 0) (gammaTotal β))).prod (gammaNormalizedLaw β)).map
                  MeasurableEquiv.prodAssoc).map (Prod.map id gammaEmbed) :=
            (Measure.map_map (measurable_id.prodMap measurable_gammaEmbed)
              MeasurableEquiv.prodAssoc.measurable).symm
          _ = ((gammaMeasure0 (gammaTotal α) 1).prod
                  ((betaMeasure0 (α 0) (gammaTotal β)).prod (gammaNormalizedLaw β))).map
                  (Prod.map id gammaEmbed) := by rw [Measure.prodAssoc_prod]
          _ = (gammaMeasure0 (gammaTotal α) 1).prod
                  (((betaMeasure0 (α 0) (gammaTotal β)).prod (gammaNormalizedLaw β)).map
                    gammaEmbed) := by
            rw [← Measure.map_prod_map _ _ measurable_id measurable_gammaEmbed, Measure.map_id]
      have hnorm : gammaNormalizedLaw α =
          ((betaMeasure0 (α 0) (gammaTotal β)).prod (gammaNormalizedLaw β)).map gammaEmbed := by
        have hleft : ((gammaVectorMeasure α).map gammaJoint).map Prod.snd =
            gammaNormalizedLaw α := by
          rw [Measure.map_map measurable_snd measurable_gammaJoint]
          rfl
        have hright : ((gammaMeasure0 (gammaTotal α) 1).prod
            (((betaMeasure0 (α 0) (gammaTotal β)).prod (gammaNormalizedLaw β)).map
              gammaEmbed)).map Prod.snd =
            ((betaMeasure0 (α 0) (gammaTotal β)).prod (gammaNormalizedLaw β)).map gammaEmbed := by
          rw [Measure.map_snd_prod, measure_univ, one_smul]
        have hn := congrArg (fun μ : Measure (ℝ × (Fin (n + 1) → ℝ)) => μ.map Prod.snd) hfull
        rw [hleft, hright] at hn
        exact hn
      unfold FiniteGammaAggregation
      rw [hnorm]
      exact hfull

end CovarianceLoss.Dirichlet

import CovarianceLoss.GaussianInterval.RareRule
import CovarianceLoss.SequenceTransfer.CidFrequencies
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Order.Group.Lattice


















namespace CovarianceLoss.SequenceTransfer

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.Interior
open scoped ENNReal Topology symmDiff

universe u

variable {S : Type u} {D D₀ : Set (Set S)}

section Norm

variable {g h : Set S → ℝ} {b : ℝ}

 
noncomputable def classNorm (D : Set (Set S)) (g : Set S → ℝ) : ℝ := ⨆ B : D, |g B|

theorem classNorm_nonneg (D : Set (Set S)) (g : Set S → ℝ) : 0 ≤ classNorm D g :=
  Real.iSup_nonneg fun _ => abs_nonneg _

theorem classNorm_le (hb : 0 ≤ b) (h : ∀ B ∈ D, |g B| ≤ b) : classNorm D g ≤ b :=
  Real.iSup_le (fun B => h B B.2) hb

theorem abs_le_classNorm (hb : ∀ B ∈ D, |g B| ≤ b) {B : Set S} (hB : B ∈ D) :
    |g B| ≤ classNorm D g :=
  le_ciSup (f := fun B : D => |g B|) ⟨b, Set.forall_mem_range.2 fun B => hb B B.2⟩ ⟨B, hB⟩

theorem classNorm_mono (hD : D₀ ⊆ D) (hb : ∀ B ∈ D, |g B| ≤ b) :
    classNorm D₀ g ≤ classNorm D g :=
  Real.iSup_le (fun B => abs_le_classNorm hb (hD B.2)) (classNorm_nonneg D g)

theorem classNorm_congr (h1 : ∀ B ∈ D, g B = h B) : classNorm D g = classNorm D h :=
  iSup_congr fun B => by rw [h1 B B.2]

theorem mul_classNorm {c : ℝ} (hc : 0 ≤ c) (D : Set (Set S)) (g : Set S → ℝ) :
    c * classNorm D g = classNorm D fun B => c * g B := by
  rw [classNorm, Real.mul_iSup_of_nonneg hc]
  exact iSup_congr fun B => by rw [abs_mul, abs_of_nonneg hc]

theorem classNorm_le_add (hg : ∀ B ∈ D, |g B| ≤ b) (hh : ∀ B ∈ D, |h B| ≤ b) :
    classNorm D g ≤ classNorm D h + classNorm D fun B => g B - h B := by
  have h1 : ∀ B ∈ D, |g B - h B| ≤ 2 * b := fun B hB =>
    (abs_sub _ _).trans (by linarith [hg B hB, hh B hB])
  refine classNorm_le (add_nonneg (classNorm_nonneg D h) (classNorm_nonneg D _)) fun B hB => ?_
  have h2 := abs_le_classNorm hh hB
  have h3 := abs_le_classNorm h1 hB
  have h4 := abs_add_le (h B) (g B - h B)
  rw [add_sub_cancel] at h4
  linarith

 
theorem abs_classNorm_sub_le (hg : ∀ B ∈ D, |g B| ≤ b) (hh : ∀ B ∈ D, |h B| ≤ b) :
    |classNorm D g - classNorm D h| ≤ classNorm D fun B => g B - h B := by
  have h1 := classNorm_le_add hg hh
  have h2 := classNorm_le_add hh hg
  have h3 : (classNorm D fun B => h B - g B) = classNorm D fun B => g B - h B :=
    iSup_congr fun B => abs_sub_comm _ _
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem measurable_classNorm {Ω : Type*} {m : MeasurableSpace Ω} (hD : D₀.Countable)
    {G : Ω → Set S → ℝ} (hG : ∀ B ∈ D₀, Measurable fun ω => G ω B) :
    Measurable fun ω => classNorm D₀ (G ω) := by
  have := hD.to_subtype
  exact Measurable.iSup fun B : D₀ => measurable_abs.comp (hG B B.2)

end Norm

section Determined

variable [MeasurableSpace S]



structure Determines (D₀ D : Set (Set S)) : Prop where
  countable : D₀.Countable
  subset : D₀ ⊆ D
  measurableSet : ∀ B ∈ D, MeasurableSet B
  classNorm_eq : ∀ (ν₁ ν₂ : Measure S) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂],
    (classNorm D₀ fun B => ν₁.real B - ν₂.real B) = classNorm D fun B => ν₁.real B - ν₂.real B

theorem abs_real_sub_real_le_one (ν₁ ν₂ : Measure S) [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] (B : Set S) : |ν₁.real B - ν₂.real B| ≤ 1 := by
  have h1 : ν₁.real B ≤ 1 := measureReal_le_one
  have h2 : ν₂.real B ≤ 1 := measureReal_le_one
  have h3 : 0 ≤ ν₁.real B := measureReal_nonneg
  have h4 : 0 ≤ ν₂.real B := measureReal_nonneg
  exact abs_le.2 ⟨by linarith, by linarith⟩

 
theorem determines_self (hc : D.Countable) (hm : ∀ B ∈ D, MeasurableSet B) : Determines D D where
  countable := hc
  subset := subset_rfl
  measurableSet := hm
  classNorm_eq _ _ _ _ := rfl



theorem determines_of_approx (hc : D₀.Countable) (hs : D₀ ⊆ D) (hm : ∀ B ∈ D, MeasurableSet B)
    (h : ∀ ν : Measure S, IsProbabilityMeasure ν → ∀ B ∈ D, ∀ ε > 0,
      ∃ B₀ ∈ D₀, ν.real (B ∆ B₀) < ε) : Determines D₀ D where
  countable := hc
  subset := hs
  measurableSet := hm
  classNorm_eq ν₁ ν₂ _ _ := by
    have hb (D : Set (Set S)) : ∀ B ∈ D, |ν₁.real B - ν₂.real B| ≤ 1 :=
      fun B _ => abs_real_sub_real_le_one ν₁ ν₂ B
    refine le_antisymm (classNorm_mono hs (hb D))
      (classNorm_le (classNorm_nonneg _ _) fun B hB => le_of_forall_pos_le_add fun ε hε => ?_)
    let ν : Measure S := (2⁻¹ : ℝ≥0∞) • (ν₁ + ν₂)
    have hν : IsProbabilityMeasure ν := ⟨by
      rw [smul_apply, add_apply, measure_univ, measure_univ, smul_eq_mul,
        one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩
    obtain ⟨B₀, hB₀, h1⟩ := h ν hν B hB (ε / 2) (half_pos hε)
    have h2 : ν.real (B ∆ B₀) = (ν₁.real (B ∆ B₀) + ν₂.real (B ∆ B₀)) / 2 := by
      rw [measureReal_ennreal_smul_apply, measureReal_add_apply, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat]
      ring
    have h3 (ν : Measure S) [IsProbabilityMeasure ν] :
        |ν.real B - ν.real B₀| ≤ ν.real (B ∆ B₀) :=
      abs_measureReal_sub_le_measureReal_symmDiff (hm B hB).nullMeasurableSet
        (hm B₀ (hs hB₀)).nullMeasurableSet
    have h4 := abs_le.1 (abs_le_classNorm (hb D₀) hB₀)
    have h5 := abs_le.1 (h3 ν₁)
    have h6 := abs_le.1 (h3 ν₂)
    exact abs_le.2 ⟨by linarith, by linarith⟩

 
theorem determines_of_iInter (hc : D₀.Countable) (hs : D₀ ⊆ D) (hm : ∀ B ∈ D, MeasurableSet B)
    (h : ∀ B ∈ D, ∃ u : ℕ → Set S, (∀ n, u n ∈ D₀) ∧ Antitone u ∧ B = ⋂ n, u n) :
    Determines D₀ D := by
  refine determines_of_approx hc hs hm fun ν _ B hB ε hε => ?_
  obtain ⟨u, hu, ha, hBu⟩ := h B hB
  have h1 : Tendsto (fun n => ν.real (u n)) atTop (𝓝 (ν.real B)) := by
    rw [hBu]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iInter_atTop
      (fun n => (hm _ (hs (hu n))).nullMeasurableSet) ha ⟨0, measure_ne_top _ _⟩)
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists
  have h2 : B ⊆ u n := hBu.le.trans (Set.iInter_subset _ _)
  refine ⟨u n, hu n, ?_⟩
  rw [symmDiff_of_le h2, measureReal_sdiff h2 (hm B hB)]
  linarith

 
theorem exists_determines_measurableSet [MeasurableSpace.CountablyGenerated S] :
    ∃ D₀ : Set (Set S), Determines D₀ {B | MeasurableSet B} := by
  have hg : ‹MeasurableSpace S› = MeasurableSpace.generateFrom
      (generateSetAlgebra (MeasurableSpace.countableGeneratingSet S)) := by
    rw [generateFrom_generateSetAlgebra_eq, MeasurableSpace.generateFrom_countableGeneratingSet]
  refine ⟨generateSetAlgebra (MeasurableSpace.countableGeneratingSet S), determines_of_approx
    (countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet)
    (fun B hB => ?_) (fun B hB => hB) fun ν _ B hB ε hε => ?_⟩
  · exact hg ▸ MeasurableSpace.measurableSet_generateFrom hB
  · obtain ⟨t, ht, h1⟩ := (Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite ν
      isSetAlgebra_generateSetAlgebra hg).approx B hB (measure_ne_top _ _) ε hε
    exact ⟨t, ht, (ENNReal.toReal_lt_of_lt_ofReal h1)⟩

end Determined

section HalfLines



theorem determines_Iic_pi {ι : Type*} [Finite ι] :
    Determines (Set.range fun q : ι → ℚ => Set.Iic fun i => (q i : ℝ))
      (Set.range fun t : ι → ℝ => Set.Iic t) := by
  refine determines_of_iInter (Set.countable_range _) ?_ ?_ ?_
  · rintro _ ⟨q, rfl⟩
    exact ⟨fun i => q i, rfl⟩
  · rintro _ ⟨t, rfl⟩
    exact measurableSet_Iic
  · rintro _ ⟨t, rfl⟩
    choose u hu h1 h2 using fun i => Real.exists_seq_rat_strictAnti_tendsto (t i)
    refine ⟨fun n => Set.Iic fun i => (u i n : ℝ), fun n => ⟨fun i => u i n, rfl⟩,
      fun n m hnm => Set.Iic_subset_Iic.2 fun i => Rat.cast_le.2 ((hu i).antitone hnm), ?_⟩
    refine Set.ext fun y => ⟨fun hy => Set.mem_iInter.2 fun n i => (hy i).trans (h1 i n).le,
      fun hy i => ge_of_tendsto' (h2 i) fun n => Set.mem_iInter.1 hy n i⟩

 
theorem determines_Iic :
    Determines (Set.range fun q : ℚ => Set.Iic (q : ℝ)) (Set.range fun t : ℝ => Set.Iic t) := by
  refine determines_of_iInter (Set.countable_range _) ?_ ?_ ?_
  · rintro _ ⟨q, rfl⟩
    exact ⟨q, rfl⟩
  · rintro _ ⟨t, rfl⟩
    exact measurableSet_Iic
  · rintro _ ⟨t, rfl⟩
    obtain ⟨u, hu, h1, h2⟩ := Real.exists_seq_rat_strictAnti_tendsto t
    refine ⟨fun n => Set.Iic (u n : ℝ), fun n => ⟨u n, rfl⟩,
      fun n m hnm => Set.Iic_subset_Iic.2 (Rat.cast_le.2 (hu.antitone hnm)), ?_⟩
    exact Set.ext fun y => ⟨fun hy => Set.mem_iInter.2 fun n => (Set.mem_Iic.1 hy).trans (h1 n).le,
      fun hy => ge_of_tendsto' h2 fun n => Set.mem_iInter.1 hy n⟩

end HalfLines

section Prediction

variable [MeasurableSpace S] {P : Measure (ℕ → S)} {B : Set S} {n : ℕ}

 
theorem real_empiricalLaw_samplePrefix (hB : MeasurableSet B) (n : ℕ) (ω : ℕ → S) :
    (empiricalLaw (samplePrefix n ω)).real B = frequency B n ω := by
  rw [real_empiricalLaw _ hB, empiricalMean_real]
  rfl

 
theorem prediction_ae_eq [IsFiniteMeasure P] {κ : Kernel (Fin n → S) S} [IsMarkovKernel κ]
    (h : HasCondDistrib (fun ω => ω n) (samplePrefix n) κ P) (hB : MeasurableSet B) :
    prediction P B n =ᵐ[P] fun ω => (κ (samplePrefix n ω)).real B := by
  have hpre := measurable_samplePrefix (E := S) n
  have hκ : Measurable fun x : Fin n → S => κ x B := κ.measurable_coe hB
  have hm : Measurable fun ω : ℕ → S => (samplePrefix n ω, ω n) :=
    hpre.prodMk (measurable_pi_apply n)
  have hi : Integrable (fun ω => (κ (samplePrefix n ω)).real B) P :=
    Integrable.of_bound (hκ.ennreal_toReal.comp hpre).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((prefixFiltration S).le n)
    (integrable_hit hB n) (fun s _ _ => hi.integrableOn) (fun s hs _ => ?_) ?_).symm
  · obtain ⟨A, hA, rfl⟩ := hs
    have h1 : P.real (samplePrefix n ⁻¹' A ∩ {ω | ω n ∈ B}) =
        (P.map fun ω => (samplePrefix n ω, ω n)).real (A ×ˢ B) := by
      rw [map_measureReal_apply hm (hA.prod hB)]
      rfl
    have h2 : ∫⁻ x in A, κ x B ∂(P.map (samplePrefix n)) =
        ∫⁻ ω in samplePrefix n ⁻¹' A, κ (samplePrefix n ω) B ∂P :=
      setLIntegral_map hA hκ hpre
    rw [setIntegral_hit hB]
    refine Eq.trans ?_ h1.symm
    rw [h.map_eq, measureReal_def, Measure.compProd_apply_prod hA hB, h2]
    exact integral_toReal (hκ.comp hpre).aemeasurable (ae_of_all _ fun ω => measure_lt_top _ _)
  · exact (hκ.ennreal_toReal.comp
      (comap_measurable (samplePrefix n))).stronglyMeasurable.aestronglyMeasurable

 
theorem sqrt_mul_classNorm_eq (hD : Determines D₀ D) (κ : Kernel (Fin n → S) S) [IsMarkovKernel κ]
    (ω : ℕ → S) : (√n * classNorm D fun B =>
      (empiricalLaw (samplePrefix n ω)).real B - (κ (samplePrefix n ω)).real B) =
        classNorm D₀ fun B => √n * (frequency B n ω - (κ (samplePrefix n ω)).real B) := by
  rw [← mul_classNorm (Real.sqrt_nonneg _)]
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · rw [Nat.cast_zero, Real.sqrt_zero, zero_mul, zero_mul]
  · have : NeZero n := ⟨h0.ne'⟩
    rw [← hD.classNorm_eq]
    congr 1
    exact classNorm_congr fun B hB => by
      rw [real_empiricalLaw_samplePrefix (hD.measurableSet B (hD.subset hB))]

end Prediction

end CovarianceLoss.SequenceTransfer

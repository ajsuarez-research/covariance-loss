import CovarianceLoss.Intervention.FairCoin
import CovarianceLoss.Intervention.LongFreeze
import CovarianceLoss.SpectralCollapse.MetropolisRule

















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open CovarianceLoss.SpectralCollapse
open scoped ENNReal NNReal Topology lp

universe u

section FiniteLoss

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Fintype E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem featureVariance_eq_sum (μ : Measure E) [IsFiniteMeasure μ] (Φ : E → F) :
    featureVariance μ Φ = ∑ y, μ.real {y} * ‖Φ y‖ ^ 2 - ‖∑ y, μ.real {y} • Φ y‖ ^ 2 := by
  rw [featureVariance, integral_fintype .of_finite, integral_fintype .of_finite]
  simp only [smul_eq_mul]

theorem featureVariance_mem (μ : Measure E) [IsProbabilityMeasure μ] (Φ : E → F) :
    0 ≤ featureVariance μ Φ ∧ featureVariance μ Φ ≤ ∑ y, ‖Φ y‖ ^ 2 := by
  constructor
  · rw [featureVariance_eq .of_discrete]
    exact integral_nonneg fun _ => sq_nonneg _
  · rw [featureVariance_eq_sum]
    refine (sub_le_self _ (sq_nonneg _)).trans (sum_le_sum fun y _ => ?_)
    exact mul_le_of_le_one_left (sq_nonneg _) measureReal_le_one

omit [CompleteSpace F] in
theorem kernelLoss_eq_sum (q : Measure E) [IsFiniteMeasure q] (K : Kernel E E) (Φ : E → F) :
    kernelLoss q K Φ = ∑ x, q.real {x} * featureVariance (K x) Φ := by
  rw [kernelLoss, integral_fintype .of_finite]
  simp only [smul_eq_mul]



theorem tendsto_kernelLoss {ι : Type*} {l : Filter ι} {q : ι → Measure E}
    [∀ i, IsProbabilityMeasure (q i)] {K : ι → Kernel E E} [∀ i, IsMarkovKernel (K i)]
    {p : Measure E} [IsProbabilityMeasure p] {M : Kernel E E} [IsMarkovKernel M]
    (hq : ∀ x, Tendsto (fun i => (q i).real {x}) l (𝓝 (p.real {x})))
    (hK : ∀ x, p.real {x} ≠ 0 → ∀ y, Tendsto (fun i => (K i x).real {y}) l (𝓝 ((M x).real {y})))
    (Φ : E → F) : Tendsto (fun i => kernelLoss (q i) (K i) Φ) l (𝓝 (kernelLoss p M Φ)) := by
  simp only [kernelLoss_eq_sum]
  refine tendsto_finsetSum _ fun x _ => ?_
  by_cases hx : p.real {x} = 0
  · have h1 := (hq x).mul_const (∑ y, ‖Φ y‖ ^ 2)
    rw [hx, zero_mul] at h1
    rw [hx, zero_mul]
    exact squeeze_zero (fun i => mul_nonneg measureReal_nonneg (featureVariance_mem _ Φ).1)
      (fun i => mul_le_mul_of_nonneg_left (featureVariance_mem _ Φ).2 measureReal_nonneg) h1
  · refine (hq x).mul ?_
    simp only [featureVariance_eq_sum]
    exact (tendsto_finsetSum _ fun y _ => (hK x hx y).mul_const _).sub
      ((tendsto_finsetSum _ fun y _ => (hK x hx y).smul_const _).norm.pow 2)



theorem kernelLoss_pos (p : Measure E) [IsProbabilityMeasure p] (M : Kernel E E) [IsMarkovKernel M]
    (Φ : E → F) {x y z : E} (hx : p.real {x} ≠ 0) (hy : (M x).real {y} ≠ 0)
    (hz : (M x).real {z} ≠ 0) (h : Φ y ≠ Φ z) : 0 < kernelLoss p M Φ := by
  have h1 : 0 < featureVariance (M x) Φ := by
    refine lt_of_le_of_ne (featureVariance_mem _ Φ).1 fun h0 => h ?_
    rw [featureVariance_eq .of_discrete, integral_fintype .of_finite, eq_comm,
      sum_eq_zero_iff_of_nonneg fun w _ => smul_nonneg measureReal_nonneg (sq_nonneg _)] at h0
    have h2 {w : E} (hw : (M x).real {w} ≠ 0) : Φ w = ∫ v, Φ v ∂(M x) := by
      have h3 := h0 w (mem_univ w)
      rw [smul_eq_mul, mul_eq_zero, or_iff_right hw, sq_eq_zero_iff, norm_eq_zero] at h3
      exact sub_eq_zero.1 h3
    rw [h2 hy, h2 hz]
  rw [kernelLoss_eq_sum]
  refine sum_pos' (fun w _ => mul_nonneg measureReal_nonneg (featureVariance_mem _ Φ).1)
    ⟨x, mem_univ x, mul_pos (lt_of_le_of_ne measureReal_nonneg hx.symm) h1⟩

 
theorem kernelLoss_eq_zero_of_dirac (q : Measure E) {K : Kernel E E} {g : E → E}
    (hK : ∀ x, K x = Measure.dirac (g x)) (Φ : E → F) : kernelLoss q K Φ = 0 := by
  have h (x : E) : featureVariance (K x) Φ = 0 := by
    rw [hK x, featureVariance, integral_dirac' _ _ .of_discrete, integral_dirac' _ _ .of_discrete,
      sub_self]
  simp only [kernelLoss, h, integral_zero]

end FiniteLoss

section Metropolis

variable {E : Type u} [MeasurableSpace E]

 
noncomputable def constProposal (H : Kernel E E) (X : Type*) [MeasurableSpace X] :
    Kernel (X × E) E := H.comap Prod.snd measurable_snd

instance (H : Kernel E E) [IsMarkovKernel H] (X : Type*) [MeasurableSpace X] :
    IsMarkovKernel (constProposal H X) := by
  rw [constProposal]
  infer_instance

variable [MeasurableSingletonClass E] [Countable E] (H : Kernel E E) [IsMarkovKernel H]

 
noncomputable def metropolisKernel (q : Measure E) : Kernel E E :=
  (hastings (constProposal H Unit) (Kernel.const Unit q)).sectR ()

instance (q : Measure E) : IsMarkovKernel (metropolisKernel H q) := by
  rw [metropolisKernel]
  infer_instance

 
theorem hastings_constProposal {X : Type*} [MeasurableSpace X] (Q : Kernel X E) (x : X) (y : E) :
    hastings (constProposal H X) Q (x, y) = metropolisKernel H (Q x) y := by
  rw [metropolisKernel, Kernel.sectR_apply, hastings_apply, hastings_apply]
  rfl

 
theorem metropolisKernel_balance (q : Measure E) [IsProbabilityMeasure q] (y z : E) :
    q {y} * metropolisKernel H q y {z} = q {z} * metropolisKernel H q z {y} := by
  rcases eq_or_ne z y with rfl | hz
  · rfl
  · have h1 := mul_hastings_singleton (constProposal H Unit) (Kernel.const Unit q) () hz
    have h2 := mul_hastings_singleton (constProposal H Unit) (Kernel.const Unit q) () hz.symm
    rw [min_comm] at h2
    exact h1.trans h2.symm

 
theorem comp_metropolisKernel (q : Measure E) [IsProbabilityMeasure q] :
    metropolisKernel H q ∘ₘ q = q :=
  comp_hastings (constProposal H Unit) (Kernel.const Unit q) ()

 
theorem real_le_metropolisKernel (q : Measure E) (y : E) :
    (H y).real {y} ≤ (metropolisKernel H q y).real {y} := by
  have h1 : metropolisKernel H q y {y}ᶜ ≤ H y {y}ᶜ :=
    hastings_compl_le (constProposal H Unit) (Kernel.const Unit q) () y (by simp)
  have h2 := ENNReal.toReal_mono (measure_ne_top _ _) h1
  have hy : MeasurableSet ({y} : Set E) := measurableSet_singleton y
  rw [← measureReal_def, ← measureReal_def, probReal_compl_eq_one_sub hy,
    probReal_compl_eq_one_sub hy] at h2
  linarith

variable {H} (hsymm : ∀ y z, H y {z} = H z {y})
include hsymm



theorem metropolisKernel_real_of_ne {q : Measure E} [IsProbabilityMeasure q] {y z : E}
    (hz : z ≠ y) (hy : q.real {y} ≠ 0) :
    (metropolisKernel H q y).real {z} = (H y).real {z} * min 1 (q.real {z} / q.real {y}) := by
  have hy' : q {y} ≠ 0 := fun h => hy (by rw [measureReal_def, h, ENNReal.toReal_zero])
  have h : metropolisKernel H q y {z} = H y {z} * min 1 (q {z} / q {y}) :=
    hastings_of_symm (H := constProposal H Unit) (Kernel.const Unit q) (fun _ => hsymm) hz hy'
  rw [measureReal_def, h, ENNReal.toReal_mul, ENNReal.toReal_min ENNReal.one_ne_top
    (ENNReal.div_ne_top (measure_ne_top _ _) hy'), ENNReal.toReal_one, ENNReal.toReal_div]
  rfl

 
theorem metropolisKernel_real_ne_zero {q : Measure E} [IsProbabilityMeasure q] {y z : E}
    (hz : z ≠ y) (hy : q.real {y} ≠ 0) (hq : q.real {z} ≠ 0) (h : (H y).real {z} ≠ 0) :
    (metropolisKernel H q y).real {z} ≠ 0 := by
  rw [metropolisKernel_real_of_ne hsymm hz hy]
  have h1 : 0 < q.real {z} / q.real {y} :=
    div_pos (lt_of_le_of_ne measureReal_nonneg hq.symm) (lt_of_le_of_ne measureReal_nonneg hy.symm)
  exact mul_ne_zero h (lt_min one_pos h1).ne'

end Metropolis

section Limit

variable {E : Type u} [MeasurableSpace E] [MeasurableSingletonClass E] [Fintype E]
  {H : Kernel E E} [IsMarkovKernel H] (hsymm : ∀ y z, H y {z} = H z {y})

 
theorem real_singleton_eq_one_sub [DecidableEq E] (μ : Measure E) [IsProbabilityMeasure μ] (y : E) :
    μ.real {y} = 1 - ∑ z ∈ univ.erase y, μ.real {z} := by
  have h := sum_measureReal_singleton (μ := μ) (univ : Finset E)
  rw [coe_univ, probReal_univ, ← add_sum_erase univ _ (mem_univ y)] at h
  linarith

include hsymm

 
theorem metropolisKernel_real_eq_metropolisMatrix [DecidableEq E] {q : Measure E}
    [IsProbabilityMeasure q] (hq : ∀ y, q.real {y} ≠ 0) (y z : E) :
    (metropolisKernel H q y).real {z} =
      PersistentSmoother.metropolisMatrix (Matrix.of fun i j => (H i).real {j}) (massVec q)
        y z := by
  rcases eq_or_ne z y with rfl | hz
  · rw [PersistentSmoother.metropolisMatrix_diag, real_singleton_eq_one_sub]
    refine congrArg _ (sum_congr rfl fun w hw => ?_)
    rw [metropolisKernel_real_of_ne hsymm (ne_of_mem_erase hw) (hq _)]
    rfl
  · rw [PersistentSmoother.metropolisMatrix_of_ne _ _ hz.symm,
      metropolisKernel_real_of_ne hsymm hz (hq y)]
    rfl

 
theorem tendsto_metropolisKernel {ι : Type*} {l : Filter ι} {q : ι → Measure E}
    [∀ i, IsProbabilityMeasure (q i)] {p : Measure E} [IsProbabilityMeasure p]
    (hq : ∀ x, Tendsto (fun i => (q i).real {x}) l (𝓝 (p.real {x}))) {y : E}
    (hy : p.real {y} ≠ 0) (z : E) :
    Tendsto (fun i => (metropolisKernel H (q i) y).real {z}) l
      (𝓝 ((metropolisKernel H p y).real {z})) := by
  classical
  have h1 {w : E} (hw : w ≠ y) : Tendsto (fun i => (metropolisKernel H (q i) y).real {w}) l
      (𝓝 ((metropolisKernel H p y).real {w})) := by
    rw [metropolisKernel_real_of_ne hsymm hw hy]
    refine ((tendsto_const_nhds.min ((hq w).div (hq y) hy)).const_mul _).congr' ?_
    filter_upwards [(hq y).eventually_ne hy] with i hi
    exact (metropolisKernel_real_of_ne hsymm hw hi).symm
  rcases eq_or_ne z y with rfl | hz
  · rw [real_singleton_eq_one_sub (metropolisKernel H p z)]
    refine (tendsto_const_nhds.sub (tendsto_finsetSum _ fun w hw =>
      h1 (ne_of_mem_erase hw))).congr fun i => ?_
    exact (real_singleton_eq_one_sub (metropolisKernel H (q i) z) z).symm
  · exact h1 hz

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {p : Measure E} [IsProbabilityMeasure p]



theorem metropolisKernel_loss_pos {x y : E} (hxy : (H x).real {y} ≠ 0) (hx0 : (H x).real {x} ≠ 0)
    (hx : p.real {x} ≠ 0) (hy : p.real {y} ≠ 0) {Φ : E → F} (hΦ : Φ x ≠ Φ y) :
    0 < kernelLoss p (metropolisKernel H p) Φ := by
  have hne : y ≠ x := fun h => hΦ (h ▸ rfl)
  refine kernelLoss_pos p _ Φ hx (y := x) (z := y) ?_
    (metropolisKernel_real_ne_zero hsymm hne hx hy hxy) hΦ
  exact ((lt_of_le_of_ne measureReal_nonneg hx0.symm).trans_le
    (real_le_metropolisKernel H p x)).ne'



theorem metropolisKernel_loss_pos_of_connected
    (hconn : ∀ x y, Relation.ReflTransGen (fun u v => (H u).real {v} ≠ 0) x y)
    (hlazy : ∀ x, (H x).real {x} ≠ 0) (hp : ∀ x, p.real {x} ≠ 0) {Φ : E → F} {x y : E}
    (hΦ : Φ x ≠ Φ y) : 0 < kernelLoss p (metropolisKernel H p) Φ := by
  obtain ⟨u, v, huv, hne⟩ : ∃ u v, (H u).real {v} ≠ 0 ∧ Φ u ≠ Φ v := by
    by_contra h
    push Not at h
    have h1 (w : E) (hw : Relation.ReflTransGen (fun u v => (H u).real {v} ≠ 0) x w) :
        Φ x = Φ w := by
      induction hw with
      | refl => rfl
      | tail _ h2 ih => exact ih.trans (h _ _ h2)
    exact hΦ (h1 y (hconn x y))
  exact metropolisKernel_loss_pos hsymm huv (hlazy u) (hp u) (hp v) hne

end Limit

section Rule

variable {E : Type u} [MeasurableSpace E] [MeasurableSingletonClass E] [Fintype E]
  (H : Kernel E E) [IsMarkovKernel H] (Q₀ : Measure E) [IsProbabilityMeasure Q₀] {a : ℝ}

 
noncomputable def freezeMetropolis (ha : 0 ≤ a) : HarmonicRule E a :=
  (Policy.mix (freezeWeights E) (Policy.hastings fun n => constProposal H (Fin n → E))).rule Q₀ ha

theorem freezeMetropolis_smoothing_of_mem (ha : 0 ≤ a) {n : ℕ} (hn : n ∈ freezeSet)
    (x : Fin n → E) (y : E) : (freezeMetropolis H Q₀ ha).smoothing n (x, y) =
      metropolisKernel H ((freezeMetropolis H Q₀ ha).opinion n x) y :=
  (freeze_smoothing_of_mem _ Q₀ ha hn x y).trans (hastings_constProposal H _ x y)

 
instance neBot_freeze : (atTop ⊓ 𝓟 freezeSet).NeBot := by
  rw [← frequently_mem_iff_neBot, Nat.frequently_atTop_iff_infinite]
  refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ => 2 ^ (j + 3)) ?_ fun j => ?_
  · exact fun i j h => by simpa using Nat.pow_right_injective le_rfl h
  · refine ⟨j + 3, by omega,
      mem_Ico.2 ⟨le_rfl, Nat.lt_add_of_pos_right (Nat.div_pos ?_ (by omega))⟩⟩
    exact Nat.lt_two_pow_self.le

variable {H} (hsymm : ∀ y z, H y {z} = H z {y}) {P : Measure E} [IsProbabilityMeasure P]
include hsymm




theorem ae_tendsto_freezeMetropolis (ha : 0 ≤ a) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      let R := freezeMetropolis H Q₀ ha
      let K := fun n => (R.smoothing n).sectR (samplePrefix n ω)
      (∀ x, P.real {x} ≠ 0 → ∀ y, Tendsto (fun n => (K n x).real {y}) (atTop ⊓ 𝓟 freezeSet)
        (𝓝 ((metropolisKernel H P x).real {y}))) ∧
      (∀ Φ : E → F, Tendsto (fun n => kernelLoss (R.opinion n (samplePrefix n ω)) (K n) Φ)
        (atTop ⊓ 𝓟 freezeSet) (𝓝 (kernelLoss P (metropolisKernel H P) Φ))) ∧
      ∀ n ∉ freezeSet, ∀ Φ : E → F, kernelLoss (R.opinion n (samplePrefix n ω)) (K n) Φ = 0 := by
  set M := Policy.mixture (freezeWeights E)
    (Policy.hastings fun n => constProposal H (Fin n → E)) Q₀ ha
  have hm := withinBudget_freeze (Policy.hastings fun n => constProposal H (Fin n → E)) Q₀ ha
  have h1 : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ x, Tendsto (fun n =>
      ((freezeMetropolis H Q₀ ha).opinion n (samplePrefix n ω)).real {x}) atTop
        (𝓝 (P.real {x})) := by
    refine ae_all_iff.2 fun x => ?_
    have hx : MeasurableSet ({x} : Set E) := measurableSet_singleton x
    filter_upwards [M.ae_tendsto_opinion (P := P) ha hm tendsto_freezeBudget
      (measurable_one.indicator hx) ⟨1, fun y => by
        by_cases h : y ∈ ({x} : Set E) <;> simp [h]⟩] with ω hω
    simpa only [integral_indicator_one hx, freezeMetropolis] using hω
  filter_upwards [h1] with ω hω R K
  have hR (n : ℕ) : IsProbabilityMeasure (R.opinion n (samplePrefix n ω)) :=
    (R.markov_opinion n).isProbabilityMeasure _
  have := R.markov_smoothing
  have hK {n : ℕ} (hn : n ∈ freezeSet) (x : E) :
      K n x = metropolisKernel H (R.opinion n (samplePrefix n ω)) x :=
    freezeMetropolis_smoothing_of_mem H Q₀ ha hn (samplePrefix n ω) x
  have hS : ∀ᶠ n in atTop ⊓ 𝓟 freezeSet, n ∈ freezeSet := mem_inf_of_right (mem_principal_self _)
  have hq (x : E) : Tendsto (fun n => (R.opinion n (samplePrefix n ω)).real {x})
      (atTop ⊓ 𝓟 freezeSet) (𝓝 (P.real {x})) := (hω x).mono_left inf_le_left
  have h2 (x : E) (hx : P.real {x} ≠ 0) (y : E) : Tendsto (fun n => (K n x).real {y})
      (atTop ⊓ 𝓟 freezeSet) (𝓝 ((metropolisKernel H P x).real {y})) := by
    refine (tendsto_metropolisKernel hsymm hq hx y).congr' ?_
    filter_upwards [hS] with n hn
    rw [hK hn x]
  refine ⟨h2, fun Φ => tendsto_kernelLoss hq h2 Φ, fun n hn Φ => ?_⟩
  exact kernelLoss_eq_zero_of_dirac _ (g := id)
    (fun x => freeze_smoothing_of_notMem _ Q₀ ha hn (samplePrefix n ω) x) Φ






theorem freezeMetropolis_deficit_and_calibration [Nonempty E] (ha : 0 < a)
    (hlazy : ∀ x, 1 / 2 ≤ (H x).real {x}) {x y : E} (hne : x ≠ y) (hxy : 0 < (H x).real {y})
    (hP : ∀ x, P.real {x} ≠ 0) :
    (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n =>
      kernelLoss ((freezeMetropolis H Q₀ ha.le).opinion n (samplePrefix n ω))
        (((freezeMetropolis H Q₀ ha.le).smoothing n).sectR (samplePrefix n ω)) pointFeature)
          (atTop ⊓ 𝓟 freezeSet) (𝓝 (kernelLoss P (metropolisKernel H P) pointFeature))) ∧
    0 < kernelLoss P (metropolisKernel H P) pointFeature ∧
    metropolisKernel H P ≠ Kernel.id ∧
    ∀ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
      [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] (Φ : E → F),
        Calibrated (freezeMetropolis H Q₀ ha.le) P Φ := by
  have h0 (z : E) : (H z).real {z} ≠ 0 := (one_half_pos.trans_le (hlazy z)).ne'
  have h1 : (pointFeature x : ℓ²(E, ℝ)) ≠ pointFeature y := by
    classical
    intro h
    have h2 := congrArg (fun z : ℓ²(E, ℝ) => z x) h
    simp [pointFeature, hne] at h2
  refine ⟨?_, metropolisKernel_loss_pos hsymm hxy.ne' (h0 x) (hP x) (hP y) h1, fun h => ?_,
    fun Φ => calibrated_freeze_of_finite Q₀ _ ha Φ⟩
  · filter_upwards [ae_tendsto_freezeMetropolis Q₀ hsymm (P := P) ha.le (F := ℓ²(E, ℝ))] with ω hω
    exact hω.2.1 pointFeature
  · refine metropolisKernel_real_ne_zero hsymm hne.symm (hP x) (hP y) hxy.ne' ?_
    rw [h, Kernel.id_apply, measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton y)]
    simp [hne]

end Rule

section Swap

 
noncomputable def swapProposal : Kernel Bool Bool :=
  Kernel.deterministic (fun b => !b) (measurable_of_countable _)

instance : IsMarkovKernel swapProposal := by
  rw [swapProposal]
  infer_instance




theorem swap_loses_nothing :
    (∀ y z, swapProposal y {z} = swapProposal z {y}) ∧
      (∀ b, metropolisKernel swapProposal fairCoin b = Measure.dirac !b) ∧
      ∀ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
        (Φ : Bool → F), kernelLoss fairCoin (metropolisKernel swapProposal fairCoin) Φ = 0 := by
  have hs : ∀ y z, swapProposal y {z} = swapProposal z {y} := by
    intro y z
    rw [swapProposal, Kernel.deterministic_apply, Kernel.deterministic_apply,
      Measure.dirac_apply' _ (measurableSet_singleton z),
      Measure.dirac_apply' _ (measurableSet_singleton y)]
    cases y <;> cases z <;> simp
  have hc (b : Bool) : fairCoin {b} = 2⁻¹ := by
    cases b <;> simp [fairCoin]
  have h (b : Bool) : metropolisKernel swapProposal fairCoin b = Measure.dirac !b := by
    refine ext_of_singleton_ne b fun z hz => ?_
    have h1 : metropolisKernel swapProposal fairCoin b {z} =
        swapProposal b {z} * min 1 (fairCoin {z} / fairCoin {b}) :=
      hastings_of_symm (H := constProposal swapProposal Unit) (Kernel.const Unit fairCoin)
        (fun _ => hs) hz (by rw [Kernel.const_apply, hc]; simp)
    rw [h1, hc, hc, ENNReal.div_self (by simp) (by simp), min_self, mul_one, swapProposal,
      Kernel.deterministic_apply]
  exact ⟨hs, h, fun Φ => kernelLoss_eq_zero_of_dirac _ h Φ⟩

end Swap

end CovarianceLoss.Intervention

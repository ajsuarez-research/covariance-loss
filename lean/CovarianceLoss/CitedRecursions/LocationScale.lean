import CovarianceLoss.DriftConvergence.IndependentObservations
import CovarianceLoss.GaussianInterval.ObservedData
import CovarianceLoss.GaussianInterval.PolyaPosterior
import CovarianceLoss.GaussianInterval.RandomStart
import CovarianceLoss.MetropolisSequences.ConditionalImages























namespace CovarianceLoss.CitedRecursions

open MeasureTheory ProbabilityTheory
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.DriftConvergence

variable {Ω H E F : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace H] [MeasurableSpace E]
  [MeasurableSpace F] {μ : Measure Ω}

section Draws

theorem firstObservations_succ {E : Type*} (R : ℕ → Ω → E) (k : ℕ) (ω : Ω) :
    firstObservations R (k + 1) ω =
      Fin.snoc (α := fun _ => E) (firstObservations R k ω) (R k ω) :=
  samplePrefix_succ k fun j => R j ω



theorem hasCondDistrib_comp [SFinite μ] {Z : Ω → H} {Y : Ω → E} {κ : Kernel H E}
    [IsSFiniteKernel κ] (h : HasCondDistrib Y Z κ μ) {Ψ : H × E → F} (hΨ : Measurable Ψ)
    {η : Kernel H F} (hη : ∀ z, η z = (κ z).map fun y => Ψ (z, y)) :
    HasCondDistrib (fun ω => Ψ (Z ω, Y ω)) Z η μ := by
  have h1 : η = MetropolisSequences.imageKernel κ Ψ :=
    Kernel.ext fun z => (hη z).trans (MetropolisSequences.imageKernel_apply hΨ z).symm
  rw [h1]
  exact MetropolisSequences.hasCondDistrib_image h hΨ

variable [IsProbabilityMeasure μ] {P : Measure E} [IsProbabilityMeasure P] {Z : Ω → H}
  {R : ℕ → Ω → E}



theorem map_start_firstObservations (hZ : Measurable Z) (hR : ∀ j, Measurable (R j))
    (h : ∀ k, HasCondDistrib (R k) (fun ω => (Z ω, firstObservations R k ω)) (Kernel.const _ P) μ)
    (k : ℕ) : μ.map (fun ω => (Z ω, firstObservations R k ω)) =
      (μ.map Z).prod (Measure.pi fun _ : Fin k => P) := by
  have hp := measurable_firstObservations hR
  induction k with
  | zero =>
    have h1 : (Measure.pi fun _ : Fin 0 => P) = Measure.dirac Fin.elim0 :=
      Measure.pi_of_empty _ _
    have h2 : (fun ω => (Z ω, firstObservations R 0 ω)) = (fun z => (z, Fin.elim0)) ∘ Z :=
      funext fun ω => Prod.ext rfl (Subsingleton.elim _ _)
    rw [h1, Measure.prod_dirac, h2, Measure.map_map (by fun_prop) hZ]
  | succ k ih =>
    let g : (H × (Fin k → E)) × E → H × (Fin (k + 1) → E) := fun p =>
      (p.1.1, Fin.snoc (α := fun _ => E) p.1.2 p.2)
    have hs : Measurable fun q : (Fin k → E) × E => Fin.snoc (α := fun _ => E) q.1 q.2 :=
      HarmonicRule.measurable_prefixStep k
    have hg : Measurable g := measurable_fst.fst.prodMk
      (hs.comp (measurable_fst.snd.prodMk measurable_snd))
    have h1 : (fun ω => (Z ω, firstObservations R (k + 1) ω)) =
        g ∘ fun ω => ((Z ω, firstObservations R k ω), R k ω) :=
      funext fun ω => Prod.ext rfl (firstObservations_succ R k ω)
    have h2 : (Measure.pi fun _ : Fin (k + 1) => P) =
        ((Measure.pi fun _ : Fin k => P).prod P).map fun q =>
          Fin.snoc (α := fun _ => E) q.1 q.2 := by
      rw [← map_prefix_next, ← map_samplePrefix, Measure.map_map hs
        ((measurable_samplePrefix k).prodMk (measurable_pi_apply k))]
      exact congrArg (fun f => (Measure.infinitePi fun _ : ℕ => P).map f)
        (funext (samplePrefix_succ k))
    rw [h1, ← Measure.map_map hg ((hZ.prodMk (hp k)).prodMk (hR k)), (h k).map_eq, ih,
      Measure.compProd_const, h2]
    have h3 : (Measure.map Z μ).prod (((Measure.pi fun _ : Fin k => P).prod P).map fun q =>
        Fin.snoc (α := fun _ => E) q.1 q.2) = (((Measure.map Z μ).prod
          ((Measure.pi fun _ : Fin k => P).prod P)).map (Prod.map id fun q =>
            Fin.snoc (α := fun _ => E) q.1 q.2)) := by
      rw [← Measure.map_prod_map _ _ measurable_id hs, Measure.map_id]
    rw [h3, ← Measure.prodAssoc_prod, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl




theorem map_start_draws (hZ : Measurable Z) (hR : ∀ j, Measurable (R j))
    (h : ∀ k, HasCondDistrib (R k) (fun ω => (Z ω, firstObservations R k ω)) (Kernel.const _ P) μ) :
    μ.map (fun ω => (Z ω, fun j => R j ω)) =
      (μ.map Z).prod (Measure.infinitePi fun _ : ℕ => P) := by
  have hp : Measurable fun ω (j : ℕ) => R j ω := measurable_pi_iff.2 hR
  refine (Measure.prod_eq fun A B hA hB => ?_).symm
  have h1 : (μ.restrict (Z ⁻¹' A)).map (fun ω (j : ℕ) => R j ω) =
      (μ.map Z A) • Measure.infinitePi fun _ : ℕ => P := by
    have hf : IsFiniteMeasure ((μ.map Z A) • Measure.infinitePi fun _ : ℕ => P) :=
      ⟨by simp [Measure.map_apply hZ hA, measure_lt_top]⟩
    refine eq_of_map_samplePrefix fun k => ?_
    ext C hC
    have h2 := congrArg (fun ν : Measure (H × (Fin k → E)) => ν (A ×ˢ C))
      (map_start_firstObservations hZ hR h k)
    simp only [Measure.prod_prod] at h2
    rw [Measure.map_apply (hZ.prodMk (measurable_firstObservations hR k)) (hA.prod hC)] at h2
    rw [Measure.map_map (measurable_samplePrefix k) hp, Measure.map_smul, map_samplePrefix,
      smul_apply, smul_eq_mul, ← h2, Measure.map_apply ((measurable_samplePrefix k).comp hp) hC,
      Measure.restrict_apply (((measurable_samplePrefix k).comp hp) hC), Set.inter_comm]
    · rfl
    · exact (measurable_samplePrefix k).aemeasurable
  have h3 := congrArg (fun ν : Measure (ℕ → E) => ν B) h1
  simp only [smul_apply, smul_eq_mul] at h3
  rw [← h3, Measure.map_apply (hZ.prodMk hp) (hA.prod hB), Measure.map_apply hp hB,
    Measure.restrict_apply (hp hB), Set.inter_comm]
  rfl

end Draws

section Model

 
noncomputable def locationScale (P : Measure ℝ) [SFinite P] {c s : H → ℝ} (hc : Measurable c)
    (hs : Measurable s) : Kernel H ℝ :=
  responseKernel P (Φ := fun p : H × ℝ => c p.1 + s p.1 * p.2)
    ((hc.comp measurable_fst).add ((hs.comp measurable_fst).mul measurable_snd))

theorem locationScale_apply (P : Measure ℝ) [SFinite P] {c s : H → ℝ} (hc : Measurable c)
    (hs : Measurable s) (z : H) :
    locationScale P hc hs z = P.map fun e => c z + s z * e := rfl

instance (P : Measure ℝ) [IsProbabilityMeasure P] {c s : H → ℝ} (hc : Measurable c)
    (hs : Measurable s) : IsMarkovKernel (locationScale P hc hs) := by
  unfold locationScale
  infer_instance





structure LocationScaleModel (μ : Measure Ω) (P : Measure ℝ) [SFinite P]
    (c s : ∀ m, (Fin m → ℝ) → ℝ) (n : ℕ) (Y : ℕ → Ω → ℝ) : Prop where
  measurable : ∀ m, Measurable (Y m)
  measurable_location : ∀ m, Measurable (c m)
  measurable_scale : ∀ m, Measurable (s m)
  scale_pos : ∀ m z, 0 < s m z
  draws : ∀ m, n ≤ m → HasCondDistrib (Y m) (firstObservations Y m)
    (locationScale P (measurable_location m) (measurable_scale m)) μ

 
noncomputable def residual (c s : ∀ m, (Fin m → ℝ) → ℝ) (Y : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  (Y m ω - c m (firstObservations Y m ω)) / s m (firstObservations Y m ω)

namespace LocationScaleModel

variable {P : Measure ℝ} {c s : ∀ m, (Fin m → ℝ) → ℝ} {n : ℕ} {Y : ℕ → Ω → ℝ}

theorem measurable_residual [SFinite P] (h : LocationScaleModel μ P c s n Y) (m : ℕ) :
    Measurable (residual c s Y m) := by
  have h1 := measurable_firstObservations h.measurable m
  exact ((h.measurable m).sub ((h.measurable_location m).comp h1)).div
    ((h.measurable_scale m).comp h1)

 
theorem location_add_scale_mul_residual [SFinite P] (h : LocationScaleModel μ P c s n Y) (m : ℕ)
    (ω : Ω) : c m (firstObservations Y m ω) + s m (firstObservations Y m ω) * residual c s Y m ω =
      Y m ω := by
  rw [residual, mul_div_cancel₀ _ (h.scale_pos m _).ne', add_sub_cancel]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure P]

 
theorem hasCondDistrib_residual (h : LocationScaleModel μ P c s n Y) {m : ℕ} (hm : n ≤ m) :
    HasCondDistrib (residual c s Y m) (firstObservations Y m) (Kernel.const _ P) μ := by
  have hc := h.measurable_location m
  have hs := h.measurable_scale m
  have h1 : Measurable fun p : (Fin m → ℝ) × ℝ => (p.2 - c m p.1) / s m p.1 :=
    (measurable_snd.sub (hc.comp measurable_fst)).div (hs.comp measurable_fst)
  refine hasCondDistrib_comp (h.draws m hm) h1 fun z => ?_
  have h2 : (fun y => (y - c m z) / s m z) ∘ (fun e => c m z + s m z * e) = id := by
    funext e
    simp [mul_div_cancel_left₀ e (h.scale_pos m z).ne']
  rw [Kernel.const_apply, locationScale_apply, Measure.map_map (by fun_prop) (by fun_prop), h2,
    Measure.map_id]



theorem hasCondDistrib_residual_start (h : LocationScaleModel μ P c s n Y) (k : ℕ) :
    HasCondDistrib (residual c s Y (n + k)) (fun ω => (firstObservations Y n ω,
      firstObservations (fun j => residual c s Y (n + j)) k ω)) (Kernel.const _ P) μ := by
  let f : (Fin (n + k) → ℝ) → (Fin n → ℝ) × (Fin k → ℝ) := fun z =>
    (fun i => z (Fin.castAdd k i), fun j => (z (Fin.natAdd n j) -
      c (n + j) fun i => z (Fin.castLE (by omega) i)) / s (n + j) fun i =>
        z (Fin.castLE (by omega) i))
  have hf : Measurable f := by
    refine (measurable_pi_iff.2 fun i => measurable_pi_apply _).prodMk
      (measurable_pi_iff.2 fun j => ?_)
    have h1 : Measurable fun (z : Fin (n + k) → ℝ) (i : Fin (n + j)) =>
        z (Fin.castLE (by omega) i) := measurable_pi_iff.2 fun i => measurable_pi_apply _
    exact ((measurable_pi_apply _).sub ((h.measurable_location _).comp h1)).div
      ((h.measurable_scale _).comp h1)
  have h2 : HasCondDistrib (residual c s Y (n + k)) (firstObservations Y (n + k))
      ((Kernel.const _ P).comap f hf) μ := h.hasCondDistrib_residual (Nat.le_add_right n k)
  exact h2.comp_right



theorem map_residuals (h : LocationScaleModel μ P c s n Y) :
    μ.map (fun ω => (firstObservations Y n ω, fun j => residual c s Y (n + j) ω)) =
      (μ.map (firstObservations Y n)).prod (Measure.infinitePi fun _ : ℕ => P) :=
  map_start_draws (measurable_firstObservations h.measurable n)
    (fun j => h.measurable_residual (n + j)) h.hasCondDistrib_residual_start

 
theorem hasCondDistrib_residuals (h : LocationScaleModel μ P c s n Y) :
    HasCondDistrib (fun ω j => residual c s Y (n + j) ω) (firstObservations Y n)
      (Kernel.const _ (Measure.infinitePi fun _ : ℕ => P)) μ where
  aemeasurable := ((measurable_firstObservations h.measurable n).prodMk
    (measurable_pi_iff.2 fun j => h.measurable_residual (n + j))).aemeasurable
  map_eq := by rw [h.map_residuals, Measure.compProd_const]

 
theorem hasLaw_residuals (h : LocationScaleModel μ P c s n Y) :
    HasLaw (fun ω j => residual c s Y (n + j) ω) (Measure.infinitePi fun _ : ℕ => P) μ :=
  h.hasCondDistrib_residuals.hasLaw_of_const

 
theorem indepFun_residuals (h : LocationScaleModel μ P c s n Y) :
    IndepFun (firstObservations Y n) (fun ω j => residual c s Y (n + j) ω) μ :=
  (indepFun_iff_hasCondDistrib_const_of_hasLaw
    (measurable_firstObservations h.measurable n).aemeasurable h.hasLaw_residuals).2
      h.hasCondDistrib_residuals

 
theorem map_residual (h : LocationScaleModel μ P c s n Y) (j : ℕ) :
    μ.map (residual c s Y (n + j)) = P := by
  have h1 := congrArg (Measure.map fun e : ℕ → ℝ => e j) h.hasLaw_residuals.map_eq
  rw [Measure.map_map (measurable_pi_apply j)
    (measurable_pi_iff.2 fun j => h.measurable_residual (n + j)),
    Measure.infinitePi_map_eval (fun _ : ℕ => P) j] at h1
  exact h1

 
theorem iIndepFun_residual (h : LocationScaleModel μ P c s n Y) :
    iIndepFun (fun j => residual c s Y (n + j)) μ := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map fun j => h.measurable_residual (n + j)]
  simp only [h.map_residual]
  exact h.hasLaw_residuals.map_eq



theorem hasCondDistrib_function (h : LocationScaleModel μ P c s n Y)
    {Ψ : (Fin n → ℝ) × (ℕ → ℝ) → F} (hΨ : Measurable Ψ) :
    HasCondDistrib (fun ω => Ψ (firstObservations Y n ω, fun j => residual c s Y (n + j) ω))
      (firstObservations Y n) (responseKernel (Measure.infinitePi fun _ : ℕ => P) hΨ) μ :=
  hasCondDistrib_response _ hΨ h.hasCondDistrib_residuals

end LocationScaleModel

section Existence

variable {P : Measure ℝ} [IsProbabilityMeasure P] {c s : ∀ m, (Fin m → ℝ) → ℝ}




theorem exists_locationScaleModel (hc : ∀ m, Measurable (c m)) (hs : ∀ m, Measurable (s m))
    (hp : ∀ m z, 0 < s m z) (n : ℕ) (Q : Measure (Fin n → ℝ)) [IsProbabilityMeasure Q] :
    ∃ μ : Measure (ℕ → ℝ), IsProbabilityMeasure μ ∧
      LocationScaleModel μ P c s n (fun m ω => ω m) ∧ μ.map (samplePrefix n) = Q := by
  have ha (k : ℕ) : Measurable fun h : History (Fin n → ℝ) ℝ k => Fin.append h.1 h.2 :=
    measurable_fin_append n k
  let κ (k : ℕ) : Kernel (History (Fin n → ℝ) ℝ k) ℝ :=
    (locationScale P (hc (n + k)) (hs (n + k))).comap (fun h => Fin.append h.1 h.2) (ha k)
  have hκ (k : ℕ) : IsMarkovKernel (κ k) := by unfold κ; infer_instance
  let ν : Measure ((Fin n → ℝ) × (ℕ → ℝ)) := Q ⊗ₘ continuationKernel κ
  let g : (Fin n → ℝ) × (ℕ → ℝ) → ℕ → ℝ := fun p => joinedPath p.1 p.2
  have hg : Measurable g := measurable_joinedPath n
  have h1 : IsProbabilityMeasure (ν.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  refine ⟨ν.map g, h1, ⟨measurable_pi_apply, hc, hs, hp, fun m hm => ?_⟩, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h2 : HasCondDistrib (fun p : (Fin n → ℝ) × (ℕ → ℝ) => p.2 k)
        (fun p => Fin.append p.1 (samplePrefix k p.2))
        (locationScale P (hc (n + k)) (hs (n + k))) ν :=
      (Intervention.hasCondDistrib_start Q κ k).comp_right (hf := ha k)
    have h3 : Measurable fun ω : ℕ → ℝ => (samplePrefix (n + k) ω, ω (n + k)) :=
      (measurable_samplePrefix _).prodMk (measurable_pi_apply _)
    have h4 : (fun p : (Fin n → ℝ) × (ℕ → ℝ) => (samplePrefix (n + k) (g p), g p (n + k))) =
        fun p => (Fin.append p.1 (samplePrefix k p.2), p.2 k) :=
      funext fun p => Prod.ext (HarmonicRule.prefix_joinedPath n k p.1 p.2)
        (joinedPath_tail p.1 p.2 k)
    have h5 : ν.map (fun p => samplePrefix (n + k) (g p)) =
        ν.map fun p => Fin.append p.1 (samplePrefix k p.2) :=
      congrArg (fun f => ν.map f) (funext fun p => HarmonicRule.prefix_joinedPath n k p.1 p.2)
    refine ⟨h3.aemeasurable, ?_⟩
    change (ν.map g).map (fun ω => (samplePrefix (n + k) ω, ω (n + k))) =
      (ν.map g).map (samplePrefix (n + k)) ⊗ₘ _
    rw [Measure.map_map h3 hg, Measure.map_map (measurable_samplePrefix _) hg]
    change ν.map (fun p => (samplePrefix (n + k) (g p), g p (n + k))) =
      ν.map (fun p => samplePrefix (n + k) (g p)) ⊗ₘ _
    rw [h4, h5]
    exact h2.map_eq
  · have h6 : samplePrefix n ∘ g = Prod.fst :=
      funext fun p => HarmonicRule.prefix_start n p.1 p.2
    rw [Measure.map_map (measurable_samplePrefix n) hg, h6]
    exact Measure.fst_compProd _ _

end Existence

end Model

end CovarianceLoss.CitedRecursions

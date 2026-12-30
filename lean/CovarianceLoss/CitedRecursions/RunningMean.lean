import CovarianceLoss.CitedRecursions.LocationScale
import CovarianceLoss.GaussianCutoff
import CovarianceLoss.GaussianInnovations
import CovarianceLoss.PrintedSteps.GaussianSeries
































namespace CovarianceLoss.CitedRecursions

open MeasureTheory ProbabilityTheory Filter Topology Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.GaussianLocation
open CovarianceLoss.PrintedSteps CovarianceLoss.DriftConvergence
open scoped NNReal ENNReal

section Mean

 
noncomputable def runningMean (m : ℕ) (z : Fin m → ℝ) : ℝ := (m : ℝ)⁻¹ * ∑ i, z i

theorem measurable_runningMean (m : ℕ) : Measurable (runningMean m) := by
  unfold runningMean
  fun_prop

 
theorem runningMean_snoc (m : ℕ) (z : Fin m → ℝ) (y : ℝ) :
    runningMean (m + 1) (Fin.snoc (α := fun _ => ℝ) z y) =
      (m * runningMean m z + y) / (m + 1) := by
  have h1 : ∑ i, (Fin.snoc (α := fun _ => ℝ) z y : Fin (m + 1) → ℝ) i = ∑ i, z i + y := by
    rw [Fin.sum_univ_castSucc]
    simp
  rw [runningMean, h1, runningMean, Nat.cast_succ]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm' : (m : ℝ) ≠ 0 := by positivity
    field_simp

 
theorem runningMean_snoc_eq_update (m : ℕ) (z : Fin m → ℝ) (y : ℝ) :
    runningMean (m + 1) (Fin.snoc (α := fun _ => ℝ) z y) = update m (runningMean m z) y := by
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [runningMean_snoc, update]
  field_simp
  ring

 
noncomputable def normalAtMean (m : ℕ) (w : ℝ≥0) : Kernel (Fin m → ℝ) ℝ :=
  locationScale (gaussianReal 0 w) (measurable_runningMean m) (measurable_const (a := (1 : ℝ)))

theorem normalAtMean_apply (m : ℕ) (w : ℝ≥0) (z : Fin m → ℝ) :
    normalAtMean m w z = gaussianReal (runningMean m z) w := by
  have h := gaussianReal_map_const_add (μ := 0) (v := w) (runningMean m z)
  rw [zero_add] at h
  rw [← h, normalAtMean, locationScale_apply]
  simp only [one_mul]

instance (m : ℕ) (w : ℝ≥0) : IsMarkovKernel (normalAtMean m w) := by
  unfold normalAtMean
  infer_instance



theorem bind_normalAtMean (m : ℕ) (v : ℝ≥0) (z : Fin m → ℝ) :
    (normalAtMean m v z).bind (fun y => normalAtMean (m + 1) v (Fin.snoc (α := fun _ => ℝ) z y)) =
      normalAtMean m (v + v / (m + 1) ^ 2) z := by
  simp only [normalAtMean_apply, runningMean_snoc_eq_update]
  rw [mixed_predictive, incrementVar, add_comm]



theorem bind_normalAtMean_ne (m : ℕ) {v : ℝ≥0} (hv : 0 < v) (z : Fin m → ℝ) :
    (normalAtMean m v z).bind (fun y => normalAtMean (m + 1) v (Fin.snoc (α := fun _ => ℝ) z y)) ≠
      normalAtMean m v z := by
  simp only [normalAtMean_apply, runningMean_snoc_eq_update]
  exact not_martingale m _ hv



theorem normalAtMean_unbounded (m : ℕ) {w : ℝ≥0} (hw : 0 < w) (z : Fin m → ℝ) (B : ℝ) :
    0 < normalAtMean m w z {x | B < |x|} := by
  rw [normalAtMean_apply]
  exact unbounded_feature _ hw B

end Mean

section Time

 
noncomputable def truncatedTime (n N : ℕ) : ℝ≥0 := ∑ i ∈ Icc (n + 1) N, ((i : ℝ≥0) ^ 2)⁻¹

theorem truncatedTime_add (n k : ℕ) : truncatedTime n (n + k) = time n k := by
  induction k with
  | zero => simp [truncatedTime, time]
  | succ k ih =>
    rw [truncatedTime, ← Nat.add_assoc, sum_Icc_succ_top (by omega), ← truncatedTime, ih, time,
      time, sum_range_succ]
    push_cast
    rfl

 
theorem variance_normalAtMean_truncatedTime (v : ℝ≥0) (n N : ℕ) (z : Fin n → ℝ) :
    Var[id; normalAtMean n (v * truncatedTime n N) z] =
      v * ∑ i ∈ Icc (n + 1) N, ((i : ℝ) ^ 2)⁻¹ := by
  rw [normalAtMean_apply, variance_id_gaussianReal, NNReal.coe_mul, truncatedTime]
  push_cast
  rfl

 
theorem eventually_lt_of_ratio {n N : ℕ → ℕ} (hn : Tendsto n atTop atTop) {r : ℝ} (hr : 1 < r)
    (hN : Tendsto (fun i => (N i : ℝ) / n i) atTop (𝓝 r)) : ∀ᶠ i in atTop, n i < N i := by
  filter_upwards [hN.eventually (lt_mem_nhds hr), hn.eventually (eventually_gt_atTop 0)]
    with i h1 h2
  have h3 : (0 : ℝ) < n i := by exact_mod_cast h2
  exact_mod_cast (one_lt_div h3).1 h1

 
theorem tendsto_ratio_sub {n N : ℕ → ℕ} (hn : Tendsto n atTop atTop) {r : ℝ} (hr : 1 < r)
    (hN : Tendsto (fun i => (N i : ℝ) / n i) atTop (𝓝 r)) :
    Tendsto (fun i => ((n i : ℝ) + (N i - n i : ℕ)) / n i) atTop (𝓝 r) := by
  refine hN.congr' ?_
  filter_upwards [eventually_lt_of_ratio hn hr hN] with i hi
  rw [Nat.cast_sub hi.le, add_sub_cancel]

 
theorem tendsto_mul_truncatedTime {n N : ℕ → ℕ} (hn : Tendsto n atTop atTop) {r : ℝ} (hr : 1 < r)
    (hN : Tendsto (fun i => (N i : ℝ) / n i) atTop (𝓝 r)) :
    Tendsto (fun i => (n i : ℝ) * truncatedTime (n i) (N i)) atTop (𝓝 (1 - r⁻¹)) := by
  refine (time_limit hn (zero_lt_one.trans hr) (tendsto_ratio_sub hn hr hN)).congr' ?_
  filter_upwards [eventually_lt_of_ratio hn hr hN] with i hi
  rw [← truncatedTime_add, Nat.add_sub_cancel' hi.le]

end Time

section Model

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}




structure RunningMeanModel (μ : Measure Ω) (v : ℝ≥0) (n : ℕ) (Y : ℕ → Ω → ℝ) : Prop where
  measurable : ∀ m, Measurable (Y m)
  draws : ∀ m, n ≤ m → HasCondDistrib (Y m) (firstObservations Y m) (normalAtMean m v) μ

 
noncomputable def pathMean (Y : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  runningMean m (firstObservations Y m ω)

 
noncomputable def meanInnovation (Y : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  pathMean Y (m + 1) ω - pathMean Y m ω

 
theorem pathMean_succ (Y : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    pathMean Y (m + 1) ω = (m * pathMean Y m ω + Y m ω) / (m + 1) := by
  rw [pathMean, firstObservations_succ, runningMean_snoc, pathMean]

 
theorem meanInnovation_eq (Y : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    meanInnovation Y m ω = (Y m ω - pathMean Y m ω) / (m + 1) := by
  rw [meanInnovation, pathMean, firstObservations_succ, runningMean_snoc_eq_update, update,
    ← pathMean, add_sub_cancel_left]

 
theorem pathMean_add (Y : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) :
    pathMean Y (n + k) ω = pathMean Y n ω + ∑ j ∈ range k, meanInnovation Y (n + j) ω := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ← add_assoc (pathMean Y n ω), ← ih, meanInnovation, add_sub_cancel,
      Nat.add_assoc]

theorem measurable_pathMean {Y : ℕ → Ω → ℝ} (hY : ∀ m, Measurable (Y m)) (m : ℕ) :
    Measurable (pathMean Y m) :=
  (measurable_runningMean m).comp (measurable_firstObservations hY m)

theorem measurable_meanInnovation {Y : ℕ → Ω → ℝ} (hY : ∀ m, Measurable (Y m)) (m : ℕ) :
    Measurable (meanInnovation Y m) :=
  (measurable_pathMean hY (m + 1)).sub (measurable_pathMean hY m)

namespace RunningMeanModel

variable {v : ℝ≥0} {n : ℕ} {Y : ℕ → Ω → ℝ}

theorem locationScaleModel (h : RunningMeanModel μ v n Y) :
    LocationScaleModel μ (gaussianReal 0 v) runningMean (fun _ _ => 1) n Y where
  measurable := h.measurable
  measurable_location := measurable_runningMean
  measurable_scale _ := measurable_const
  scale_pos _ _ := one_pos
  draws := h.draws

theorem residual_eq (m : ℕ) (ω : Ω) : residual runningMean (fun _ _ => 1) Y m ω =
    Y m ω - pathMean Y m ω := by
  rw [residual, div_one, pathMean]

theorem mono (h : RunningMeanModel μ v n Y) {m : ℕ} (hm : n ≤ m) : RunningMeanModel μ v m Y :=
  ⟨h.measurable, fun l hl => h.draws l (hm.trans hl)⟩

variable [IsProbabilityMeasure μ]



theorem hasCondDistrib_innovations (h : RunningMeanModel μ v n Y) :
    HasCondDistrib (fun ω j => meanInnovation Y (n + j) ω) (firstObservations Y n)
      (Kernel.const _ (innovationPath n v)) μ := by
  have hf (j : ℕ) : Measurable fun e : ℝ => e / ((n + j : ℕ) + 1) := by fun_prop
  have h1 : (Measure.infinitePi fun _ : ℕ => gaussianReal 0 v).map
      (fun (e : ℕ → ℝ) (j : ℕ) => e j / ((n + j : ℕ) + 1)) = innovationPath n v := by
    rw [Measure.infinitePi_map_pi _ hf, innovationPath]
    refine congrArg Measure.infinitePi (funext fun j => ?_)
    simpa [update] using increment_law (n + j) 0 v
  have h2 : (fun ω j => meanInnovation Y (n + j) ω) = fun ω j =>
      residual runningMean (fun _ _ => 1) Y (n + j) ω / ((n + j : ℕ) + 1) :=
    funext fun ω => funext fun j => by rw [meanInnovation_eq, residual_eq]
  have h3 := h.locationScaleModel.hasCondDistrib_residuals.comp_left
    (f := fun (e : ℕ → ℝ) (j : ℕ) => e j / ((n + j : ℕ) + 1)) (by fun_prop)
  rw [h2]
  rw [Kernel.map_const _ (by fun_prop), h1] at h3
  exact h3

 
theorem iIndepFun_innovation (h : RunningMeanModel μ v n Y) :
    iIndepFun (fun j => meanInnovation Y (n + j)) μ := by
  have hm (j : ℕ) : Measurable (meanInnovation Y (n + j)) :=
    measurable_meanInnovation h.measurable _
  have h1 := h.hasCondDistrib_innovations.hasLaw_of_const.map_eq
  have h2 (j : ℕ) : μ.map (meanInnovation Y (n + j)) = gaussianReal 0 (incrementVar (n + j) v) := by
    have h3 := congrArg (Measure.map fun e : ℕ → ℝ => e j) h1
    rw [Measure.map_map (measurable_pi_apply j) (measurable_pi_iff.2 hm),
      map_eval_innovationPath] at h3
    exact h3
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
  simp only [h2]
  exact h1



theorem map_innovation (h : RunningMeanModel μ v n Y) {m : ℕ} (hm : n ≤ m) :
    μ.map (meanInnovation Y m) = gaussianReal 0 (v / (m + 1) ^ 2) := by
  have h1 := (h.mono hm).hasCondDistrib_innovations.hasLaw_of_const.map_eq
  have h2 := congrArg (Measure.map fun e : ℕ → ℝ => e 0) h1
  rw [Measure.map_map (measurable_pi_apply 0)
    (measurable_pi_iff.2 fun j => measurable_meanInnovation h.measurable _),
    map_eval_innovationPath] at h2
  exact h2

 
theorem indepFun_innovations (h : RunningMeanModel μ v n Y) :
    IndepFun (firstObservations Y n) (fun ω j => meanInnovation Y (n + j) ω) μ :=
  (indepFun_iff_hasCondDistrib_const_of_hasLaw
    (measurable_firstObservations h.measurable n).aemeasurable
      h.hasCondDistrib_innovations.hasLaw_of_const).2 h.hasCondDistrib_innovations



theorem hasCondDistrib_pathMean (h : RunningMeanModel μ v n Y) {N : ℕ} (hN : n ≤ N) :
    HasCondDistrib (pathMean Y N) (firstObservations Y n)
      (normalAtMean n (v * truncatedTime n N)) μ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  have h1 : Measurable fun p : (Fin n → ℝ) × (ℕ → ℝ) => runningMean n p.1 + ∑ j ∈ range k, p.2 j :=
    ((measurable_runningMean n).comp measurable_fst).add (by fun_prop)
  have h2 := hasCondDistrib_response _ h1 h.hasCondDistrib_innovations
  have h3 : responseKernel (innovationPath n v) h1 =
      normalAtMean n (v * truncatedTime n (n + k)) := by
    ext z : 1
    rw [responseKernel_apply, normalAtMean_apply, truncatedTime_add]
    simpa only [zero_add, add_zero] using block_law n v 0 k (runningMean n z)
  rw [h3] at h2
  have h4 : pathMean Y (n + k) = fun ω =>
      runningMean n (firstObservations Y n ω) + ∑ j ∈ range k, meanInnovation Y (n + j) ω :=
    funext (pathMean_add Y n k)
  rw [h4]
  exact h2



theorem exists_limit (h : RunningMeanModel μ v n Y) : ∃ Θ : Ω → ℝ, Measurable Θ ∧
    (∀ᵐ ω ∂μ, Tendsto (fun N => pathMean Y N ω) atTop (𝓝 (Θ ω))) ∧
    HasCondDistrib Θ (firstObservations Y n) (normalAtMean n (v * timeLimit n)) μ := by
  obtain ⟨S, hS, hlim⟩ := exists_seriesLimit n v 0
  have hm : Measurable fun ω (j : ℕ) => meanInnovation Y (n + j) ω :=
    measurable_pi_iff.2 fun j => measurable_meanInnovation h.measurable _
  have h1 : Measurable fun p : (Fin n → ℝ) × (ℕ → ℝ) => runningMean n p.1 + S p.2 :=
    ((measurable_runningMean n).comp measurable_fst).add (hS.comp measurable_snd)
  have h2 := hasCondDistrib_response _ h1 h.hasCondDistrib_innovations
  have h3 : responseKernel (innovationPath n v) h1 = normalAtMean n (v * timeLimit n) := by
    ext z : 1
    rw [responseKernel_apply, normalAtMean_apply]
    refine map_seriesLimit (h1.comp measurable_prodMk_left) (hlim.mono fun e he => ?_)
    simpa only [zero_add] using he.const_add (runningMean n z)
  rw [h3] at h2
  refine ⟨_, h1.comp ((measurable_firstObservations h.measurable n).prodMk hm), ?_, h2⟩
  rw [← h.hasCondDistrib_innovations.hasLaw_of_const.map_eq] at hlim
  filter_upwards [ae_of_ae_map hm.aemeasurable hlim] with ω hω
  rw [← tendsto_add_atTop_iff_nat n]
  refine (hω.const_add (pathMean Y n ω)).congr fun k => ?_
  rw [zero_add, Nat.add_comm k n, pathMean_add]

section Coverage

variable {t : ℝ}

 
theorem map_firstObservations_of_iid (h : RunningMeanModel μ v n Y)
    (hi : iIndepFun (fun i : Fin n => Y i) μ) (hl : ∀ i : Fin n, μ.map (Y i) = gaussianReal t v) :
    μ.map (firstObservations Y n) = Measure.pi fun _ : Fin n => gaussianReal t v := by
  have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun i : Fin n =>
    (h.measurable i).aemeasurable).1 hi
  simp only [hl] at h1
  exact h1



theorem map_pathMean_of_iid (h : RunningMeanModel μ v n Y) (hn : 1 ≤ n)
    (hi : iIndepFun (fun i : Fin n => Y i) μ) (hl : ∀ i : Fin n, μ.map (Y i) = gaussianReal t v) :
    μ.map (pathMean Y n) = gaussianReal t (v / n) := by
  have h1 := sample_mean_law hn t v
  rw [← h.map_firstObservations_of_iid hi hl, Measure.map_map (by fun_prop)
    (measurable_firstObservations h.measurable n)] at h1
  exact h1




theorem measureReal_mem_equalTailed (h : RunningMeanModel μ v n Y) (hv : 0 < v) (hn : 1 ≤ n)
    (hi : iIndepFun (fun i : Fin n => Y i) μ) (hl : ∀ i : Fin n, μ.map (Y i) = gaussianReal t v)
    {N : ℕ} (hN : n < N) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    μ.real {ω | t ∈ equalTailed (normalAtMean n (v * truncatedTime n N)
      (firstObservations Y n ω)) α} =
        2 * stdCDF (normalQuantile (1 - α / 2) * √((n : ℝ) * truncatedTime n N)) - 1 := by
  obtain ⟨k, hk, rfl⟩ : ∃ k, 0 < k ∧ N = n + k := ⟨N - n, by omega, by omega⟩
  have h1 (x : Fin n → ℝ) : normalAtMean n (v * truncatedTime n (n + k)) x =
      forecast n k ((n : ℝ)⁻¹ * ∑ i, x i) v := by
    rw [normalAtMean_apply, truncatedTime_add, forecast_law, runningMean]
  have h2 : MeasurableSet {x : Fin n → ℝ |
      t ∈ equalTailed (forecast n k ((n : ℝ)⁻¹ * ∑ i, x i) v) α} := by
    have h3 : Measurable fun x : Fin n → ℝ => (n : ℝ)⁻¹ * ∑ i, x i := by fun_prop
    simp only [equalTailed_forecast n hk _ hv hα, Set.mem_Icc]
    exact (measurableSet_le (h3.sub_const _) measurable_const).inter
      (measurableSet_le measurable_const (h3.add_const _))
  rw [truncatedTime_add, ← coverage_eq hn hk t hv hα, coverage,
    ← h.map_firstObservations_of_iid hi hl,
    map_measureReal_apply (measurable_firstObservations h.measurable n) h2]
  simp only [← truncatedTime_add, h1]
  rfl

end Coverage



theorem tendsto_measureReal_mem_equalTailed {μ : ℕ → Measure Ω} [∀ i, IsProbabilityMeasure (μ i)]
    {n N : ℕ → ℕ} {Y : ℕ → ℕ → Ω → ℝ} {t : ℝ} (h : ∀ i, RunningMeanModel (μ i) v (n i) (Y i))
    (hv : 0 < v) (hi : ∀ i, iIndepFun (fun j : Fin (n i) => Y i j) (μ i))
    (hl : ∀ i, ∀ j : Fin (n i), (μ i).map (Y i j) = gaussianReal t v)
    (hn : Tendsto n atTop atTop) {r : ℝ} (hr : 1 < r)
    (hN : Tendsto (fun i => (N i : ℝ) / n i) atTop (𝓝 r)) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun i => (μ i).real {ω | t ∈ equalTailed (normalAtMean (n i)
      (v * truncatedTime (n i) (N i)) (firstObservations (Y i) (n i) ω)) α}) atTop
        (𝓝 (2 * stdCDF (normalQuantile (1 - α / 2) * √(1 - r⁻¹)) - 1)) := by
  have h1 := (tendsto_mul_truncatedTime hn hr hN).sqrt.const_mul (normalQuantile (1 - α / 2))
  refine (((continuous_stdCDF.continuousAt.tendsto.comp h1).const_mul 2).sub_const 1).congr' ?_
  filter_upwards [eventually_lt_of_ratio hn hr hN, hn.eventually (eventually_gt_atTop 0)]
    with i h2 h3
  exact ((h i).measureReal_mem_equalTailed hv h3 (hi i) (hl i) h2 hα).symm



theorem exists_doubling_coverage {μ : ℕ → Measure Ω} [∀ i, IsProbabilityMeasure (μ i)]
    {n N : ℕ → ℕ} {Y : ℕ → ℕ → Ω → ℝ} {t : ℝ} (h : ∀ i, RunningMeanModel (μ i) v (n i) (Y i))
    (hv : 0 < v) (hi : ∀ i, iIndepFun (fun j : Fin (n i) => Y i j) (μ i))
    (hl : ∀ i, ∀ j : Fin (n i), (μ i).map (Y i j) = gaussianReal t v)
    (hn : Tendsto n atTop atTop) (hN : Tendsto (fun i => (N i : ℝ) / n i) atTop (𝓝 2)) :
    ∃ p ∈ Set.Ioo (0.83415 : ℝ) 0.83425,
      Tendsto (fun i => (μ i).real {ω | t ∈ equalTailed (normalAtMean (n i)
        (v * truncatedTime (n i) (N i)) (firstObservations (Y i) (n i) ω)) 0.05}) atTop (𝓝 p) :=
  ⟨_, HarmonicRule.raw_horizon_coverage_95,
    tendsto_measureReal_mem_equalTailed h hv hi hl hn one_lt_two hN (by norm_num)⟩

end RunningMeanModel



theorem RunningMeanModel.hasCondDistrib_second [IsProbabilityMeasure μ] {v : ℝ≥0} {n : ℕ}
    {Y : ℕ → Ω → ℝ} (h : RunningMeanModel μ v n Y) {m : ℕ} (hm : n ≤ m) :
    HasCondDistrib (Y (m + 1)) (firstObservations Y m)
      (normalAtMean m (v + v / (m + 1) ^ 2)) μ := by
  have h1 : Measurable fun p : (Fin m → ℝ) × (ℕ → ℝ) =>
      runningMean m p.1 + (p.2 0 + ((m + 1 : ℕ) + 1) * p.2 1) :=
    ((measurable_runningMean m).comp measurable_fst).add (by fun_prop)
  have h2 := hasCondDistrib_response _ h1 (h.mono hm).hasCondDistrib_innovations
  have h3 : (innovationPath m v).map ((fun e : ℕ → ℝ => e 0) +
      fun e : ℕ → ℝ => ((m + 1 : ℕ) + 1) * e 1) = gaussianReal (0 + 0) (incrementVar m v + v) := by
    refine gaussianReal_add_gaussianReal_of_indepFun ?_
      ⟨(measurable_pi_apply 0).aemeasurable, map_eval_innovationPath m v 0⟩
      ⟨((measurable_pi_apply 1).const_mul _).aemeasurable, ?_⟩
    · exact ((iIndepFun_innovationPath m v).indepFun zero_ne_one).comp measurable_id
        (by fun_prop : Measurable fun x : ℝ => ((m + 1 : ℕ) + 1) * x)
    · have h4 := simulated_observation (m + 1) 0 v
      rw [← map_eval_innovationPath m v 1, Measure.map_map (by fun_prop) (by fun_prop)] at h4
      simpa only [zero_add, Function.comp_def] using h4
  have h5 : responseKernel (innovationPath m v) h1 = normalAtMean m (v + v / (m + 1) ^ 2) := by
    ext z : 1
    have h6 := congrArg (Measure.map fun y => runningMean m z + y) h3
    rw [Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_add, add_zero,
      zero_add, add_comm (incrementVar m v)] at h6
    rw [responseKernel_apply, normalAtMean_apply]
    exact h6
  have h7 : Y (m + 1) = fun ω => runningMean m (firstObservations Y m ω) +
      (meanInnovation Y (m + 0) ω + ((m + 1 : ℕ) + 1) * meanInnovation Y (m + 1) ω) := by
    funext ω
    have h8 : ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.add_zero]
    rw [meanInnovation_eq Y (m + 1), mul_div_cancel₀ _ h8, meanInnovation, ← pathMean]
    ring
  rw [h5] at h2
  rw [h7]
  exact h2




theorem exists_runningMeanModel (v : ℝ≥0) (n : ℕ) (Q : Measure (Fin n → ℝ))
    [IsProbabilityMeasure Q] : ∃ μ : Measure (ℕ → ℝ), IsProbabilityMeasure μ ∧
      RunningMeanModel μ v n (fun m ω => ω m) ∧ μ.map (samplePrefix n) = Q := by
  obtain ⟨μ, h1, h2, h3⟩ := exists_locationScaleModel (P := gaussianReal 0 v) measurable_runningMean
    (fun _ => measurable_const (a := (1 : ℝ))) (fun _ _ => one_pos) n Q
  exact ⟨μ, h1, ⟨h2.measurable, h2.draws⟩, h3⟩

end Model

end CovarianceLoss.CitedRecursions

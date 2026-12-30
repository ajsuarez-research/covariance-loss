import CovarianceLoss.ClippedDerivative

open Set Filter Topology
open scoped Real

namespace CovarianceLoss.GaussianInterval.Clipped

theorem inverseScale_deriv {t : ℝ} (ht : t < 1) :
    HasDerivAt inverseScale (1/2 * (inverseScale t * (inverseScale t * inverseScale t))) t := by
  have hp : 0 < 1-t := by linarith
  have hs := (Real.hasDerivAt_sqrt hp.ne').comp t ((hasDerivAt_id' t).const_sub 1)
  refine (hs.inv (Real.sqrt_pos.mpr hp).ne').congr_deriv ?_
  unfold inverseScale
  simp only [Function.comp_apply]
  ring

theorem argument_time {t : ℝ} (ht : t < 1) (b x : ℝ) :
    HasDerivAt (fun s => argument b s x)
      (1/2 * (inverseScale t * (inverseScale t * argument b t x))) t := by
  unfold argument
  simp only [div_eq_mul_inv]
  refine ((inverseScale_deriv ht).const_mul (x+b)).congr_deriv ?_
  unfold inverseScale
  ring

theorem argument_space (t b x : ℝ) : HasDerivAt (argument b t) (inverseScale t) x := by
  simpa only [one_div] using! ((hasDerivAt_id' x).add_const b).div_const (√(1-t))

variable {b : ℝ} {f g : ℝ → ℝ → ℝ}

theorem GaussianTerm.time_deriv (hf : GaussianTerm b f) :
    ∃ h, GaussianTerm b h ∧ HasPartial .time f h := by
  induction hf with
  | density =>
    refine ⟨_, ((GaussianTerm.density (b := b)).shift.shift.inv.inv.scale (-1/2)), ?_⟩
    intro t x ht
    refine ((hasDerivAt_stdPDF _).comp t (argument_time ht b x)).congr_deriv ?_
    ring
  | scale r _ ih =>
    obtain ⟨h,hh,hd⟩ := ih
    exact ⟨_, hh.scale r, fun t x ht => (hd t x ht).const_mul r⟩
  | shift hf ih =>
    obtain ⟨h,hh,hd⟩ := ih
    refine ⟨_, (hf.shift.inv.inv.scale (1/2)).add hh.shift, ?_⟩
    intro t x ht
    refine ((argument_time ht b x).fun_mul (hd t x ht)).congr_deriv ?_
    ring
  | inv hf ih =>
    obtain ⟨h,hh,hd⟩ := ih
    refine ⟨_, (hf.inv.inv.inv.scale (1/2)).add hh.inv, ?_⟩
    intro t x ht
    refine ((inverseScale_deriv ht).fun_mul (hd t x ht)).congr_deriv ?_
    ring
  | add _ _ ih ig =>
    obtain ⟨h,hh,hd⟩ := ih
    obtain ⟨k,hk,he⟩ := ig
    exact ⟨_, hh.add hk, fun t x ht => (hd t x ht).fun_add (he t x ht)⟩

theorem GaussianTerm.space_deriv (hf : GaussianTerm b f) :
    ∃ h, GaussianTerm b h ∧ HasPartial .space f h := by
  induction hf with
  | density =>
    refine ⟨_, (GaussianTerm.density (b := b)).shift.inv.scale (-1), ?_⟩
    intro t x ht
    refine ((hasDerivAt_stdPDF _).comp x (argument_space t b x)).congr_deriv ?_
    ring
  | scale r _ ih =>
    obtain ⟨h,hh,hd⟩ := ih
    exact ⟨_, hh.scale r, fun t x ht => (hd t x ht).const_mul r⟩
  | shift hf ih =>
    obtain ⟨h,hh,hd⟩ := ih
    exact ⟨_, hf.inv.add hh.shift,
      fun t x ht => (argument_space t b x).fun_mul (hd t x ht)⟩
  | inv hf ih =>
    obtain ⟨h,hh,hd⟩ := ih
    exact ⟨_, hh.inv, fun t x ht => (hd t x ht).const_mul (inverseScale t)⟩
  | add _ _ ih ig =>
    obtain ⟨h,hh,hd⟩ := ih
    obtain ⟨k,hk,he⟩ := ig
    exact ⟨_, hh.add hk, fun t x ht => (hd t x ht).fun_add (he t x ht)⟩

end CovarianceLoss.GaussianInterval.Clipped

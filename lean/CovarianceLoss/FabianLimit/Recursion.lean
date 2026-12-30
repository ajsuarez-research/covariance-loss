import CovarianceLoss.ExternalLimit.Contraction
import CovarianceLoss.SpectralCollapse.GainAsymptotics




















namespace CovarianceLoss.FabianLimit

open Filter Finset
open scoped Topology RealInnerProductSpace

 
structure StepSizes (γ : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ γ n
  tendsto_zero : Tendsto γ atTop (𝓝 0)
  tendsto_sum : Tendsto (fun n => ∑ i ∈ range n, γ i) atTop atTop



def NegligibleForcing (γ e : ℕ → ℝ) : Prop :=
  Tendsto e atTop (𝓝 0) ∨ (∀ n, γ n = ((n : ℝ) + 1)⁻¹) ∧
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, e i) atTop (𝓝 0)

variable {γ e e' x p : ℕ → ℝ}

theorem StepSizes.eventually_mul_le (hγ : StepSizes γ) (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, γ n * a ≤ δ := by
  have h := hγ.tendsto_zero.mul_const a
  rw [zero_mul] at h
  exact h.eventually_le_const hδ

namespace NegligibleForcing

theorem of_tendsto (h : Tendsto e atTop (𝓝 0)) : NegligibleForcing γ e := Or.inl h

 
theorem tendsto_mean (h : NegligibleForcing γ e) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, e i) atTop (𝓝 0) :=
  h.elim (fun h => h.cesaro) And.right

theorem add (h : NegligibleForcing γ e) (h' : NegligibleForcing γ e') :
    NegligibleForcing γ fun n => e n + e' n := by
  have hm : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, (e i + e' i)) atTop (𝓝 0) := by
    simpa [sum_add_distrib, mul_add] using h.tendsto_mean.add h'.tendsto_mean
  rcases h with h | ⟨hγ, -⟩
  · rcases h' with h' | ⟨hγ, -⟩
    · exact Or.inl (by simpa using h.add h')
    · exact Or.inr ⟨hγ, hm⟩
  · exact Or.inr ⟨hγ, hm⟩

theorem const_mul (a : ℝ) (h : NegligibleForcing γ e) :
    NegligibleForcing γ fun n => a * e n := by
  rcases h with h | ⟨hγ, h⟩
  · exact Or.inl (by simpa using h.const_mul a)
  · refine Or.inr ⟨hγ, ?_⟩
    have h1 := h.const_mul a
    rw [mul_zero] at h1
    refine h1.congr fun n => ?_
    rw [← mul_sum]
    ring



theorem of_forall_le (h0 : ∀ n, 0 ≤ e n)
    (h : ∀ ε > 0, ∃ y, NegligibleForcing γ y ∧ ∀ n, e n ≤ ε + y n) : NegligibleForcing γ e := by
  by_cases hγ : ∀ n, γ n = ((n : ℝ) + 1)⁻¹
  · refine Or.inr ⟨hγ, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
    obtain ⟨y, hy, hle⟩ := h (ε / 2) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hy.tendsto_mean.eventually_lt_const (half_pos hε))
    refine ⟨N, fun n hn => ?_⟩
    have h1 : (n : ℝ)⁻¹ * ∑ i ∈ range n, e i ≤ (n : ℝ)⁻¹ * ∑ i ∈ range n, (ε / 2 + y i) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hle i) (by positivity)
    have h2 : (n : ℝ)⁻¹ * ∑ i ∈ range n, (ε / 2 + y i) ≤
        ε / 2 + (n : ℝ)⁻¹ * ∑ i ∈ range n, y i := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_add, ← mul_assoc]
      have : (n : ℝ)⁻¹ * n ≤ 1 := inv_mul_le_one
      nlinarith
    have h3 : 0 ≤ (n : ℝ)⁻¹ * ∑ i ∈ range n, e i :=
      mul_nonneg (by positivity) (sum_nonneg fun i _ => h0 i)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h3]
    linarith [hN n hn]
  · refine Or.inl (Metric.tendsto_atTop.2 fun ε hε => ?_)
    obtain ⟨y, hy, hle⟩ := h (ε / 2) (by positivity)
    have hy' : Tendsto y atTop (𝓝 0) := hy.resolve_right fun h => hγ h.1
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hy'.eventually_lt_const (half_pos hε))
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 n)]
    linarith [hN n hn, hle n]



theorem tendsto_zero {c : ℝ} (he : NegligibleForcing γ e) (hγ : StepSizes γ) (hc : 0 < c)
    (hx : ∀ n, 0 ≤ x n)
    (h : ∀ᶠ n in atTop, x (n + 1) ≤ (1 - c * γ n) * x n + γ n * e n) :
    Tendsto x atTop (𝓝 0) := by
  have hp : ∀ᶠ n in atTop, 0 ≤ c * γ n ∧ c * γ n ≤ 1 := by
    filter_upwards [hγ.eventually_mul_le c one_pos] with n hn
    exact ⟨mul_nonneg hc.le (hγ.nonneg n), by rwa [mul_comm]⟩
  have hsum : Tendsto (fun n => ∑ i ∈ range n, c * γ i) atTop atTop := by
    simp_rw [← mul_sum]
    exact hγ.tendsto_sum.const_mul_atTop hc
  rcases he with he | ⟨hh, he⟩
  · have he' : Tendsto (fun n => e n / c) atTop (𝓝 0) := by simpa using he.div_const c
    refine SpectralCollapse.tendsto_zero_of_contraction hx hp hsum he' ?_
    filter_upwards [h] with n hn
    refine hn.trans_eq ?_
    field_simp
  · set s : ℕ → ℝ := fun n => (n : ℝ)⁻¹ * ∑ i ∈ range n, e i with hs
    have hs1 : ∀ n, s (n + 1) = (1 - γ n) * s n + γ n * e n := by
      intro n
      rw [hh n]
      simp only [hs, sum_range_succ]
      push_cast
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have : (n : ℝ) ≠ 0 := by positivity
        have : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
    have he' : Tendsto (fun n => |1 - c| * |s n| / c) atTop (𝓝 0) := by
      simpa using (he.abs.const_mul |1 - c|).div_const c
    have hz : Tendsto (fun n => max (x n - s n) 0) atTop (𝓝 0) := by
      refine SpectralCollapse.tendsto_zero_of_contraction (fun n => le_max_right _ _) hp hsum he' ?_
      filter_upwards [h, hp] with n hn hpn
      have e1 : c * γ n * (|1 - c| * |s n| / c) = γ n * |(1 - c) * s n| := by
        rw [abs_mul (1 - c) (s n), mul_comm c, mul_assoc, mul_div_cancel₀ _ hc.ne']
      have e2 : 0 ≤ (1 - c * γ n) * max (x n - s n) 0 :=
        mul_nonneg (by linarith [hpn.2]) (le_max_right _ _)
      rw [e1]
      refine max_le ?_ (add_nonneg e2 (mul_nonneg (hγ.nonneg n) (abs_nonneg _)))
      have e3 := mul_le_mul_of_nonneg_left (le_max_left (x n - s n) 0)
        (show 0 ≤ 1 - c * γ n by linarith [hpn.2])
      have e4 := mul_le_mul_of_nonneg_left (le_abs_self ((1 - c) * s n)) (hγ.nonneg n)
      rw [hs1 n]
      nlinarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hz.add he) hx fun n => ?_
    have := le_max_left (x n - s n) 0
    change x n ≤ max (x n - s n) 0 + s n
    linarith

end NegligibleForcing



theorem exists_bound_of_contraction {K : ℝ} (hp : ∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1)
    (h : ∀ᶠ n in atTop, x (n + 1) ≤ (1 - p n) * x n + p n * K) : ∃ C, ∀ n, x n ≤ C := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hp.and h)
  have h1 : ∀ n, N ≤ n → x n ≤ max (x N) K := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_max_left _ _
    | succ n hn ih =>
      obtain ⟨⟨h0, h1⟩, h2⟩ := hN n hn
      calc x (n + 1) ≤ (1 - p n) * x n + p n * K := h2
        _ ≤ (1 - p n) * max (x N) K + p n * max (x N) K :=
          add_le_add (mul_le_mul_of_nonneg_left ih (by linarith))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) h0)
        _ = max (x N) K := by ring
  have h2 : 0 ≤ ∑ i ∈ range N, |x i| := sum_nonneg fun i _ => abs_nonneg _
  refine ⟨∑ i ∈ range N, |x i| + |max (x N) K|, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · have h3 := single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _) (mem_range.2 hn)
    linarith [le_abs_self (x n), abs_nonneg (max (x N) K)]
  · linarith [h1 n hn, le_abs_self (max (x N) K)]



theorem exists_seq_of_step {P : ℕ → ℝ → Prop} {f : ℕ → ℝ → ℝ} {N : ℕ} (h0 : ∀ n, ∃ a, P n a)
    (hf : ∀ n, N ≤ n → ∀ a, P n a → P (n + 1) (f n a)) :
    ∃ d : ℕ → ℝ, (∀ n, P n (d n)) ∧ ∀ n, N ≤ n → d (n + 1) = f n (d n) := by
  choose A hA using h0
  let d : ℕ → ℝ := fun n => Nat.rec (A 0) (fun n a => if N ≤ n then f n a else A (n + 1)) n
  have hd : ∀ n, d (n + 1) = if N ≤ n then f n (d n) else A (n + 1) := fun n => rfl
  refine ⟨d, fun n => ?_, fun n hn => by rw [hd, ite_eq_left hn]⟩
  induction n with
  | zero => exact hA 0
  | succ n ih =>
    rw [hd]
    split_ifs with hn
    · exact hf n hn _ ih
    · exact hA _

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]



theorem eventually_norm_one_sub_smul_le {B : H →L[ℝ] H} {b : ℝ} (hb : 0 < b)
    (hB : ∀ x, b * ‖x‖ ^ 2 ≤ ⟪x, B x⟫) (hγ : StepSizes γ) :
    ∀ᶠ n in atTop, ∀ D : H →L[ℝ] H, ‖D - B‖ ≤ b / 2 → ‖1 - γ n • D‖ ≤ 1 - b / 4 * γ n := by
  filter_upwards [hγ.eventually_mul_le ((‖B‖ + b / 2) ^ 2) (half_pos hb),
    hγ.eventually_mul_le (b / 4) one_pos] with n h1 h2 D hD
  refine ExternalLimit.norm_one_sub_smul_le
    (fun x => ExternalLimit.coercive_of_norm_sub_le hB hD x) (g := ‖B‖ + b / 2) ?_
    (hγ.nonneg n) (by linarith) (by linarith)
  calc ‖D‖ = ‖B + (D - B)‖ := by rw [add_sub_cancel]
    _ ≤ ‖B‖ + b / 2 := (norm_add_le _ _).trans (by linarith)

end CovarianceLoss.FabianLimit

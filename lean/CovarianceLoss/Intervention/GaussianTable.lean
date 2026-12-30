import CovarianceLoss.Intervention.RationalPolynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds













namespace CovarianceLoss.Intervention

open MeasureTheory Finset RatPoly

noncomputable section

 
def oneInt (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, Real.exp (-(y ^ 2 / 2))

 
def cosInt (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, Real.cos y * Real.exp (-(y ^ 2 / 2))

 
def sinInt (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, Real.sin y * Real.exp (-(y ^ 2 / 2))

end

 
def expList : List ℚ := (List.range 72).map fun m => (-1 / 2 : ℚ) ^ m / m.factorial

 
def cosList : List ℚ := (List.range 19).map fun k => (-1 : ℚ) ^ k / (2 * k).factorial

 
def sinList : List ℚ := (List.range 19).map fun k => (-1 : ℚ) ^ k / (2 * k + 1).factorial

variable {x y : ℝ}

theorem abs_exp_sub_evalReal_le (hy : |y| ≤ 6) :
    |Real.exp (-(y ^ 2 / 2)) - evalReal (y ^ 2) expList| ≤ 1 / 10 ^ 13 := by
  have hy2 : y ^ 2 / 2 ≤ 18 := by
    have h := sq_le_sq' (abs_le.1 hy).1 (abs_le.1 hy).2
    linarith
  have h1 : evalReal (y ^ 2) expList = ∑ m ∈ range 72, (-(y ^ 2 / 2)) ^ m / (m.factorial : ℝ) := by
    rw [expList, evalReal_range]
    refine sum_congr rfl fun m _ => ?_
    push_cast
    rw [show -(y ^ 2 / 2) = -1 / 2 * y ^ 2 by ring, mul_pow]
    ring
  have hn : ‖((-(y ^ 2 / 2) : ℝ) : ℂ)‖ = y ^ 2 / 2 := by
    rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]
  have h2 := Complex.exp_bound' (x := ((-(y ^ 2 / 2) : ℝ) : ℂ)) (n := 72) (by
    rw [hn]
    norm_num
    linarith)
  have h3 : Complex.exp ((-(y ^ 2 / 2) : ℝ) : ℂ) -
      ∑ m ∈ range 72, ((-(y ^ 2 / 2) : ℝ) : ℂ) ^ m / (m.factorial : ℂ) =
        ((Real.exp (-(y ^ 2 / 2)) - ∑ m ∈ range 72, (-(y ^ 2 / 2)) ^ m / (m.factorial : ℝ) : ℝ) :
          ℂ) := by
    push_cast
    rfl
  rw [h3, Complex.norm_real, hn, Real.norm_eq_abs, ← h1] at h2
  refine h2.trans ?_
  have h4 : (y ^ 2 / 2) ^ 72 ≤ (18 : ℝ) ^ 72 := pow_le_pow_left₀ (by positivity) hy2 72
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h4 (by positivity))
    zero_le_two).trans ?_
  norm_num [Nat.factorial]

theorem abs_cos_sub_evalReal_le (hy : |y| ≤ 6) :
    |Real.cos y - evalReal (y ^ 2) cosList| ≤ 1 / 10 ^ 13 := by
  have h1 : evalReal (y ^ 2) cosList =
      ∑ i ∈ range 19, (-1) ^ i * y ^ (2 * i) / ((2 * i).factorial : ℝ) := by
    rw [cosList, evalReal_range]
    refine sum_congr rfl fun m _ => ?_
    push_cast
    rw [pow_mul]
    ring
  have h2 := Real.cos_le_sum y (n := 19) (by decide)
  have h3 : ∑ i ∈ range 20, (-1) ^ i * y ^ (2 * i) / ((2 * i).factorial : ℝ) ≤ Real.cos y := by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp [sum_range_succ]
    · exact (Real.sum_lt_cos hy0 (by decide) (by norm_num)).le
  rw [sum_range_succ] at h3
  have h4 : y ^ (2 * 19) / ((2 * 19).factorial : ℝ) ≤ 1 / 10 ^ 13 := by
    have h5 : y ^ (2 * 19) ≤ (6 : ℝ) ^ (2 * 19) := by
      rw [← Even.pow_abs (by decide : Even (2 * 19))]
      exact pow_le_pow_left₀ (abs_nonneg y) hy _
    refine (div_le_div_of_nonneg_right h5 (by positivity)).trans ?_
    norm_num [Nat.factorial]
  rw [h1, abs_le]
  constructor
  · have h5 : (-1 : ℝ) ^ 19 * y ^ (2 * 19) / ((2 * 19).factorial : ℝ) =
        -(y ^ (2 * 19) / ((2 * 19).factorial : ℝ)) := by ring
    linarith [show (0 : ℝ) ≤ 1 / 10 ^ 13 by positivity]
  · have h5 : (-1 : ℝ) ^ 19 * y ^ (2 * 19) / ((2 * 19).factorial : ℝ) =
        -(y ^ (2 * 19) / ((2 * 19).factorial : ℝ)) := by ring
    linarith [show (0 : ℝ) ≤ 1 / 10 ^ 13 by positivity]

theorem abs_sin_sub_evalReal_le (hy0 : 0 ≤ y) (hy : y ≤ 6) :
    |Real.sin y - y * evalReal (y ^ 2) sinList| ≤ 1 / 10 ^ 13 := by
  have h1 : y * evalReal (y ^ 2) sinList =
      ∑ i ∈ range 19, (-1) ^ i * y ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ) := by
    rw [sinList, evalReal_range, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    push_cast
    rw [pow_succ y (2 * m), pow_mul y 2 m]
    ring
  rcases hy0.eq_or_lt with rfl | hy0'
  · simp
  have h2 := Real.sin_lt_sum_of_pos hy0' (n := 19) (by decide)
  have h3 := Real.sum_lt_sin_of_pos hy0' (n := 20) (by decide) (by norm_num)
  rw [sum_range_succ] at h3
  have h4 : y ^ (2 * 19 + 1) / ((2 * 19 + 1).factorial : ℝ) ≤ 1 / 10 ^ 13 := by
    have h5 : y ^ (2 * 19 + 1) ≤ (6 : ℝ) ^ (2 * 19 + 1) := pow_le_pow_left₀ hy0 hy _
    refine (div_le_div_of_nonneg_right h5 (by positivity)).trans ?_
    norm_num [Nat.factorial]
  have h5 : (-1 : ℝ) ^ 19 * y ^ (2 * 19 + 1) / ((2 * 19 + 1).factorial : ℝ) =
      -(y ^ (2 * 19 + 1) / ((2 * 19 + 1).factorial : ℝ)) := by ring
  rw [h1, abs_le]
  constructor <;> linarith [show (0 : ℝ) ≤ 1 / 10 ^ 13 by positivity]

 
theorem abs_mul_exp_sub_le {g G E : ℝ} (hg : |g| ≤ 1) (hG : |g - G| ≤ 1 / 10 ^ 13)
    (hE : |Real.exp (-(y ^ 2 / 2)) - E| ≤ 1 / 10 ^ 13) :
    |g * Real.exp (-(y ^ 2 / 2)) - G * E| ≤ 3 / 10 ^ 13 := by
  have h1 : g * Real.exp (-(y ^ 2 / 2)) - G * E =
      g * (Real.exp (-(y ^ 2 / 2)) - E) + E * (g - G) := by ring
  have h2 : |E| ≤ 2 := by
    have h3 : Real.exp (-(y ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := sq_nonneg y
      linarith)
    have h4 := Real.exp_pos (-(y ^ 2 / 2))
    have h5 := abs_le.1 hE
    rw [abs_le]
    constructor <;> norm_num at h5 ⊢ <;> linarith [h5.1, h5.2]
  rw [h1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h3 := mul_le_mul hg hE (abs_nonneg _) zero_le_one
  have h4 := mul_le_mul h2 hG (abs_nonneg _) zero_le_two
  linarith

 
theorem abs_integral_sub_le {F G : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G) {ε : ℝ}
    (hx0 : 0 ≤ x) (h : ∀ y, 0 ≤ y → y ≤ x → |F y - G y| ≤ ε) :
    |(∫ y in (0 : ℝ)..x, F y) - ∫ y in (0 : ℝ)..x, G y| ≤ ε * x := by
  rw [← intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _)]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (C := ε)
    (f := fun y => F y - G y) fun y hy => by
      rw [Set.uIoc_of_le hx0] at hy
      exact h y hy.1.le hy.2
  rwa [sub_zero, abs_of_nonneg hx0] at h1

 
def approxOne (x : ℚ) : ℚ := x * evalRat (x ^ 2) (anti 1 0 expList)

 
def approxCos (x : ℚ) : ℚ := x * evalRat (x ^ 2) (anti 1 0 (mul cosList expList))

 
def approxSin (x : ℚ) : ℚ := x ^ 2 * evalRat (x ^ 2) (anti 2 0 (mul sinList expList))

theorem continuous_exp_half : Continuous fun y : ℝ => Real.exp (-(y ^ 2 / 2)) := by fun_prop

theorem continuous_mul_self_of (g : ℝ → ℝ) (hg : Continuous g) :
    Continuous fun y : ℝ => y * g y :=
  continuous_id.mul hg

theorem abs_oneInt_sub_le {q : ℚ} (h0 : 0 ≤ q) (h6 : q ≤ 6) :
    |oneInt q - (approxOne q : ℚ)| ≤ 6 / 10 ^ 13 := by
  have h0' : (0 : ℝ) ≤ q := by exact_mod_cast h0
  have h6' : (q : ℝ) ≤ 6 := by exact_mod_cast h6
  have h1 : ((approxOne q : ℚ) : ℝ) = ∫ y in (0 : ℝ)..q, evalReal (y ^ 2) expList := by
    have h2 := integral_evalReal 0 (q : ℝ) expList 0
    simp only [mul_zero, zero_add, pow_zero, one_mul, pow_one] at h2
    rw [h2, approxOne, Rat.cast_mul, cast_evalRat, Rat.cast_pow]
  have hc : Continuous fun y : ℝ => evalReal (y ^ 2) expList :=
    (continuous_evalReal expList).comp (continuous_pow 2)
  rw [h1, oneInt]
  refine (abs_integral_sub_le continuous_exp_half hc h0' fun y hy hy' =>
    abs_exp_sub_evalReal_le (abs_le.2 ⟨by linarith, hy'.trans h6'⟩)).trans ?_
  linarith

theorem abs_cosInt_sub_le {q : ℚ} (h0 : 0 ≤ q) (h6 : q ≤ 6) :
    |cosInt q - (approxCos q : ℚ)| ≤ 18 / 10 ^ 13 := by
  have h0' : (0 : ℝ) ≤ q := by exact_mod_cast h0
  have h6' : (q : ℝ) ≤ 6 := by exact_mod_cast h6
  have h1 : ((approxCos q : ℚ) : ℝ) =
      ∫ y in (0 : ℝ)..q, evalReal (y ^ 2) (mul cosList expList) := by
    have h2 := integral_evalReal 0 (q : ℝ) (mul cosList expList) 0
    simp only [mul_zero, zero_add, pow_zero, one_mul, pow_one] at h2
    rw [h2, approxCos, Rat.cast_mul, cast_evalRat, Rat.cast_pow]
  have hc : Continuous fun y : ℝ => evalReal (y ^ 2) (mul cosList expList) :=
    (continuous_evalReal (mul cosList expList)).comp (continuous_pow 2)
  rw [h1, cosInt]
  refine (abs_integral_sub_le (Real.continuous_cos.mul continuous_exp_half) hc h0'
    fun y hy hy' => ?_).trans (b := 3 / 10 ^ 13 * (q : ℝ)) (by linarith)
  have hy6 : |y| ≤ 6 := abs_le.2 ⟨by linarith, hy'.trans h6'⟩
  rw [evalReal_mul]
  exact abs_mul_exp_sub_le (Real.abs_cos_le_one y) (abs_cos_sub_evalReal_le hy6)
    (abs_exp_sub_evalReal_le hy6)

theorem abs_sinInt_sub_le {q : ℚ} (h0 : 0 ≤ q) (h6 : q ≤ 6) :
    |sinInt q - (approxSin q : ℚ)| ≤ 18 / 10 ^ 13 := by
  have h0' : (0 : ℝ) ≤ q := by exact_mod_cast h0
  have h6' : (q : ℝ) ≤ 6 := by exact_mod_cast h6
  have h1 : ((approxSin q : ℚ) : ℝ) =
      ∫ y in (0 : ℝ)..q, y * evalReal (y ^ 2) (mul sinList expList) := by
    have h2 := integral_evalReal 1 (q : ℝ) (mul sinList expList) 0
    simp only [mul_zero, zero_add, pow_one, one_add_one_eq_two] at h2
    rw [h2, approxSin, Rat.cast_mul, cast_evalRat, Rat.cast_pow]
  have h2 : Continuous fun y : ℝ => evalReal (y ^ 2) (mul sinList expList) :=
    (continuous_evalReal (mul sinList expList)).comp (continuous_pow 2)
  have hc : Continuous fun y : ℝ => y * evalReal (y ^ 2) (mul sinList expList) :=
    continuous_mul_self_of (fun y => evalReal (y ^ 2) (mul sinList expList)) h2
  rw [h1, sinInt]
  refine (abs_integral_sub_le (Real.continuous_sin.mul continuous_exp_half) hc h0'
    fun y hy hy' => ?_).trans (b := 3 / 10 ^ 13 * (q : ℝ)) (by linarith)
  have hy6 : |y| ≤ 6 := abs_le.2 ⟨by linarith, hy'.trans h6'⟩
  rw [evalReal_mul, ← mul_assoc]
  exact abs_mul_exp_sub_le (Real.abs_sin_le_one y) (abs_sin_sub_evalReal_le hy (hy'.trans h6'))
    (abs_exp_sub_evalReal_le hy6)

 
def tableOne : List ℤ := [
  0, 1246752406891, 2474200668418, 3663932700381, 4799252189599, 5865872895593, 6852436080429,
  7750821668647, 8556243918921, 9267142166310, 9884894274338, 10413393066050, 10858533176660,
  11227657297544, 11529007220628, 11771217574688, 11962880133226, 12112195605473, 12226719285159,
  12313197899455, 12377488146339, 12424542997504, 12458449785388, 12482504035646, 12499304447415,
  12510856813639, 12518677500291, 12523889948265, 12527310226885, 12529519778429, 12530925080484,
  12531805030722, 12532347492852, 12532676726043, 12532873451546, 12532989180113, 12533056206120,
  12533094424208, 12533115878659, 12533127736037, 12533134187866, 12533137644072, 12533139466874,
  12533140413333, 12533140897157, 12533141140655, 12533141261305, 12533141320159, 12533141348425]

 
def tableCos : List ℤ := [
  0, 1243514942901, 2448721344786, 3580244344607, 4608236910621, 5510346609694, 6272860838011,
  6890954849141, 7368089204719, 7714708941408, 7946469976496, 8082250557240, 8142196616109,
  8146006759294, 8111597311500, 8054214346956, 7985990930804, 7915893594172, 7849967650089,
  7791777114738, 7742938879920, 7703667279205, 7673268424633, 7650548277245, 7634120287258,
  7622615192205, 7614806370176, 7609669414495, 7606395483224, 7604375934897, 7603172183437,
  7602480704196, 7602099449270, 7601898982271, 7601799541315, 7601753920763, 7601735368672,
  7601729442292, 7601728778673, 7601729889544, 7601731288596, 7601732452061, 7601733274466,
  7601733803252, 7601734121379, 7601734303058, 7601734402364, 7601734454584, 7601734481086]

 
def tableSin : List ℤ := [
  0, 77719473065, 306076874081, 671148124225, 1151257802826, 1719059154351, 2344049897169,
  2995208238854, 3643440139996, 4263580686874, 4835777029562, 5346180582669, 5786974031250,
  6155838788288, 6455020851020, 6690173860581, 6869150003807, 7000879156966, 7094433668880,
  7158329875549, 7200075669160, 7225941381502, 7240911113903, 7248763111797, 7252228700383,
  7253186627775, 7252860271471, 7251996407761, 7251014265791, 7250121374602, 7249397969773,
  7248854671483, 7248469273414, 7248208374426, 7248038778548, 7247932502042, 7247868139392,
  7247830408359, 7247808977902, 7247797180285, 7247790886191, 7247787634041, 7247786008610,
  7247785224371, 7247784860252, 7247784698360, 7247784629979, 7247784602913, 7247784593138]

 
def closeTo (q : ℚ) (t : ℤ) : Bool := decide (|q * 10 ^ 13 - t| ≤ 1)

set_option maxRecDepth 100000 in
theorem check_tableOne :
    ((List.range 49).all fun j => closeTo (approxOne (j / 8)) (tableOne.getD j 0)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem check_tableCos :
    ((List.range 49).all fun j => closeTo (approxCos (j / 8)) (tableCos.getD j 0)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem check_tableSin :
    ((List.range 49).all fun j => closeTo (approxSin (j / 8)) (tableSin.getD j 0)) = true := by
  decide +kernel

 
def oddEntry (l : List ℤ) (j : ℤ) : ℚ :=
  (if j < 0 then -l.getD j.natAbs 0 else l.getD j.natAbs 0 : ℤ) / 10 ^ 13

 
def evenEntry (l : List ℤ) (j : ℤ) : ℚ :=
  (l.getD j.natAbs 0 : ℤ) / 10 ^ 13

theorem oneInt_neg (x : ℝ) : oneInt (-x) = -oneInt x := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x)
    fun y : ℝ => Real.exp (-(y ^ 2 / 2))
  simp only [neg_sq, neg_zero] at h
  rw [oneInt, oneInt, h, intervalIntegral.integral_symm]

theorem cosInt_neg (x : ℝ) : cosInt (-x) = -cosInt x := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x)
    fun y : ℝ => Real.cos y * Real.exp (-(y ^ 2 / 2))
  simp only [neg_sq, neg_zero, Real.cos_neg] at h
  rw [cosInt, cosInt, h, intervalIntegral.integral_symm]

theorem sinInt_neg (x : ℝ) : sinInt (-x) = sinInt x := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x)
    fun y : ℝ => Real.sin y * Real.exp (-(y ^ 2 / 2))
  simp only [neg_sq, neg_zero, Real.sin_neg, neg_mul, intervalIntegral.integral_neg] at h
  rw [sinInt, sinInt, intervalIntegral.integral_symm, ← h, neg_neg]

 
theorem abs_sub_entry_le {l : List ℤ} {A : ℚ → ℚ} {I : ℝ → ℝ} {n : ℕ} (hn : n ≤ 48)
    (hl : ((List.range 49).all fun j => closeTo (A (j / 8)) (l.getD j 0)) = true)
    (hI : ∀ q : ℚ, 0 ≤ q → q ≤ 6 → |I q - (A q : ℚ)| ≤ 18 / 10 ^ 13) :
    |I ((n : ℝ) / 8) - ((l.getD n 0 : ℤ) : ℝ) / 10 ^ 13| ≤ 2 / 10 ^ 12 := by
  have h1 := List.all_eq_true.1 hl n (List.mem_range.2 (by lia))
  have h2 : |A (n / 8) * 10 ^ 13 - (l.getD n 0 : ℤ)| ≤ 1 := of_decide_eq_true h1
  have h3 : |((A (n / 8) : ℚ) : ℝ) * 10 ^ 13 - ((l.getD n 0 : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast h2
  have hn' : (n : ℚ) ≤ 48 := by exact_mod_cast hn
  have h4 := hI (n / 8) (by positivity) (by linarith)
  push_cast at h4
  have h5 := abs_le.1 h3
  have h6 := abs_le.1 h4
  rw [abs_le]
  constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]

theorem cast_eq_neg_natAbs {j : ℤ} (h : j < 0) : (j : ℝ) = -((j.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast h), neg_neg]

theorem cast_eq_natAbs {j : ℤ} (h : ¬j < 0) : (j : ℝ) = ((j.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast not_lt.1 h)]

theorem abs_oneInt_sub_entry_le {j : ℤ} (hj : j.natAbs ≤ 48) :
    |oneInt ((j : ℝ) / 8) - (oddEntry tableOne j : ℚ)| ≤ 2 / 10 ^ 12 := by
  have h := abs_sub_entry_le hj check_tableOne fun q h0 h6 =>
    (abs_oneInt_sub_le h0 h6).trans (by norm_num)
  rw [oddEntry]
  split_ifs with h0
  · rw [cast_eq_neg_natAbs h0, neg_div, oneInt_neg]
    have h1 : (((-tableOne.getD j.natAbs 0 : ℤ) / 10 ^ 13 : ℚ) : ℝ) =
        -(((tableOne.getD j.natAbs 0 : ℤ) : ℝ) / 10 ^ 13) := by
      push_cast
      ring
    rw [h1, ← neg_sub', abs_neg]
    exact h
  · rw [cast_eq_natAbs h0]
    exact_mod_cast h

theorem abs_cosInt_sub_entry_le {j : ℤ} (hj : j.natAbs ≤ 48) :
    |cosInt ((j : ℝ) / 8) - (oddEntry tableCos j : ℚ)| ≤ 2 / 10 ^ 12 := by
  have h := abs_sub_entry_le hj check_tableCos fun q h0 h6 => abs_cosInt_sub_le h0 h6
  rw [oddEntry]
  split_ifs with h0
  · rw [cast_eq_neg_natAbs h0, neg_div, cosInt_neg]
    have h1 : (((-tableCos.getD j.natAbs 0 : ℤ) / 10 ^ 13 : ℚ) : ℝ) =
        -(((tableCos.getD j.natAbs 0 : ℤ) : ℝ) / 10 ^ 13) := by
      push_cast
      ring
    rw [h1, ← neg_sub', abs_neg]
    exact h
  · rw [cast_eq_natAbs h0]
    exact_mod_cast h

theorem abs_sinInt_sub_entry_le {j : ℤ} (hj : j.natAbs ≤ 48) :
    |sinInt ((j : ℝ) / 8) - (evenEntry tableSin j : ℚ)| ≤ 2 / 10 ^ 12 := by
  have h := abs_sub_entry_le hj check_tableSin fun q h0 h6 => abs_sinInt_sub_le h0 h6
  have h1 : sinInt ((j : ℝ) / 8) = sinInt (((j.natAbs : ℕ) : ℝ) / 8) := by
    by_cases h0 : j < 0
    · rw [cast_eq_neg_natAbs h0, neg_div, sinInt_neg]
    · rw [cast_eq_natAbs h0]
  rw [h1, evenEntry]
  exact_mod_cast h

end CovarianceLoss.Intervention

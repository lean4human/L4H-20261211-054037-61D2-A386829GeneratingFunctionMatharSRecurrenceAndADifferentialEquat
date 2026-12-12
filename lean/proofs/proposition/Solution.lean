-- trureturing-ref: 161296a1dd0b21b69463bd6b0aeae39ad62ae632
import Target
import D5.S3.ArithSums.MatharA386829

open PowerSeries

private noncomputable def A : PowerSeries ℚ := PowerSeries.mk fun n => (mathar_a n : ℚ)

private theorem mathar_recurrence (n : ℕ) (hn : 2 ≤ n) :
    2 * (n : ℤ) * mathar_a n + (20 - 31 * (n : ℤ)) * mathar_a (n - 1) +
      90 * (1 - 2 * (n : ℤ)) * mathar_a (n - 2) = 0 :=
  D5.S3.ArithSums.MatharA386829.result.1 n hn

private theorem first_order_equation :
    (2 - 31 * X - 180 * X ^ 2) * derivative A -
      (11 + 270 * X) * A = C 15 := by
  ext n
  cases n with
  | zero =>
    simp only [sub_mul, add_mul, pow_two, mul_assoc, map_sub, map_add,
      coeff_ofNat_mul, coeff_zero_X_mul, coeff_derivative, A, coeff_mk, coeff_C, ite_true]
    norm_num [mathar_a, Finset.sum_range_succ, Nat.choose]
  | succ n =>
    cases n with
    | zero =>
      simp only [sub_mul, add_mul, pow_two, mul_assoc, map_sub, map_add,
        coeff_ofNat_mul, coeff_succ_X_mul, coeff_zero_X_mul, coeff_derivative,
        A, coeff_mk, coeff_C, Nat.succ_ne_zero, ite_false]
      norm_num [mathar_a, Finset.sum_range_succ, Nat.choose]
    | succ n =>
      have hn : 2 ≤ n + 3 := by omega
      have h : 2 * (n + 3 : ℚ) * (mathar_a (n + 3) : ℚ) +
          (20 - 31 * (n + 3 : ℚ)) * (mathar_a (n + 2) : ℚ) +
          90 * (1 - 2 * (n + 3 : ℚ)) * (mathar_a (n + 1) : ℚ) = 0 := by
        exact_mod_cast mathar_recurrence (n + 3) hn
      simp only [sub_mul, add_mul, pow_two, mul_assoc, map_sub, map_add,
        coeff_succ_X_mul, coeff_ofNat_mul, coeff_derivative, A, coeff_mk,
        coeff_C, Nat.succ_ne_zero, ite_false]
      simp only [Nat.add_assoc] at h ⊢
      push_cast
      linear_combination h

private theorem derivative_eq_zero_const (p : PowerSeries ℚ) (hp : derivative p = 0) :
    p = C (constantCoeff p) := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n =>
    have h := congrArg (coeff n) hp
    simp only [coeff_derivative, map_zero] at h
    have hn : (n : ℚ) + 1 ≠ 0 := by positivity
    simp [(mul_eq_zero.mp h).resolve_right hn]

private theorem generating_function :
    ∃ c : PowerSeries ℚ, constantCoeff c = 1 ∧ c ^ 2 * (1 - 20 * X) = 1 ∧
      (4 + 18 * X) * A = 7 * c - 3 := by
  let c : PowerSeries ℚ := C (1 / 7) * ((4 + 18 * X) * A + 3)
  have hc : constantCoeff c = 1 := by
    norm_num [c, A, constantCoeff_mk, mathar_a, Finset.sum_range_succ, map_ofNat]
  have hlin : (1 - 20 * X) * derivative c - 10 * c = 0 := by
    have h4 : derivative (4 : PowerSeries ℚ) = 0 := Derivation.map_natCast _ 4
    have h18 : derivative (18 : PowerSeries ℚ) = 0 := Derivation.map_natCast _ 18
    have h3 : derivative (3 : PowerSeries ℚ) = 0 := Derivation.map_natCast _ 3
    simp only [c, Derivation.leibniz, map_add, derivative_C, derivative_X,
      h4, h18, h3, smul_eq_mul, mul_zero, zero_add, add_zero]
    have h := first_order_equation
    rw [map_ofNat C 15] at h
    linear_combination 2 * C (1 / 7) * h
  have hder : derivative (c ^ 2 * (1 - 20 * X)) = 0 := by
    have h20 : derivative (20 : PowerSeries ℚ) = 0 := Derivation.map_natCast _ 20
    simp only [Derivation.leibniz, derivative_pow, map_sub, derivative_X,
      h20, Derivation.map_one_eq_zero, smul_eq_mul, mul_zero, add_zero]
    linear_combination 2 * c * hlin
  refine ⟨c, hc, ?_, ?_⟩
  · rw [derivative_eq_zero_const _ hder]
    simp [hc]
  · have hseven : (7 : PowerSeries ℚ) * C (1 / 7) = 1 := by
      rw [← map_ofNat C 7, ← map_mul, show (7 : ℚ) * (1 / 7) = 1 by norm_num, map_one]
    change (4 + 18 * X) * A = 7 * (C (1 / 7) * ((4 + 18 * X) * A + 3)) - 3
    rw [← mul_assoc, hseven, one_mul, add_sub_cancel_right]

private theorem second_order_equation :
    (2 - 31 * X - 180 * X ^ 2) * (derivative (R := ℚ))^[2] A -
        (42 + 630 * X) * derivative A - 270 * A = 0 := by
  have dnum (n : ℕ) [Nat.AtLeastTwo n] : derivative (ofNat(n) : PowerSeries ℚ) = 0 :=
    Derivation.map_natCast _ n
  have h := congrArg (derivative (R := ℚ)) first_order_equation
  simp only [map_sub, map_add, Derivation.leibniz, derivative_X, derivative_pow,
    dnum, derivative_C, smul_eq_mul, mul_one, mul_zero, zero_add, add_zero] at h
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  linear_combination h

theorem wishpool_solution : wishpool_target_prop :=
  ⟨generating_function, mathar_recurrence, second_order_equation⟩

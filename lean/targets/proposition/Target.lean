import Mathlib

open PowerSeries

-- note.tex, eq. (definition): A386829,
-- a_n = sum_{k=0}^{n} 3^k 2^{n-k} binom(2n+1,k) binom(2n-k,n-k)  (n ≥ 0).
-- (ℕ subtraction is exact here since k ≤ n.)
def mathar_a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    (3 : ℤ) ^ k * 2 ^ (n - k) * ((2 * n + 1).choose k : ℤ) * ((2 * n - k).choose (n - k) : ℤ)

def wishpool_target_prop : Prop :=
  let A : PowerSeries ℚ := PowerSeries.mk (fun n => (mathar_a n : ℚ))
  -- (gf): A = (7 C - 3)/(4 + 18 z), C = (1-20z)^{-1/2} the series with coefficient 1 at z^0
  (∃ C : PowerSeries ℚ, constantCoeff C = 1 ∧ C ^ 2 * (1 - 20 * X) = 1 ∧
      (4 + 18 * X) * A = 7 * C - 3) ∧
  -- (recurrence) for every n ≥ 2
  (∀ n : ℕ, 2 ≤ n →
      2 * (n : ℤ) * mathar_a n + (20 - 31 * (n : ℤ)) * mathar_a (n - 1)
        + 90 * (1 - 2 * (n : ℤ)) * mathar_a (n - 2) = 0) ∧
  -- (ode)
  ((2 - 31 * X - 180 * X ^ 2) * (PowerSeries.derivative (R := ℚ))^[2] A
      - (42 + 630 * X) * PowerSeries.derivative (R := ℚ) A - 270 * A = 0)

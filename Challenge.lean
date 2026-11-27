module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.NumberTheory.Divisors

/-!
# A finite reduction for the fixed points of A093811

The reduction below explicitly assumes two finite inequalities. All quantified
conclusions are about the ordinary decimal digit product and positive divisors.
The full research note supplies two computer-assisted proofs, while this Lean
statement records exactly which part of the first proof is kernel-checked.
-/

@[expose] public section
namespace A397257

/-- Product of the ordinary decimal digits. The fixed-point theorem uses positive inputs. -/
def digitProduct (n : ℕ) : ℕ := (Nat.digits 10 n).prod

/-- Sum of the digit products over all positive divisors. -/
def divisorSum (n : ℕ) : ℕ := ∑ d ∈ n.divisors, digitProduct d

/-- Sum of the decimal digit products over a finite set. -/
def mass (s : Finset ℕ) : ℕ := ∑ q ∈ s, digitProduct q

/-- All distinct positive floor quotients of n by a positive integer at most n. -/
def quotients (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).image (n / ·)

/-- Digit-product sum for this larger set containing every positive divisor. -/
def quotientSum (n : ℕ) : ℕ := mass (quotients n)

/-- The last exceptional value in the sharp inequality. -/
theorem last_excess_value : divisorSum 798 = 933 := by sorry

/-- If the divisor sum is strictly smaller from 799 to a billion (exclusive)
and the floor-quotient sum is strictly smaller throughout the next decade,
the five fixed points and strict inequality hold on all positive integers. -/
theorem classify_of_finite_checks
    (small : ∀ n : ℕ, 798 < n → n < 10^9 → divisorSum n < n)
    (decade : ∀ n : ℕ, 10^9 ≤ n → n < 10^10 → quotientSum n < n) :
    (∀ n : ℕ, 0 < n → (divisorSum n = n ↔ n ∈ [1,14,27,156,196])) ∧
    (∀ n : ℕ, 798 < n → divisorSum n < n) := by sorry

end A397257

module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.NumberTheory.Divisors

/-!
# The five positive fixed points of the divisor digit-product sum

OEIS A397257 asks for the positive fixed points of A093811. M. F. Hasler also
conjectured the strict inequality above 798. The value at 798 makes this sharp.
-/

@[expose] public section
namespace A397257

/-- Product of the ordinary decimal digits. The fixed-point theorem uses positive inputs. -/
def digitProduct (n : ℕ) : ℕ := (Nat.digits 10 n).prod

/-- Sum of the digit products over all positive divisors. -/
def divisorSum (n : ℕ) : ℕ := ∑ d ∈ n.divisors, digitProduct d

/-- The positive integers fixed by the divisor digit-product sum. -/
theorem fixed_points (n : ℕ) (hn : 0 < n) :
    divisorSum n = n ↔ n ∈ [1,14,27,156,196] := by sorry

/-- All integers larger than 798 have a strictly smaller sum. -/
theorem strict_after_798 (n : ℕ) (hn : 798 < n) : divisorSum n < n := by sorry

/-- The last exceptional value in the sharp inequality. -/
theorem last_excess_value : divisorSum 798 = 933 := by sorry

end A397257

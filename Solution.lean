module

public import FiniteReduction
public import Certificate.Coverage

/-! The exact positive fixed points and the sharp cutoff for strict inequality. -/
@[expose] public section
namespace A397257

private theorem classification :
    (∀ n : ℕ, 0 < n → (divisorSum n = n ↔ n ∈ [1,14,27,156,196])) ∧
    (∀ n : ℕ, 798 < n → divisorSum n < n) :=
  classify_of_finite_checks
    (fun n lo hi => Certificate.divisors n lo hi)
    (fun n lo hi => Certificate.quotients n lo hi)

theorem fixed_points (n : ℕ) (hn : 0 < n) :
    divisorSum n = n ↔ n ∈ [1,14,27,156,196] := classification.1 n hn

theorem strict_after_798 (n : ℕ) (hn : 798 < n) :
    divisorSum n < n := classification.2 n hn

end A397257

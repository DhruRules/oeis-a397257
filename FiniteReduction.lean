module

public import QuotientBounds

/-! A kernel-checked reduction of the two OEIS conclusions to bounded tests. -/

@[expose] public section
namespace A397257

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fixedBelow799 :
    ∀ n : Fin 799, 0 < n.val → (divisorSum n = n.val ↔ n.val ∈ [1,14,27,156,196]) := by
  decide +kernel

theorem last_excess_value : divisorSum 798 = 933 := by decide +kernel

/-- The remaining tests are fully bounded. The second uses distinct floor
quotients, while the first uses the original divisor sum. -/
theorem classify_of_finite_checks
    (small : ∀ n : ℕ, 798 < n → n < 10^9 → divisorSum n < n)
    (decade : ∀ n : ℕ, 10^9 ≤ n → n < 10^10 → quotientSum n < n) :
    (∀ n : ℕ, 0 < n → (divisorSum n = n ↔ n ∈ [1,14,27,156,196])) ∧
    (∀ n : ℕ, 798 < n → divisorSum n < n) := by
  have strict (n : ℕ) (hn : 798 < n) : divisorSum n < n := by
    by_cases h : n < 10^9
    · exact small n hn h
    · exact (divisorSum_le n).trans_lt (all_large_of_decade decade n (by omega))
  refine ⟨?_, strict⟩
  intro n hn
  by_cases h : n < 799
  · exact fixedBelow799 ⟨n,h⟩ hn
  · have lt := strict n (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

end A397257

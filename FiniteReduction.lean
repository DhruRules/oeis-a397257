module

public import QuotientBounds

/-! A kernel-checked reduction of the two OEIS conclusions to bounded tests. -/

@[expose] public section
namespace A397257

private def FixedAt (n : ℕ) : Prop :=
  0 < n → (divisorSum n = n ↔ n ∈ [1,14,27,156,196])

private instance (n : ℕ) : Decidable (FixedAt n) := inferInstanceAs (Decidable (_ → (_ ↔ _)))

private def FixedOn (first stop : ℕ) : Prop := ∀ n, first ≤ n → n < stop → FixedAt n

private theorem appendFixed {a b c : ℕ} (p : FixedOn a b) (q : FixedOn b c) : FixedOn a c := by
  intro n lo hi
  by_cases h : n < b
  · exact p n lo h
  · exact q n (by omega) hi

private theorem fixedBlock (a len : ℕ) (ok : ∀ i : Fin len, FixedAt (a+i.val)) :
    FixedOn a (a+len) := by
  intro n lo hi
  have h := ok ⟨n-a,by omega⟩
  simpa only [show a+(n-a)=n by omega] using h

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem fixed0 : FixedOn 0 32 := fixedBlock 0 32 (by decide +kernel)
private theorem fixed32 : FixedOn 32 64 := fixedBlock 32 32 (by decide +kernel)
private theorem fixed64 : FixedOn 64 96 := fixedBlock 64 32 (by decide +kernel)
private theorem fixed96 : FixedOn 96 128 := fixedBlock 96 32 (by decide +kernel)
private theorem fixed128 : FixedOn 128 160 := fixedBlock 128 32 (by decide +kernel)
private theorem fixed160 : FixedOn 160 192 := fixedBlock 160 32 (by decide +kernel)
private theorem fixed192 : FixedOn 192 224 := fixedBlock 192 32 (by decide +kernel)
private theorem fixed224 : FixedOn 224 256 := fixedBlock 224 32 (by decide +kernel)
private theorem fixed256 : FixedOn 256 288 := fixedBlock 256 32 (by decide +kernel)
private theorem fixed288 : FixedOn 288 320 := fixedBlock 288 32 (by decide +kernel)
private theorem fixed320 : FixedOn 320 352 := fixedBlock 320 32 (by decide +kernel)
private theorem fixed352 : FixedOn 352 384 := fixedBlock 352 32 (by decide +kernel)
private theorem fixed384 : FixedOn 384 416 := fixedBlock 384 32 (by decide +kernel)
private theorem fixed416 : FixedOn 416 448 := fixedBlock 416 32 (by decide +kernel)
private theorem fixed448 : FixedOn 448 480 := fixedBlock 448 32 (by decide +kernel)
private theorem fixed480 : FixedOn 480 512 := fixedBlock 480 32 (by decide +kernel)
private theorem fixed512 : FixedOn 512 544 := fixedBlock 512 32 (by decide +kernel)
private theorem fixed544 : FixedOn 544 576 := fixedBlock 544 32 (by decide +kernel)
private theorem fixed576 : FixedOn 576 608 := fixedBlock 576 32 (by decide +kernel)
private theorem fixed608 : FixedOn 608 640 := fixedBlock 608 32 (by decide +kernel)
private theorem fixed640 : FixedOn 640 672 := fixedBlock 640 32 (by decide +kernel)
private theorem fixed672 : FixedOn 672 704 := fixedBlock 672 32 (by decide +kernel)
private theorem fixed704 : FixedOn 704 736 := fixedBlock 704 32 (by decide +kernel)
private theorem fixed736 : FixedOn 736 768 := fixedBlock 736 32 (by decide +kernel)
private theorem fixed768 : FixedOn 768 799 := fixedBlock 768 31 (by decide +kernel)

private theorem fixedBelow799 : FixedOn 0 799 :=
  (appendFixed (appendFixed (appendFixed (appendFixed fixed0 (appendFixed fixed32 fixed64)) (appendFixed fixed96 (appendFixed fixed128 fixed160))) (appendFixed (appendFixed fixed192 (appendFixed fixed224 fixed256)) (appendFixed fixed288 (appendFixed fixed320 fixed352)))) (appendFixed (appendFixed (appendFixed fixed384 (appendFixed fixed416 fixed448)) (appendFixed fixed480 (appendFixed fixed512 fixed544))) (appendFixed (appendFixed fixed576 (appendFixed fixed608 fixed640)) (appendFixed (appendFixed fixed672 fixed704) (appendFixed fixed736 fixed768)))))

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
  · exact fixedBelow799 n (Nat.zero_le n) h hn
  · have lt := strict n (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

end A397257

module

public import QuotientBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Small integer operations for the finite interval certificate. The fuel only
selects how many fast steps to take; the fallback is a proved upper bound. -/

@[expose] public section
namespace A397257

theorem digit_step {n : ℕ} (hn : 0<n) :
    digitProduct n = n%10 * digitProduct (n/10) := by
  unfold digitProduct
  rw [Nat.digits_eq_cons_digits_div (by decide : 1<10) hn.ne', List.prod_cons]

private theorem digit_small {n : ℕ} (h : n<10) : digitProduct n = max 1 n := by
  have tab : ∀ i : Fin 10, digitProduct i = max 1 i.val := by decide +kernel
  exact tab ⟨n,h⟩

def pFast : ℕ → ℕ → ℕ
  | 0, n => digitProduct n
  | k+1, n =>
    if n<10 then max 1 n else
      let q := n/10
      let z := (n%10)*(q%10)
      if z=0 then 0 else z*(if q/10=0 then 1 else pFast k (q/10))

theorem pFast_eq (k n : ℕ) : pFast k n = digitProduct n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    by_cases h : n<10
    · simp [pFast, h, digit_small h]
    · have hpos : 0<n := by omega
      have hq : 0<n/10 := by omega
      rw [pFast, if_neg h, digit_step hpos, digit_step hq]
      simp only [ih, ← Nat.mul_assoc]
      by_cases z : n%10*(n/10%10)=0
      · simp [z]
      · simp only [z, if_false]
        split
        · rename_i hh
          rw [hh]
          rfl
        · rfl

theorem digit_le (n : ℕ) : digitProduct n ≤ max 1 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases sm : n<10
    · exact (digit_small sm).le
    · have qpos : 0<n/10 := by omega
      have hq := ih (n/10) (by omega)
      rw [max_eq_right qpos] at hq
      rw [digit_step (by omega : 0<n), max_eq_right (by omega)]
      have m : n%10 ≤ 10 := by omega
      calc
        n%10 * digitProduct (n/10) ≤ 10 * (n/10) := Nat.mul_le_mul m hq
        _ ≤ n := by omega

def tri (r : ℕ) := r*(r+1)/2

private theorem partial_children {q r : ℕ} (hq : 0<q) (hr : r<10) :
    initialSum (10*q+r) = initialSum (10*q-1) + tri r * digitProduct q := by
  induction r with
  | zero =>
    have h := initialSum_succ (10*q-1)
    rw [show 10*q-1+1 = 10*q by omega] at h
    have pd : digitProduct (10*q) = 0 := by simpa using append_digit (p := q) (j := 0) hq (by decide)
    simpa [tri, pd] using h
  | succ r ih =>
    have tab : ∀ s : Fin 10, tri (s.val+1) = tri s.val+(s.val+1) := by decide +kernel
    have ht : tri (r+1) = tri r + (r+1) := tab ⟨r,by omega⟩
    rw [show 10*q+(r+1) = (10*q+r)+1 by omega, initialSum_succ, ih (by omega),
      show 10*q+r+1=10*q+(r+1) by omega, append_digit hq hr, ht, Nat.add_mul, Nat.add_assoc]
    simp [Nat.add_mul]

def sFast : ℕ → ℕ → ℕ
  | 0, n => initialSum n
  | k+1, n =>
    if n<10 then tri n else
      45*(1+sFast k (n/10-1)) + tri (n%10)*pFast 5 (n/10)

theorem sFast_eq (k n : ℕ) : sFast k n = initialSum n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    by_cases h : n<10
    · have tab : ∀ i : Fin 10, tri i = initialSum i := by decide +kernel
      simpa only [sFast, if_pos h] using tab ⟨n,h⟩
    · have hp : 0<n/10 := by omega
      have b := partial_children hp (Nat.mod_lt n (by decide : 0<10))
      rw [show 10*(n/10)+n%10=n by omega,
        show 10*(n/10)-1=10*(n/10-1)+9 by omega, initialSum_children] at b
      simpa [sFast, h, ih, pFast_eq] using b.symm

/-- Upper bound for every digit product on the closed interval [l,h]. -/
def digitMax : ℕ → ℕ → ℕ → ℕ
  | 0, _, h => max 1 h
  | fuel+1, l, h =>
    if h<10 then max 1 h else
      if l/10=h/10 then pFast 5 h else
        max (pFast 5 h) (9*digitMax fuel (l/10) (h/10-1))

theorem digitMax_spec (fuel : ℕ) {l h n : ℕ} (lo : l≤n) (hi : n≤h) :
    digitProduct n ≤ digitMax fuel l h := by
  induction fuel generalizing l h n with
  | zero => exact (digit_le n).trans (max_le_max_left 1 hi)
  | succ f ih =>
    rw [digitMax]
    by_cases sm : h<10
    · simpa [sm] using (digit_le n).trans (max_le_max_left 1 hi)
    · rw [if_neg sm, pFast_eq]
      by_cases same : n/10=h/10
      · have np : 0<n := by omega
        have d : digitProduct n ≤ digitProduct h := by
          rw [digit_step np, digit_step (by omega : 0<h), same]
          exact Nat.mul_le_mul_right _ (by omega)
        split
        · exact d
        · exact d.trans (Nat.le_max_left ..)
      · rw [if_neg (by omega : l/10≠h/10)]
        apply le_trans _ (Nat.le_max_right ..)
        have recBound := ih (l := l/10) (h := h/10-1) (n := n/10) (by omega) (by omega)
        by_cases z : n=0
        · subst n
          have one : digitProduct 0 = 1 := by decide
          rw [Nat.zero_div, one] at recBound
          rw [one]
          omega
        · rw [digit_step (Nat.pos_of_ne_zero z)]
          exact Nat.mul_le_mul (by omega) recBound

end A397257

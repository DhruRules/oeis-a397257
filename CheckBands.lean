module

public import IntervalCheck
public import DigitTable

/-! Reflection for finite unions of adjacent intervals; endpoints are exclusive. -/
@[expose] public section
namespace A397257

def Good (d : Bool) (first stop : ℕ) : Prop :=
  ∀ n, first ≤ n → n < stop → mass (targetSet d n) < n

theorem Good.append {d : Bool} {a b c : ℕ} (left : Good d a b) (right : Good d b c) :
    Good d a c := by
  intro n lo hi
  by_cases h : n < b
  · exact left n lo h
  · exact right n (by omega) hi

def tableHead (d : Bool) (l u : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 =>
    let low := if d then (l-1)/(m+1)+1 else l/(m+1)
    let high := u/(m+1)
    tableHead d l u m + (if high<low then 0 else fastMax 10 low high)

theorem tableHead_eq (d : Bool) (l u k : ℕ) : tableHead d l u k = headUpper d l u k := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [tableHead,headUpper,headTerm,fastMax_eq,ih]

/-- One upper bound can serve many intervals with different endpoints. -/
structure TailWitness where
  top : ℕ
  cut : ℕ
  bound : ℕ
  valid : ∀ n, n ≤ top → tailMass n cut ≤ bound

def certifyTail (u k b : ℕ) (ok : tailUpper 10 u k ≤ b) : TailWitness :=
  ⟨u,k,b,fun _ h => (tailUpper_spec 10 h k).trans ok⟩

def checkBands (d : Bool) : ℕ → List (ℕ × TailWitness) → ℕ → Bool
  | first, [], stop => first == stop
  | first, (next, w) :: rest, stop =>
    decide (0 < first ∧ first < next ∧ next-1 ≤ w.top ∧
      tableHead d first (next-1) w.cut + w.bound < first) &&
        checkBands d next rest stop

theorem checkBands_sound (d : Bool) (first : ℕ) (bands : List (ℕ × TailWitness)) (stop : ℕ)
    (ok : checkBands d first bands stop = true) : Good d first stop := by
  induction bands generalizing first with
  | nil =>
    simp [checkBands] at ok
    intro n lo hi
    omega
  | cons b bs ih =>
    rcases b with ⟨next,w⟩
    simp only [checkBands, Bool.and_eq_true, decide_eq_true_eq] at ok
    apply Good.append (b := next) ?_ (ih _ ok.2)
    intro n lo hi
    have hu : n ≤ next-1 := by omega
    have total := interval_with_tail d w.cut ok.1.1 lo hu (w.valid n (hu.trans ok.1.2.2.1))
    rw [← tableHead_eq] at total
    exact lt_of_lt_of_le (total.trans_lt ok.1.2.2.2) lo

end A397257

module

public import QuotientTail
public import DecimalEvaluation
import Mathlib.Algebra.BigOperators.Intervals

/-! Sound interval tests for the divisor sum and the larger floor-quotient sum. -/
@[expose] public section
namespace A397257

def errorEval (t K : ℕ) : ℕ :=
  let c := t/(K+1)
  45 + 9*(sFast 10 (min c t.sqrt) + sFast 10 (min c (t/2).sqrt) +
    sFast 10 (min c (t/3).sqrt) + sFast 10 (min c (t/4).sqrt))

theorem errorEval_eq (t K : ℕ) : errorEval t K = tailError t K := by
  simp [errorEval,tailError,sFast_eq]

theorem error_mono {t u : ℕ} (h : t ≤ u) (K : ℕ) : tailError t K ≤ tailError u K := by
  have one (j : ℕ) :
      initialSum (min (t/(K+1)) (t/j).sqrt) ≤ initialSum (min (u/(K+1)) (u/j).sqrt) :=
    initialSum_mono (min_le_min (Nat.div_le_div_right h) (Nat.sqrt_le_sqrt (Nat.div_le_div_right h)))
  have a := one 1
  have b := one 2
  have c := one 3
  have d := one 4
  unfold tailError
  omega

def tailUpper : ℕ → ℕ → ℕ → ℕ
  | 0, u, K => sFast 10 (u/(K+1))
  | f+1, u, K =>
    let naive := sFast 10 (u/(K+1))
    if u≤K*K ∨ u<50 then naive else
      min naive (9*tailUpper f (u/10) K + errorEval (u/10) K)

theorem tailUpper_spec (fuel : ℕ) {n u : ℕ} (h : n≤u) (K : ℕ) :
    tailMass n K ≤ tailUpper fuel u K := by
  induction fuel generalizing n u with
  | zero =>
    simpa [tailUpper,sFast_eq] using
      (tail_naive n K).trans (initialSum_mono (Nat.div_le_div_right h))
  | succ f ih =>
    have naive : tailMass n K ≤ initialSum (u/(K+1)) :=
      (tail_naive n K).trans (initialSum_mono (Nat.div_le_div_right h))
    rw [tailUpper, sFast_eq]
    split
    · exact naive
    · apply le_min naive
      have child := tail_children (n/10) K (Nat.mod_lt n (by decide : 0<10))
      rw [Nat.add_comm (10*(n/10)), Nat.mod_add_div] at child
      rw [errorEval_eq]
      exact child.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (ih (Nat.div_le_div_right h)))
        (error_mono (Nat.div_le_div_right h) K))

/-- If checking the divisor sum, a possible complement must multiply the
index to an integer in [l,u]. The floor-quotient check uses the full range. -/
def headTerm (divisorsOnly : Bool) (l u m : ℕ) : ℕ :=
  let lo := if divisorsOnly then (l-1)/m+1 else l/m
  let hi := u/m
  if hi<lo then 0 else digitMax 10 lo hi

def headUpper (divisorsOnly : Bool) (l u : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => headUpper divisorsOnly l u i + headTerm divisorsOnly l u (i+1)

theorem headUpper_eq (d : Bool) (l u K : ℕ) :
    headUpper d l u K = ∑ m ∈ Finset.Icc 1 K, headTerm d l u m := by
  induction K with
  | zero => simp [headUpper]
  | succ K ih => rw [headUpper, ih, Finset.sum_Icc_succ_top (by omega : 1≤K+1)]

private theorem term_spec {d : Bool} {l n u m : ℕ} (hl : 0<l) (hn : l≤n) (hu : n≤u)
    (hm : 0<m) (hd : d = true → m ∣ n) :
    digitProduct (n/m) ≤ headTerm d l u m := by
  have high : n/m ≤ u/m := Nat.div_le_div_right hu
  have low : (if d then (l-1)/m+1 else l/m) ≤ n/m := by
    cases d with
    | false => exact Nat.div_le_div_right hn
    | true =>
      have div := Nat.div_mul_cancel (hd rfl)
      exact (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
  unfold headTerm
  rw [if_neg (by omega)]
  exact digitMax_spec _ low high

def targetSet (divisorsOnly : Bool) (n : ℕ) : Finset ℕ :=
  if divisorsOnly then n.divisors else quotients n

theorem interval_with_tail {l n u b : ℕ} (d : Bool) (K : ℕ) (hl : 0<l) (hn : l≤n)
    (hu : n≤u) (bound : tailMass n K ≤ b) : mass (targetSet d n) ≤ headUpper d l u K + b := by
  let idx := (Finset.Icc 1 K).filter (fun m => d = true → m ∣ n)
  have rep {v : ℕ} (hv : v ∈ targetSet d n) :
      ∃ m, 0<m ∧ m≤n ∧ n/m=v ∧ (d = true → m ∣ n) := by
    cases d with
    | false =>
      obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hv
      exact ⟨m,(Finset.mem_Icc.mp hm).1,(Finset.mem_Icc.mp hm).2,rfl,by simp⟩
    | true =>
      obtain ⟨hvn,nn⟩ := Nat.mem_divisors.mp hv
      have hp := Nat.pos_of_dvd_of_pos hvn (Nat.pos_of_ne_zero nn)
      exact ⟨n/v,Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero nn) hvn) hp,
        Nat.div_le_self _ _, Nat.div_div_self hvn nn,fun _ => Nat.div_dvd_of_dvd hvn⟩
  have cover : targetSet d n ⊆ idx.image (n / ·) ∪ tailSet n K := by
    intro v hv
    obtain ⟨m,hm,hmt,rfl,hd⟩ := rep hv
    by_cases h : m≤K
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm,h⟩,hd⟩,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m,
        Finset.mem_Icc.mpr ⟨by omega,hmt⟩,rfl⟩)
  have head : mass (idx.image (n / ·)) ≤ headUpper d l u K := by
    rw [headUpper_eq]
    apply (mass_image _ _).trans
    apply (Finset.sum_le_sum (g := headTerm d l u) ?_).trans
    · exact Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
    · intro m hm
      obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hm
      exact term_spec hl hn hu (Finset.mem_Icc.mp hm).1 hd
  exact (mass_mono cover).trans ((mass_union _ _).trans (Nat.add_le_add head bound))

theorem interval_spec {l n u : ℕ} (d : Bool) (K : ℕ) (hl : 0<l) (hn : l≤n) (hu : n≤u) :
    mass (targetSet d n) ≤ headUpper d l u K + tailUpper 10 u K :=
  interval_with_tail d K hl hn hu (tailUpper_spec 10 hu K)

end A397257

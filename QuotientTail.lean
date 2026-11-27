module

public import QuotientBounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An upper bound for the complementary indices exceeding K. -/

@[expose] public section
namespace A397257

def tailSet (n K : ℕ) : Finset ℕ := (Finset.Icc (K+1) n).image (n / ·)

def tailMass (n K : ℕ) : ℕ := mass (tailSet n K)

theorem tail_range {n K q : ℕ} (hq : q ∈ tailSet n K) :
    0 < q ∧ q ≤ n/(K+1) := by
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hm
  exact ⟨Nat.div_pos hu (by omega), Nat.div_le_div_left hl (by omega)⟩

theorem tail_naive (n K : ℕ) : tailMass n K ≤ initialSum (n/(K+1)) :=
  mass_mono (fun _ hq => Finset.mem_Icc.mpr (tail_range hq))

private theorem mass_cover (s : Finset ℕ) (f : ℕ → Finset ℕ) :
    mass (s.biUnion f) ≤ ∑ q ∈ s, mass (f q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (mass_union _ _).trans (Nat.add_le_add_left ih _)

private def indices (t q : ℕ) := Finset.Icc (t/(q+1)+1) (t/q)
private def fiber (t r q : ℕ) := (indices t q).image (fun m => (10*t+r)/m)

private theorem mem_indices {t q m : ℕ} (hq : 0 < q) (hm : 0 < m) :
    m ∈ indices t q ↔ t/m=q := by
  constructor
  · intro h
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp h
    have a := (Nat.le_div_iff_mul_le hq).mp hi
    have b := (Nat.div_lt_iff_lt_mul (by omega : 0<q+1)).mp (show t/(q+1)<m by omega)
    exact Nat.div_eq_of_lt_le (by simpa [Nat.mul_comm] using a)
      (by simpa [Nat.mul_comm] using b)
  · intro h
    have a := Nat.div_mul_le_self t m
    have b := Nat.lt_mul_div_succ t hm
    rw [h] at a b
    apply Finset.mem_Icc.mpr
    refine ⟨(Nat.div_lt_iff_lt_mul (by omega : 0<q+1)).mpr b,
      (Nat.le_div_iff_mul_le hq).mpr ?_⟩
    simpa [Nat.mul_comm] using a

private theorem parent_quot (t m : ℕ) {r : ℕ} (hr : r < 10) :
    (10*t+r)/m/10=t/m := by
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm m 10, ← Nat.div_div_eq_div_mul]
  congr 1
  omega

private theorem fiber_suffixes {t r q : ℕ} (hr : r < 10) (hq : 0<q) :
    fiber t r q ⊆ (Finset.range 10).image (10*q+·) := by
  intro v hv
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hv
  have hpos : 0<m := (Nat.succ_pos _).trans_le (Finset.mem_Icc.mp hm).1
  have hp := (mem_indices hq hpos).mp hm
  have hv := (parent_quot t m hr).trans hp
  refine Finset.mem_image.mpr ⟨(10*t+r)/m%10, Finset.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
  omega

private theorem fiber_total {t r q : ℕ} (hr : r < 10) (hq : 0<q) :
    mass (fiber t r q) ≤ 45*digitProduct q := by
  apply (mass_mono (fiber_suffixes hr hq)).trans
  apply (mass_image _ _).trans
  have h : ∑ i ∈ Finset.range 10, digitProduct (10*q+i) =
      ∑ i ∈ Finset.range 10, i*digitProduct q :=
    Finset.sum_congr rfl (fun i hi => append_digit hq (Finset.mem_range.mp hi))
  rw [h, ← Finset.sum_mul]
  rfl

private theorem fiber_by_count {t r q : ℕ} (hr : r < 10) (hq : 0<q) :
    mass (fiber t r q) ≤ (t/q-t/(q+1))*(9*digitProduct q) := by
  apply (mass_image _ _).trans
  apply (Finset.sum_le_sum (g := fun _ => 9*digitProduct q) ?_).trans
  · simp [indices, Nat.add_sub_add_right]
  · intro m hm
    have hpos : 0<m := (Nat.succ_pos _).trans_le (Finset.mem_Icc.mp hm).1
    have hparent := (mem_indices hq hpos).mp hm
    have hmt : m≤t := (Finset.mem_Icc.mp hm).2.trans (Nat.div_le_self _ _)
    simpa [hparent] using floor_append_le hr (m := m) hpos hmt

private theorem threshold {t q j : ℕ} (hq : 0 < q) (hj : 0 < j)
    (hc : j+1 ≤ t/q-t/(q+1)) : q ≤ (t/j).sqrt := by
  let b := t/(q+1)
  have ba : b+j+1 ≤ t/q := by dsimp [b]; omega
  have low := (Nat.le_div_iff_mul_le hq).mp ba
  have upper : t < (q+1)*(b+1) := Nat.lt_mul_div_succ t (by omega)
  have jq : j*q ≤ b := by nlinarith
  have bq : b*q ≤ t := by
    calc
      b*q ≤ b*(q+1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ t := Nat.div_mul_le_self _ _
  apply Nat.le_sqrt.mpr
  apply (Nat.le_div_iff_mul_le hj).mpr
  calc
    q*q*j = (j*q)*q := by ring
    _ ≤ b*q := Nat.mul_le_mul_right _ jq
    _ ≤ t := bq

private def cut (x q : ℕ) := if q ≤ x then digitProduct q else 0

private theorem fiber_estimate {t r q : ℕ} (hr : r<10) (hq : 0<q) :
    mass (fiber t r q) ≤ 9*(digitProduct q + cut (t/1).sqrt q +
      cut (t/2).sqrt q + cut (t/3).sqrt q + cut (t/4).sqrt q) := by
  let c := t/q-t/(q+1)
  have a (j : ℕ) (hj : 0<j) : j+1 ≤ c → q ≤ (t/j).sqrt := threshold hq hj
  have a1 := a 1 (by decide)
  have a2 := a 2 (by decide)
  have a3 := a 3 (by decide)
  have a4 := a 4 (by decide)
  have lo : mass (fiber t r q) ≤ c*(9*digitProduct q) := fiber_by_count hr hq
  have hi := fiber_total (t := t) hr hq
  have mult (v : ℕ) (h : c≤v) : mass (fiber t r q) ≤ v*(9*digitProduct q) :=
    lo.trans (Nat.mul_le_mul_right _ h)
  unfold cut
  split_ifs <;> first
    | omega
    | exact (mult 1 (by omega)).trans (by omega)
    | exact (mult 2 (by omega)).trans (by omega)
    | exact (mult 3 (by omega)).trans (by omega)
    | exact (mult 4 (by omega)).trans (by omega)

private theorem cut_sum_le (t K x : ℕ) :
    ∑ q ∈ tailSet t K, cut x q ≤ initialSum (min (t/(K+1)) x) := by
  rw [show (∑ q ∈ tailSet t K, cut x q) =
      mass ((tailSet t K).filter (· ≤ x)) by simp [cut, mass, Finset.sum_filter]]
  apply mass_mono
  intro q hq
  obtain ⟨ht,hx⟩ := Finset.mem_filter.mp hq
  obtain ⟨hp,hb⟩ := tail_range ht
  exact Finset.mem_Icc.mpr ⟨hp,le_min hb hx⟩

def tailError (t K : ℕ) := 45 + 9*(
  initialSum (min (t/(K+1)) (t/1).sqrt) +
  initialSum (min (t/(K+1)) (t/2).sqrt) +
  initialSum (min (t/(K+1)) (t/3).sqrt) +
  initialSum (min (t/(K+1)) (t/4).sqrt))

theorem tail_children (t K : ℕ) {r : ℕ} (hr : r<10) :
    tailMass (10*t+r) K ≤ 9*tailMass t K + tailError t K := by
  have sub : tailSet (10*t+r) K ⊆ Finset.Icc 1 9 ∪
      (tailSet t K).biUnion (fiber t r) := by
    intro v hv
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hm
    have hpos : 0<m := by omega
    by_cases h : m≤t
    · apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      exact ⟨t/m, Finset.mem_image.mpr ⟨m,Finset.mem_Icc.mpr ⟨hlo,h⟩,rfl⟩,
        Finset.mem_image.mpr ⟨m,(mem_indices (Nat.div_pos h hpos) hpos).mpr rfl,rfl⟩⟩
    · apply Finset.mem_union_left
      have hp := parent_quot t m hr
      rw [Nat.div_eq_of_lt (by omega : t<m)] at hp
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos hhi hpos, by omega⟩
  have b := (mass_mono sub).trans (mass_union _ _)
  have c := mass_cover (tailSet t K) (fiber t r)
  have d := Finset.sum_le_sum (s := tailSet t K)
    (fun q hq => fiber_estimate (t := t) hr (tail_range hq).1)
  rw [← Finset.mul_sum] at d
  simp only [Finset.sum_add_distrib] at d
  have z : mass (Finset.Icc 1 9) = 45 := by decide
  have c1 := cut_sum_le t K (t/1).sqrt
  have c2 := cut_sum_le t K (t/2).sqrt
  have c3 := cut_sum_le t K (t/3).sqrt
  have c4 := cut_sum_le t K (t/4).sqrt
  change mass (tailSet (10*t+r) K) ≤
    9*(∑ q ∈ tailSet t K, digitProduct q) + _
  unfold tailError
  omega

end A397257

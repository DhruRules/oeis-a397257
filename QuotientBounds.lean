module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Decimal induction for the fixed points of the divisor digit-product sum. -/

@[expose] public section
namespace A397257

def digitProduct (n : ℕ) : ℕ := (Nat.digits 10 n).prod

def divisorSum (n : ℕ) : ℕ := ∑ d ∈ n.divisors, digitProduct d

def mass (s : Finset ℕ) : ℕ := ∑ q ∈ s, digitProduct q

def quotients (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).image (n / ·)

def quotientSum (n : ℕ) : ℕ := mass (quotients n)

def initialSum (x : ℕ) : ℕ := mass (Finset.Icc 1 x)

theorem mass_mono {s t : Finset ℕ} (h : s ⊆ t) : mass s ≤ mass t :=
  Finset.sum_le_sum_of_subset h

theorem mass_union (s t : Finset ℕ) : mass (s ∪ t) ≤ mass s + mass t := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := digitProduct)
  unfold mass
  omega

theorem mass_image (s : Finset ℕ) (f : ℕ → ℕ) :
    mass (s.image f) ≤ ∑ i ∈ s, digitProduct (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | @insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases h : f a ∈ s.image f
    · rw [Finset.insert_eq_of_mem h]
      omega
    · simpa [mass, Finset.sum_insert h] using Nat.add_le_add_left ih (digitProduct (f a))

theorem divisorSum_le (n : ℕ) : divisorSum n ≤ quotientSum n := by
  apply mass_mono
  intro d hd
  obtain ⟨hd, hn⟩ := Nat.mem_divisors.mp hd
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn)
  exact Finset.mem_image.mpr ⟨n / d,
    Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hpos,
      Nat.div_le_self _ _⟩, Nat.div_div_self hd hn⟩

theorem append_digit {p j : ℕ} (hp : 0 < p) (hj : j < 10) :
    digitProduct (10*p+j) = j * digitProduct p := by
  rw [digitProduct, Nat.add_comm, Nat.digits_add 10 (by decide) j p hj (Or.inr hp.ne')]
  rfl

theorem initialSum_succ (x : ℕ) :
    initialSum (x+1) = initialSum x + digitProduct (x+1) :=
  Finset.sum_Icc_succ_top (by omega) _

theorem initialSum_mono {x y : ℕ} (h : x ≤ y) : initialSum x ≤ initialSum y :=
  mass_mono (Finset.Icc_subset_Icc_right h)

theorem initialSum_children (x : ℕ) : initialSum (10*x+9) = 45*(1+initialSum x) := by
  induction x with
  | zero => decide
  | succ x ih =>
    have hstep (k : ℕ) (hk : k < 10) :
        initialSum ((10*x+9)+k+1) =
          initialSum ((10*x+9)+k) + k*digitProduct (x+1) := by
      rw [initialSum_succ]
      congr 1
      convert append_digit (p := x+1) (Nat.succ_pos _) hk using 2
      omega
    have aux (k : ℕ) (hk : k ≤ 10) : initialSum (10*x+9+k) =
        initialSum (10*x+9) + (∑ j ∈ Finset.range k, j) * digitProduct (x+1) := by
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [show 10*x+9+(k+1) = (10*x+9+k)+1 by omega,
          hstep k (by omega), ihk (by omega), Finset.sum_range_succ, Nat.add_mul]
        omega
    have ten : (∑ j ∈ Finset.range 10, j) = 45 := by decide
    have hz := aux 10 (by decide)
    rw [ten, ih] at hz
    rw [show 10*(x+1)+9 = 10*x+9+10 by omega, hz, initialSum_succ]
    omega

theorem quotient_injective_below_sqrt (t : ℕ) :
    Set.InjOn (t / ·) (Finset.Icc 1 t.sqrt : Finset ℕ) := by
  have strict {i j : ℕ} (hi : 0 < i) (hij : i < j) (hj : j ≤ t.sqrt) :
      t / j < t / i := by
    have hjt : j*j ≤ t := Nat.le_sqrt.mp hj
    have hjp : 0 < j := by omega
    have hjq : j ≤ t/j := (Nat.le_div_iff_mul_le hjp).mpr hjt
    have hdiv := Nat.div_mul_le_self t j
    apply (Nat.le_div_iff_mul_le hi).mpr
    calc
      (t/j+1)*i ≤ (t/j)*i + t/j := by rw [Nat.add_mul]; omega
      _ = (t/j)*(i+1) := by simp [Nat.mul_add]
      _ ≤ (t/j)*j := Nat.mul_le_mul_left _ hij
      _ ≤ t := hdiv
  intro i hi j hj heq
  obtain ⟨hi1,hi2⟩ := Finset.mem_Icc.mp hi
  obtain ⟨hj1,hj2⟩ := Finset.mem_Icc.mp hj
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((strict hi1 h hj2).ne heq.symm)
  · exact h
  · exact False.elim ((strict hj1 h hi2).ne heq)

theorem floor_append_le {t j m : ℕ} (hj : j < 10) (hm : 0 < m) (hmt : m ≤ t) :
    digitProduct ((10*t+j)/m) ≤ 9 * digitProduct (t/m) := by
  let y := (10*t+j)/m
  have hquot : y/10 = t/m := by
    change (10*t+j)/m/10 = t/m
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm m 10, ← Nat.div_div_eq_div_mul]
    congr 1
    omega
  have hd : digitProduct y = y%10 * digitProduct (t/m) := by
    conv_lhs => rw [← Nat.mod_add_div y 10]
    rw [Nat.add_comm, hquot, append_digit (Nat.div_pos hmt hm) (Nat.mod_lt _ (by decide))]
  exact hd.trans_le (Nat.mul_le_mul_right _ (by omega))

theorem quotient_children {t j : ℕ} (hj : j < 10) :
    quotientSum (10*t+j) ≤ 9*quotientSum t + initialSum (10*t.sqrt+9) := by
  let a := Finset.Icc 1 t.sqrt
  let z := 10*t+j
  have sub : quotients z ⊆ a.image (z / ·) ∪ Finset.Icc 1 (10*t.sqrt+9) := by
    intro v hv
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hm1,hmz⟩ := Finset.mem_Icc.mp hm
    by_cases h : m ≤ t.sqrt
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1,h⟩,rfl⟩)
    · apply Finset.mem_union_right
      apply Finset.mem_Icc.mpr
      refine ⟨Nat.div_pos hmz hm1, ?_⟩
      have h1 := Nat.lt_succ_sqrt t
      have h2 := Nat.mul_le_mul_left (10*(t.sqrt+1)) (show t.sqrt+1 ≤ m by omega)
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hm1).mpr
      dsimp [z]
      nlinarith
  have sa : a ⊆ Finset.Icc 1 t := Finset.Icc_subset_Icc_right (Nat.sqrt_le_self _)
  have old : ∑ m ∈ a, digitProduct (t/m) ≤ quotientSum t := by
    rw [← Finset.sum_image (quotient_injective_below_sqrt t)]
    exact mass_mono (Finset.image_subset_image sa)
  have head : mass (a.image (z / ·)) ≤ 9*quotientSum t := by
    apply (mass_image _ _).trans
    calc
      ∑ m ∈ a, digitProduct (z/m) ≤ ∑ m ∈ a, 9 * digitProduct (t/m) :=
        Finset.sum_le_sum (fun m hm => floor_append_le hj (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp (sa hm)).2)
      _ = 9 * ∑ m ∈ a, digitProduct (t/m) := (Finset.mul_sum ..).symm
      _ ≤ 9*quotientSum t := Nat.mul_le_mul_left _ old
  exact (mass_mono sub).trans ((mass_union _ _).trans (Nat.add_le_add_right head _))

private def block (s : ℕ) := 45*(1+s)

private theorem block_mono {a b : ℕ} (h : a ≤ b) : block a ≤ block b := by
  unfold block
  omega

private theorem three_digits (q : ℕ) :
    initialSum (1000*q+999) = block (block (block (initialSum q))) := by
  rw [show 1000*q+999 = 10*(10*(10*q+9)+9)+9 by omega]
  simp only [initialSum_children, block]

private theorem small_square_table {q : ℕ} (hlo : 31 ≤ q) (hhi : q < 310) :
    block (block (block (block (initialSum q)))) ≤ (1000*q)^2 := by
  have step (a b : ℕ) (ha : a ≤ q) (hb : q ≤ b)
      (hc : block (block (block (block (initialSum b)))) ≤ (1000*a)^2) :
      block (block (block (block (initialSum q)))) ≤ (1000*q)^2 :=
    (block_mono (block_mono (block_mono (block_mono (initialSum_mono hb))))).trans
      (hc.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ha) _))
  by_cases h35 : q ≤ 35
  · exact step 31 35 (by omega) h35 (by decide +kernel)
  by_cases h40 : q ≤ 40
  · exact step 36 40 (by omega) h40 (by decide +kernel)
  by_cases h46 : q ≤ 46
  · exact step 41 46 (by omega) h46 (by decide +kernel)
  by_cases h53 : q ≤ 53
  · exact step 47 53 (by omega) h53 (by decide +kernel)
  by_cases h58 : q ≤ 58
  · exact step 54 58 (by omega) h58 (by decide +kernel)
  by_cases h66 : q ≤ 66
  · exact step 59 66 (by omega) h66 (by decide +kernel)
  by_cases h74 : q ≤ 74
  · exact step 67 74 (by omega) h74 (by decide +kernel)
  by_cases h83 : q ≤ 83
  · exact step 75 83 (by omega) h83 (by decide +kernel)
  by_cases h93 : q ≤ 93
  · exact step 84 93 (by omega) h93 (by decide +kernel)
  by_cases h125 : q ≤ 125
  · exact step 94 125 (by omega) h125 (by decide +kernel)
  by_cases h195 : q ≤ 195
  · exact step 126 195 (by omega) h195 (by decide +kernel)
  exact step 196 309 (by omega) (by omega) (by decide +kernel)

theorem initialSum_square (x : ℕ) (hx : 31000 ≤ x) :
    45*(1+initialSum x) ≤ x^2 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hsmall : x < 310000
    · let q := x / 1000
      have hq : 31 ≤ q := by dsimp [q]; omega
      have hq' : q < 310 := by dsimp [q]; omega
      have upper : x ≤ 1000*q+999 := by dsimp [q]; omega
      have lower : 1000*q ≤ x := by dsimp [q]; omega
      calc
        45*(1+initialSum x) ≤ block (initialSum (1000*q+999)) :=
          block_mono (initialSum_mono upper)
        _ = block (block (block (block (initialSum q)))) := by rw [three_digits]
        _ ≤ (1000*q)^2 := small_square_table hq hq'
        _ ≤ x^2 := Nat.pow_le_pow_left lower _
    · let y := x/10
      have hy : y < x := by dsimp [y]; omega
      have hy' : 31000 ≤ y := by dsimp [y]; omega
      have up : x ≤ 10*y+9 := by dsimp [y]; omega
      have lo : 10*y ≤ x := by dsimp [y]; omega
      have hrec := ih y hy hy'
      have bound := initialSum_mono up
      rw [initialSum_children] at bound
      have sq := Nat.pow_le_pow_left lo 2
      nlinarith

theorem quotient_propagates {t r : ℕ} (ht : 10^9 ≤ t) (hr : r < 10)
    (h : quotientSum t < t) : quotientSum (10*t+r) < 10*t+r := by
  have hs : 31000 ≤ t.sqrt := Nat.le_sqrt.mpr (by omega)
  have b := initialSum_square t.sqrt hs
  have s := Nat.sqrt_le' t
  have q := quotient_children (t := t) hr
  rw [initialSum_children] at q
  omega

/-- Removing the last digit reduces the entire infinite tail to one finite decade. -/
theorem all_large_of_decade
    (base : ∀ n : ℕ, 10^9 ≤ n → n < 10^10 → quotientSum n < n)
    (n : ℕ) (hn : 10^9 ≤ n) : quotientSum n < n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 10^10
    · exact base n hn small
    · have ht : 10^9 ≤ n/10 := by omega
      have lt : n/10 < n := by omega
      have step := quotient_propagates ht (Nat.mod_lt n (by decide : 0 < 10)) (ih _ lt ht)
      rwa [Nat.add_comm, Nat.mod_add_div] at step

end A397257

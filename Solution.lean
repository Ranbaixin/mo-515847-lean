module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.LiminfLimsup
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# A strictly increasing counterexample to MathOverflow 515847

John C's conjecture asks whether divergence of the distances to every real lattice
of spacing greater than one, together with a ratio limsup below one, forces all
sufficiently long prefixes to have a signed sum within one of zero.

Source: https://mathoverflow.net/questions/515847
-/

@[expose] public section

namespace MO515847

open Filter Finset

/-- Distance to the lattice of integer multiples of a positive spacing. -/
noncomputable def gridDist (spacing x : ℝ) : ℝ :=
  |x - spacing * (round (x / spacing) : ℝ)|

/-- The sum of the first `n` terms of a sequence indexed from zero. -/
def prefixSum (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, a i

/-- The prefix sum after choosing a sign for each term. -/
def signedSum (a : ℕ → ℕ) (sign : ℕ → Bool) (n : ℕ) : ℤ :=
  ∑ i ∈ range n, if sign i then (a i : ℤ) else -(a i : ℤ)

/-- A sign choice over exactly the prefix under consideration. -/
def finiteSignedSum (a : ℕ → ℕ) {n : ℕ} (sign : Fin n → Bool) : ℤ :=
  ∑ i : Fin n, if sign i then (a i : ℤ) else -(a i : ℤ)

/-- The zero-indexed statement of the original conjecture. The ratio condition is expressed
using an eventual real upper bound strictly below one. -/
def Conjecture : Prop :=
  ∀ a : ℕ → ℕ, (∀ n, 0 < a n) →
    (∀ spacing : ℝ, 1 < spacing →
      Tendsto (fun n : ℕ ↦ ∑ i ∈ range n, gridDist spacing (a i : ℝ)) atTop atTop) →
    (∃ c : ℝ, c < 1 ∧ ∀ᶠ n : ℕ in atTop, (a n : ℝ) / (prefixSum a n : ℝ) ≤ c) →
    ∀ᶠ n : ℕ in atTop, ∃ sign : Fin n → Bool, |finiteSignedSum a sign| ≤ 1

/-- First entry of each block. The closed form is `5 * 3 ^ j - 2`. -/
def blockStart : ℕ → ℕ
  | 0 => 3
  | j + 1 => 3 * blockStart j + 4

/-- The initial term 2 followed by blocks `(x, x + 1, 2 * x + 1)`. -/
def witness : ℕ → ℕ
  | 0 => 2
  | i + 1 =>
    let x := blockStart (i / 3)
    if i % 3 = 0 then x else if i % 3 = 1 then x + 1 else 2 * x + 1

@[simp] private lemma witness_zero : witness 0 = 2 := rfl

@[simp] private lemma witness_first (j : ℕ) : witness (3 * j + 1) = blockStart j := by
  have hdiv : 3 * j / 3 = j := by omega
  have hmod : 3 * j % 3 = 0 := by omega
  simp [witness, hdiv, hmod]

@[simp] private lemma witness_second (j : ℕ) :
    witness (3 * j + 2) = blockStart j + 1 := by
  have hdiv : (3 * j + 1) / 3 = j := by omega
  have hmod : (3 * j + 1) % 3 = 1 := by omega
  change witness ((3 * j + 1) + 1) = _
  simp [witness, hdiv, hmod]

@[simp] private lemma witness_third (j : ℕ) :
    witness (3 * j + 3) = 2 * blockStart j + 1 := by
  have hdiv : (3 * j + 2) / 3 = j := by omega
  have hmod : (3 * j + 2) % 3 = 2 := by omega
  change witness ((3 * j + 2) + 1) = _
  simp [witness, hdiv, hmod]

private lemma three_le_blockStart (j : ℕ) : 3 ≤ blockStart j := by
  cases j with
  | zero => decide
  | succ j =>
    rw [blockStart]
    omega

/-- The counterexample is strictly increasing. -/
theorem witness_strictMono : StrictMono witness := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  cases n with
  | zero => decide
  | succ n =>
    let j := n / 3
    have hdecomp : n = 3 * j + n % 3 := by dsimp [j]; omega
    have h_cases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases h_cases with h | h | h
    · have hn : n + 1 = 3 * j + 1 := by omega
      rw [hn, witness_first, show 3 * j + 1 + 1 = 3 * j + 2 by omega, witness_second]
      omega
    · have hn : n + 1 = 3 * j + 2 := by omega
      rw [hn, witness_second, show 3 * j + 2 + 1 = 3 * j + 3 by omega, witness_third]
      have := three_le_blockStart j
      omega
    · have hn : n + 1 = 3 * j + 3 := by omega
      rw [hn, witness_third, show 3 * j + 3 + 1 = 3 * (j + 1) + 1 by omega,
        witness_first, blockStart]
      omega

private lemma prefixSum_succ (a : ℕ → ℕ) (n : ℕ) :
    prefixSum a (n + 1) = prefixSum a n + a n :=
  sum_range_succ a n

private lemma block_prefix_succ (j : ℕ) :
    prefixSum witness (3 * (j + 1) + 1) =
      prefixSum witness (3 * j + 1) + 4 * blockStart j + 2 := by
  rw [show 3 * (j + 1) + 1 = 3 * j + 3 + 1 by omega]
  rw [prefixSum_succ witness (3 * j + 3), witness_third j,
    prefixSum_succ witness (3 * j + 2), witness_second j,
    prefixSum_succ witness (3 * j + 1), witness_first j]
  omega

private lemma block_margin (j : ℕ) :
    prefixSum witness (3 * j + 1) + 2 ≤ 2 * blockStart j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [block_prefix_succ, blockStart]
    omega

private lemma signedSum_succ (a : ℕ → ℕ) (sign : ℕ → Bool) (n : ℕ) :
    signedSum a sign (n + 1) =
      signedSum a sign n + (if sign n then (a n : ℤ) else -(a n : ℤ)) :=
  sum_range_succ _ n

private lemma signedSum_le_prefix (a : ℕ → ℕ) (sign : ℕ → Bool) (n : ℕ) :
    |signedSum a sign n| ≤ (prefixSum a n : ℤ) := by
  unfold signedSum prefixSum
  push_cast
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  cases sign i <;> simp

private lemma block_sign_contribution (x : ℤ) (h : 0 ≤ x) (s t u : Bool) :
    let v := (if s then x else -x) + (if t then x + 1 else -(x + 1)) +
      (if u then 2 * x + 1 else -(2 * x + 1))
    v = 0 ∨ 2 * x ≤ |v| := by
  cases s <;> cases t <;> cases u <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    first
    | left; omega
    | right; rw [abs_of_nonneg (by omega)]; omega
    | right; rw [abs_of_nonpos (by omega)]; omega

/-- Every complete-block prefix has all its signed sums at distance at least two
from zero. -/
theorem completed_prefix_gap (j : ℕ) (sign : ℕ → Bool) :
    2 ≤ |signedSum witness sign (3 * j + 1)| := by
  induction j with
  | zero =>
    rw [show 3 * 0 + 1 = 0 + 1 by decide, signedSum_succ, witness_zero]
    cases sign 0 <;> norm_num [signedSum]
  | succ j ih =>
    let S := signedSum witness sign (3 * j + 1)
    let x : ℤ := blockStart j
    let v := (if sign (3 * j + 1) then x else -x) +
      (if sign (3 * j + 2) then x + 1 else -(x + 1)) +
      (if sign (3 * j + 3) then 2 * x + 1 else -(2 * x + 1))
    have heq : signedSum witness sign (3 * (j + 1) + 1) = S + v := by
      rw [show 3 * (j + 1) + 1 = 3 * j + 3 + 1 by omega,
        signedSum_succ witness sign (3 * j + 3), witness_third j,
        signedSum_succ witness sign (3 * j + 2), witness_second j,
        signedSum_succ witness sign (3 * j + 1), witness_first j]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, S, v, x]
      ac_rfl
    rw [heq]
    rcases block_sign_contribution x (by dsimp [x]; positivity)
      (sign (3 * j + 1)) (sign (3 * j + 2)) (sign (3 * j + 3)) with hv | hv
    · change v = 0 at hv
      simpa [hv, S] using ih
    · change 2 * x ≤ |v| at hv
      have hS : |S| ≤ (prefixSum witness (3 * j + 1) : ℤ) :=
        signedSum_le_prefix witness sign _
      have hmargin : (prefixSum witness (3 * j + 1) : ℤ) + 2 ≤ 2 * x := by
        dsimp [x]
        exact_mod_cast block_margin j
      have htri : |v| ≤ |S + v| + |S| := by
        simpa [add_sub_cancel_left] using (abs_sub_le (S + v) 0 S)
      omega

private lemma finiteSignedSum_restrict (a : ℕ → ℕ) (sign : ℕ → Bool) (n : ℕ) :
    finiteSignedSum a (fun i : Fin n ↦ sign i) = signedSum a sign n :=
  Fin.sum_univ_eq_sum_range (fun i ↦ if sign i then (a i : ℤ) else -(a i : ℤ)) n

private def cancellingSigns (i : ℕ) : Bool := decide (i = 0 ∨ i % 3 ≠ 0)

private lemma completed_prefix_attains (j : ℕ) :
    signedSum witness cancellingSigns (3 * j + 1) = 2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have hfirst : cancellingSigns (3 * j + 1) = true := by simp [cancellingSigns]
    have hsecond : cancellingSigns (3 * j + 2) = true := by simp [cancellingSigns]
    have hthird : cancellingSigns (3 * j + 3) = false := by simp [cancellingSigns]
    rw [show 3 * (j + 1) + 1 = 3 * j + 3 + 1 by omega,
      signedSum_succ witness cancellingSigns (3 * j + 3), witness_third j, hthird,
      signedSum_succ witness cancellingSigns (3 * j + 2), witness_second j, hsecond,
      signedSum_succ witness cancellingSigns (3 * j + 1), witness_first j, hfirst, ih]
    norm_num
    ring

/-- At every completed-block prefix, the minimum absolute signed sum is two. -/
theorem completed_prefix_minimum (j : ℕ) :
    IsLeast {d : ℤ | ∃ sign : Fin (3 * j + 1) → Bool, d = |finiteSignedSum witness sign|} 2 := by
  refine ⟨⟨fun i ↦ cancellingSigns i, ?_⟩, ?_⟩
  · rw [finiteSignedSum_restrict, completed_prefix_attains]
    decide
  · rintro d ⟨sign, rfl⟩
    let extend (i : ℕ) := if h : i < 3 * j + 1 then sign ⟨i, h⟩ else false
    have hrestrict : (fun i : Fin (3 * j + 1) ↦ extend i) = sign := by
      funext i
      change (if h : (i : ℕ) < 3 * j + 1 then sign ⟨i, h⟩ else false) = sign i
      rw [dite_eq_left i.isLt]
    rw [← hrestrict, finiteSignedSum_restrict]
    exact completed_prefix_gap j extend

private lemma initial_block_ratio (j : ℕ) (hj : 2 ≤ j) :
    4 * blockStart j ≤ 3 * prefixSum witness (3 * j + 1) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj' : 2 ≤ j
    · have h := ih hj'
      have hx := three_le_blockStart j
      rw [block_prefix_succ, blockStart]
      omega
    · have h : j = 1 := by omega
      subst j
      decide

private lemma ratio_bound (n : ℕ) (hn : 7 ≤ n) :
    4 * witness n ≤ 3 * prefixSum witness n := by
  let j := (n - 1) / 3
  have hj : 2 ≤ j := by dsimp [j]; omega
  have hsplit : n = 3 * j + 1 ∨ n = 3 * j + 2 ∨ n = 3 * j + 3 := by
    dsimp [j]
    omega
  have h := initial_block_ratio j hj
  have hx := three_le_blockStart j
  rcases hsplit with e | e | e
  · rwa [e, witness_first]
  · rw [e, witness_second j, prefixSum_succ witness (3 * j + 1), witness_first j]
    omega
  · rw [e, witness_third j, prefixSum_succ witness (3 * j + 2), witness_second j,
      prefixSum_succ witness (3 * j + 1), witness_first j]
    omega

/-- Every ratio from index seven onward is at most three quarters. -/
theorem witness_ratio_eventually_le :
    ∀ᶠ n : ℕ in atTop, (witness n : ℝ) / (prefixSum witness n : ℝ) ≤ 3 / 4 := by
  refine eventually_atTop.2 ⟨7, fun n hn ↦ ?_⟩
  have hb := ratio_bound n hn
  have hp : 0 < witness n := by
    exact (by decide : 0 < witness 0).trans (witness_strictMono (by omega : 0 < n))
  have hden : 0 < prefixSum witness n := by omega
  have hdenR : 0 < (prefixSum witness n : ℝ) := by exact_mod_cast hden
  have hbR : 4 * (witness n : ℝ) ≤ 3 * (prefixSum witness n : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hdenR]
  linarith

/-- The ratio limsup for the witness is strictly below one. -/
theorem witness_limsup_lt_one :
    limsup (fun n : ℕ ↦ (witness n : ℝ) / (prefixSum witness n : ℝ)) atTop < 1 := by
  refine lt_of_le_of_lt (limsup_le_of_le (a := (3 / 4 : ℝ)) ?_ witness_ratio_eventually_le)
    (by norm_num)
  exact isCoboundedUnder_le_of_le atTop (x := 0) fun n ↦ by positivity

private lemma gridDist_nonneg (spacing x : ℝ) : 0 ≤ gridDist spacing x :=
  abs_nonneg _

private lemma grid_scale {spacing : ℝ} (hs : 0 < spacing) (x : ℝ) (k : ℤ) :
    |x - spacing * (k : ℝ)| = spacing * |x / spacing - k| := by
  have hcancel : spacing * (x / spacing) = x := by field_simp
  rw [← abs_of_pos hs, ← abs_mul]
  congr 1
  rw [abs_of_pos hs, mul_sub, hcancel]

private lemma gridDist_le {spacing : ℝ} (hs : 0 < spacing) (x : ℝ) (k : ℤ) :
    gridDist spacing x ≤ |x - spacing * (k : ℝ)| := by
  unfold gridDist
  rw [grid_scale hs x, grid_scale hs x k]
  exact mul_le_mul_of_nonneg_left (round_le (x / spacing) k) hs.le

/-- Rounding attains the minimum over all integer lattice points. -/
theorem gridDist_isLeast {spacing : ℝ} (hs : 0 < spacing) (x : ℝ) :
    IsLeast {d : ℝ | ∃ k : ℤ, d = |x - spacing * (k : ℝ)|} (gridDist spacing x) := by
  refine ⟨⟨round (x / spacing), rfl⟩, ?_⟩
  rintro d ⟨k, rfl⟩
  exact gridDist_le hs x k

private lemma gridDist_one_pos {spacing : ℝ} (hs : 1 < spacing) :
    0 < gridDist spacing 1 := by
  unfold gridDist
  apply abs_pos.mpr
  let k : ℤ := round ((1 : ℝ) / spacing)
  change 1 - spacing * (k : ℝ) ≠ 0
  intro h
  have hs0 : 0 < spacing := by linarith
  by_cases hk : k ≤ 0
  · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    have hprod := mul_nonpos_of_nonneg_of_nonpos hs0.le hkR
    linarith
  · have hkR : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hprod : spacing ≤ spacing * (k : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left hkR hs0.le
    linarith

private lemma adjacent_gridDist {spacing : ℝ} (hs : 0 < spacing) (x : ℝ) :
    gridDist spacing 1 ≤ gridDist spacing x + gridDist spacing (x + 1) := by
  let k := round (x / spacing)
  let l := round ((x + 1) / spacing)
  calc
    _ ≤ |1 - spacing * ((l - k : ℤ) : ℝ)| := gridDist_le hs 1 (l - k)
    _ = |(x + 1 - spacing * (l : ℝ)) - (x - spacing * (k : ℝ))| := by
      rw [Int.cast_sub]
      congr 1
      ring
    _ ≤ |x + 1 - spacing * (l : ℝ)| + |x - spacing * (k : ℝ)| := by
      exact abs_sub _ _
    _ = _ := by simp only [gridDist, k, l, add_comm]

private lemma distance_prefix_lower (spacing : ℝ) (hs : 0 < spacing) (j : ℕ) :
    (j : ℝ) * gridDist spacing 1 ≤
      ∑ i ∈ range (3 * j + 1), gridDist spacing (witness i : ℝ) := by
  induction j with
  | zero => simp [gridDist_nonneg]
  | succ j ih =>
    rw [show 3 * (j + 1) + 1 = 3 * j + 3 + 1 by omega,
      sum_range_succ (fun i ↦ gridDist spacing (witness i : ℝ)) (3 * j + 3),
      witness_third j,
      sum_range_succ (fun i ↦ gridDist spacing (witness i : ℝ)) (3 * j + 2),
      witness_second j,
      sum_range_succ (fun i ↦ gridDist spacing (witness i : ℝ)) (3 * j + 1),
      witness_first j]
    push_cast
    have hadj := adjacent_gridDist hs (blockStart j : ℝ)
    have hthird := gridDist_nonneg spacing ((2 : ℝ) * (blockStart j : ℝ) + 1)
    linarith

/-- Each block contributes at least the positive distance from one to the
lattice, so the sum of distances diverges for every spacing greater than one. -/
theorem witness_grid_diverges (spacing : ℝ) (hs : 1 < spacing) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ range n, gridDist spacing (witness i : ℝ)) atTop atTop := by
  have hs0 : 0 < spacing := by linarith
  have hd := gridDist_one_pos hs
  let D (n : ℕ) := ∑ i ∈ range n, gridDist spacing (witness i : ℝ)
  have hD : Monotone D := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    change (∑ i ∈ range n, gridDist spacing (witness i : ℝ)) ≤
      ∑ i ∈ range (n + 1), gridDist spacing (witness i : ℝ)
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (gridDist_nonneg _ _)
  apply tendsto_atTop.2
  intro bound
  obtain ⟨j, hj⟩ := exists_nat_gt (bound / gridDist spacing 1)
  refine eventually_atTop.2 ⟨3 * j + 1, fun n hn ↦ ?_⟩
  exact ((div_lt_iff₀ hd).mp hj).le.trans ((distance_prefix_lower spacing hs0 j).trans (hD hn))

/-- A complete refutation of the conjecture, with a strictly increasing witness. -/
theorem disproof : ¬ Conjecture := by
  intro h
  have hpos : ∀ n : ℕ, 0 < witness n := fun n ↦
    (by decide : 0 < witness 0).trans_le (witness_strictMono.monotone (Nat.zero_le n))
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (h witness hpos witness_grid_diverges ⟨3 / 4, by norm_num, witness_ratio_eventually_le⟩)
  obtain ⟨sign, hsign⟩ := hN (3 * N + 1) (by omega)
  have hgap := (completed_prefix_minimum N).2 ⟨sign, rfl⟩
  omega

end MO515847

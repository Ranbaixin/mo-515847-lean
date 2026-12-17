module

public import SignedPrefixes
import all Solution
import all StatementAudit
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Fixed initial term

Daily knowledge proposed this parameterization of the registered three-term
construction. The recurrence below is separate from the registered witness.
-/

@[expose] public section

namespace MO515847Extensions.FixedK

open Filter Finset MO515847 MO515847Audit

set_option autoImplicit false

/-- The first term of the `j`-th block. -/
def blockStart (K : ℕ) : ℕ → ℕ
  | 0 => K + 1
  | j + 1 => 3 * blockStart K j + 2

/-- The initial term `K`, followed by blocks `(x, x + 1, 2 * x + 1)`. -/
def sequence (K : ℕ) : ℕ → ℕ
  | 0 => K
  | i + 1 =>
    let x := blockStart K (i / 3)
    if i % 3 = 0 then x else if i % 3 = 1 then x + 1 else 2 * x + 1

@[simp] theorem sequence_zero (K : ℕ) : sequence K 0 = K := rfl

@[simp] theorem sequence_first (K j : ℕ) : sequence K (3 * j + 1) = blockStart K j := by
  simp [sequence, show 3 * j / 3 = j by omega, show 3 * j % 3 = 0 by omega]

@[simp] theorem sequence_second (K j : ℕ) :
    sequence K (3 * j + 2) = blockStart K j + 1 := by
  change sequence K ((3 * j + 1) + 1) = _
  simp [sequence, show (3 * j + 1) / 3 = j by omega, show (3 * j + 1) % 3 = 1 by omega]

@[simp] theorem sequence_third (K j : ℕ) :
    sequence K (3 * j + 3) = 2 * blockStart K j + 1 := by
  change sequence K ((3 * j + 2) + 1) = _
  simp [sequence, show (3 * j + 2) / 3 = j by omega, show (3 * j + 2) % 3 = 2 by omega]

private theorem blockStart_pos (K j : ℕ) : 0 < blockStart K j := by
  cases j <;> simp [blockStart]

theorem sequence_strictMono (K : ℕ) : StrictMono (sequence K) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  cases n with
  | zero => simp [sequence, blockStart]
  | succ n =>
    let j := n / 3
    have hn : n = 3 * j + n % 3 := by dsimp [j]; omega
    have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hcases with h | h | h
    · rw [show n + 1 = 3 * j + 1 by omega, sequence_first,
        show 3 * j + 1 + 1 = 3 * j + 2 by omega, sequence_second]
      omega
    · rw [show n + 1 = 3 * j + 2 by omega, sequence_second,
        show 3 * j + 2 + 1 = 3 * j + 3 by omega, sequence_third]
      have := blockStart_pos K j
      omega
    · rw [show n + 1 = 3 * j + 3 by omega, sequence_third,
        show 3 * j + 3 + 1 = 3 * (j + 1) + 1 by omega, sequence_first, blockStart]
      omega

theorem sequence_pos {K : ℕ} (hK : 0 < K) (n : ℕ) : 0 < sequence K n :=
  hK.trans_le ((sequence_strictMono K).monotone (Nat.zero_le n))

private theorem sum_range_block_succ {α : Type*} [AddCommMonoid α] (f : ℕ → α) (j : ℕ) :
    ∑ i ∈ range (3 * (j + 1) + 1), f i =
      (∑ i ∈ range (3 * j + 1), f i) + f (3 * j + 1) + f (3 * j + 2) + f (3 * j + 3) := by
  rw [show 3 * (j + 1) + 1 = 3 * j + 3 + 1 by omega, sum_range_succ f (3 * j + 3),
    sum_range_succ f (3 * j + 2), sum_range_succ f (3 * j + 1)]

private theorem prefix_block_succ (K j : ℕ) :
    prefixSum (sequence K) (3 * (j + 1) + 1) =
      prefixSum (sequence K) (3 * j + 1) + 4 * blockStart K j + 2 := by
  simp only [prefixSum, sum_range_block_succ, sequence_first, sequence_second, sequence_third]
  omega

/-- The margin identity written without truncated natural-number subtraction. -/
theorem block_margin (K j : ℕ) :
    prefixSum (sequence K) (3 * j + 1) + (K + 2 + 2 * j) = 2 * blockStart K j := by
  induction j with
  | zero => simp [prefixSum, blockStart]; omega
  | succ j ih => rw [prefix_block_succ, blockStart]; omega

private def contribution (x : ℤ) (s t u : Bool) : ℤ :=
  (if s then x else -x) + (if t then x + 1 else -(x + 1)) +
    (if u then 2 * x + 1 else -(2 * x + 1))

private theorem contribution_gap (x : ℤ) (hx : 0 ≤ x) (s t u : Bool) :
    contribution x s t u = 0 ∨ 2 * x ≤ |contribution x s t u| := by
  simpa only [contribution] using MO515847.block_sign_contribution x hx s t u

private theorem signed_block_succ (K j : ℕ) (sign : ℕ → Bool) :
    signedSum (sequence K) sign (3 * (j + 1) + 1) =
      signedSum (sequence K) sign (3 * j + 1) +
        contribution (blockStart K j) (sign (3 * j + 1)) (sign (3 * j + 2)) (sign (3 * j + 3)) := by
  simp only [signedSum, sum_range_block_succ, sequence_first, sequence_second, sequence_third,
    contribution, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  ac_rfl

theorem completed_prefix_gap (K j : ℕ) (sign : ℕ → Bool) :
    (K : ℤ) ≤ |signedSum (sequence K) sign (3 * j + 1)| := by
  induction j with
  | zero =>
    rw [show 3 * 0 + 1 = 0 + 1 by decide, signedSum_succ, sequence_zero]
    cases sign 0 <;> simp [signedSum]
  | succ j ih =>
    let S := signedSum (sequence K) sign (3 * j + 1)
    let v := contribution (blockStart K j) (sign (3 * j + 1)) (sign (3 * j + 2)) (sign (3 * j + 3))
    rw [signed_block_succ]
    change (K : ℤ) ≤ |S + v|
    rcases contribution_gap (blockStart K j : ℤ) (by positivity)
        (sign (3 * j + 1)) (sign (3 * j + 2)) (sign (3 * j + 3)) with hv | hv
    · change v = 0 at hv
      simpa [hv, S] using ih
    · change 2 * (blockStart K j : ℤ) ≤ |v| at hv
      have hS : |S| ≤ (prefixSum (sequence K) (3 * j + 1) : ℤ) :=
        signedSum_abs_le _ _ _
      have hmargin : (prefixSum (sequence K) (3 * j + 1) : ℤ) + (K + 2 + 2 * (j : ℤ)) =
          2 * (blockStart K j : ℤ) := by exact_mod_cast block_margin K j
      have htri : |v| ≤ |S + v| + |S| := by
        simpa [add_sub_cancel_left] using abs_sub_le (S + v) 0 S
      omega

private def cancellingSigns (i : ℕ) : Bool := decide (i = 0 ∨ i % 3 ≠ 0)

private theorem completed_prefix_attains (K j : ℕ) :
    signedSum (sequence K) cancellingSigns (3 * j + 1) = (K : ℤ) := by
  induction j with
  | zero =>
    rw [show 3 * 0 + 1 = 0 + 1 by decide, signedSum_succ, sequence_zero]
    simp [cancellingSigns, signedSum]
  | succ j ih =>
    have hfirst : cancellingSigns (3 * j + 1) = true := by simp [cancellingSigns]
    have hsecond : cancellingSigns (3 * j + 2) = true := by simp [cancellingSigns]
    have hthird : cancellingSigns (3 * j + 3) = false := by simp [cancellingSigns]
    rw [signed_block_succ, ih, hfirst, hsecond, hthird]
    simp only [contribution, Bool.false_eq_true, ↓reduceIte]
    ring

/-- Every full-block prefix has minimum absolute integer-signed sum exactly `K`. -/
theorem completed_prefix_minimum (K j : ℕ) :
    signedMinimum (sequence K) (3 * j + 1) = (K : ℤ) := by
  have hmin := signedMinimum_isLeast (sequence K) (3 * j + 1)
  apply le_antisymm
  · refine hmin.2 ⟨cancellingSigns, ?_⟩
    change |signedSum (sequence K) cancellingSigns (3 * j + 1)| = (K : ℤ)
    rw [completed_prefix_attains]
    exact abs_of_nonneg (by positivity)
  · obtain ⟨sign, hsign⟩ := hmin.1
    exact (completed_prefix_gap K j sign).trans_eq hsign

private theorem distance_prefix_lower (K : ℕ) (spacing : ℝ) (hs : 0 < spacing) (j : ℕ) :
    (j : ℝ) * gridDist spacing 1 ≤
      ∑ i ∈ range (3 * j + 1), gridDist spacing (sequence K i : ℝ) := by
  induction j with
  | zero => simp [gridDist]
  | succ j ih =>
    rw [sum_range_block_succ, sequence_first, sequence_second, sequence_third]
    push_cast
    have hadj := MO515847.adjacent_gridDist hs (blockStart K j : ℝ)
    have hthird : 0 ≤ gridDist spacing (2 * (blockStart K j : ℝ) + 1) := abs_nonneg _
    linarith

theorem sequence_grid_diverges (K : ℕ) (spacing : ℝ) (hs : 1 < spacing) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ range n, gridDist spacing (sequence K i : ℝ)) atTop atTop := by
  have hd := MO515847.gridDist_one_pos hs
  let D (n : ℕ) := ∑ i ∈ range n, gridDist spacing (sequence K i : ℝ)
  have hD : Monotone D := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    change (∑ i ∈ range n, gridDist spacing (sequence K i : ℝ)) ≤
      ∑ i ∈ range (n + 1), gridDist spacing (sequence K i : ℝ)
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (abs_nonneg _)
  apply tendsto_atTop.2
  intro bound
  obtain ⟨j, hj⟩ := exists_nat_gt (bound / gridDist spacing 1)
  refine eventually_atTop.2 ⟨3 * j + 1, fun n hn ↦ ?_⟩
  exact ((div_lt_iff₀ hd).mp hj).le.trans
    ((distance_prefix_lower K spacing (zero_lt_one.trans hs) j).trans (hD hn))

private theorem blockStart_quadratic (K j : ℕ) :
    ((j : ℝ) + 1) ^ 2 ≤ (blockStart K j : ℝ) := by
  induction j with
  | zero => simp [blockStart]
  | succ j ih =>
    rw [blockStart]
    push_cast
    nlinarith [sq_nonneg (j : ℝ)]

private theorem blockStart_le_prefix (K j : ℕ) (hj : 0 < j) :
    blockStart K j ≤ prefixSum (sequence K) (3 * j + 1) := by
  cases j with
  | zero => omega
  | succ j => rw [prefix_block_succ, blockStart]; omega

private theorem ratio_inputs (K j n : ℕ)
    (hn : n = 3 * j + 1 ∨ n = 3 * j + 2 ∨ n = 3 * j + 3) :
    prefixSum (sequence K) (3 * j + 1) ≤ prefixSum (sequence K) n ∧
      2 * sequence K n ≤ prefixSum (sequence K) n + (K + 4 + 2 * j) := by
  have hmargin := block_margin K j
  have hsecond : prefixSum (sequence K) (3 * j + 2) =
      prefixSum (sequence K) (3 * j + 1) + blockStart K j := by
    rw [show 3 * j + 2 = (3 * j + 1) + 1 by omega, prefixSum_succ, sequence_first]
  have hthird : prefixSum (sequence K) (3 * j + 3) =
      prefixSum (sequence K) (3 * j + 1) + 2 * blockStart K j + 1 := by
    rw [show 3 * j + 3 = (3 * j + 2) + 1 by omega, prefixSum_succ, sequence_second, hsecond]
    omega
  rcases hn with rfl | rfl | rfl
  · rw [sequence_first]; omega
  · rw [sequence_second, hsecond]; omega
  · rw [sequence_third, hthird]; omega

private theorem eventually_ratio_le (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, prefixRatio (sequence K) n ≤ 1 / 2 + ε := by
  obtain ⟨J, hJ⟩ := exists_nat_gt (((K : ℝ) + 4) / ε)
  have hJ' : (K : ℝ) + 4 < (J : ℝ) * ε := (div_lt_iff₀ hε).mp hJ
  refine eventually_atTop.2 ⟨3 * (J + 1) + 1, fun n hn ↦ ?_⟩
  let j := (n - 1) / 3
  have hj : J + 1 ≤ j := by dsimp [j]; omega
  have hforms : n = 3 * j + 1 ∨ n = 3 * j + 2 ∨ n = 3 * j + 3 := by dsimp [j]; omega
  obtain ⟨hpref, hnum⟩ := ratio_inputs K j n hforms
  let P : ℝ := prefixSum (sequence K) n
  have hblock : (blockStart K j : ℝ) ≤ P := by
    dsimp [P]
    exact_mod_cast (blockStart_le_prefix K j (by omega)).trans hpref
  have hsq : ((j : ℝ) + 1) ^ 2 ≤ P := (blockStart_quadratic K j).trans hblock
  have hp : 0 < P := by
    have hpositive : 0 < ((j : ℝ) + 1) ^ 2 := by positivity
    exact hpositive.trans_le hsq
  have hjR : (J : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast (show J ≤ j + 1 by omega)
  have ht : (K : ℝ) + 4 ≤ ε * ((j : ℝ) + 1) := by
    linarith [mul_le_mul_of_nonneg_left hjR hε.le]
  have hlin : (K : ℝ) + 4 + 2 * (j : ℝ) ≤ ((K : ℝ) + 4) * ((j : ℝ) + 1) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg K : 0 ≤ (K : ℝ)) (Nat.cast_nonneg j)]
  have herror : (K : ℝ) + 4 + 2 * (j : ℝ) ≤ ε * P := calc
    _ ≤ ((K : ℝ) + 4) * ((j : ℝ) + 1) := hlin
    _ ≤ ε * ((j : ℝ) + 1) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (j : ℝ) + 1)
      nlinarith
    _ ≤ ε * P := mul_le_mul_of_nonneg_left hsq hε.le
  have hnumR : 2 * (sequence K n : ℝ) ≤ P + ((K : ℝ) + 4 + 2 * (j : ℝ)) := by
    dsimp [P]
    exact_mod_cast hnum
  apply (div_le_iff₀ hp).2
  nlinarith [mul_nonneg hε.le hp.le]

private theorem half_le_first_ratio (K : ℕ) (hK : 0 < K) (j : ℕ) :
    (1 / 2 : ℝ) ≤ prefixRatio (sequence K) (3 * j + 1) := by
  have hp : (0 : ℝ) < prefixSum (sequence K) (3 * j + 1) := by
    exact_mod_cast prefixSum_pos_of_first (sequence K) (by simpa using hK)
      (by omega : 0 < 3 * j + 1)
  have hmargin : (prefixSum (sequence K) (3 * j + 1) : ℝ) + ((K : ℝ) + 2 + 2 * (j : ℝ)) =
      2 * (blockStart K j : ℝ) := by
    exact_mod_cast block_margin K j
  rw [prefixRatio, sequence_first]
  apply (le_div_iff₀ hp).2
  nlinarith [(Nat.cast_nonneg K : 0 ≤ (K : ℝ)), (Nat.cast_nonneg j : 0 ≤ (j : ℝ))]

/-- The ratio with the sum through the preceding term has exact extended-real limsup one half. -/
theorem sequence_ratio_limsup (K : ℕ) (hK : 0 < K) :
    limsup (fun n ↦ (prefixRatio (sequence K) n : EReal)) atTop = ((1 / 2 : ℝ) : EReal) := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨z, hz, hz'⟩ := exists_between h
    have hzcoe := EReal.coe_toReal (ne_of_lt (hz'.trans_le le_top)) (ne_of_gt (bot_le.trans_lt hz))
    have hzR : (1 / 2 : ℝ) < z.toReal :=
      EReal.coe_lt_coe_iff.mp (by simpa only [hzcoe] using hz)
    have hf : ∀ᶠ n in atTop, (prefixRatio (sequence K) n : EReal) ≤ z := by
      filter_upwards [eventually_ratio_le K (sub_pos.mpr hzR)] with n hn
      rw [← hzcoe]
      apply EReal.coe_le_coe_iff.mpr
      linarith
    exact (not_lt_of_ge (limsup_le_of_le (h := hf))) hz'
  · refine le_limsup_of_frequently_le ?_ (isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩)
    apply frequently_atTop.mpr
    intro n
    exact ⟨3 * n + 1, by omega, EReal.coe_le_coe_iff.mpr (half_le_first_ratio K hK n)⟩

/-- The index zero is unused by the source's one-based sequence. -/
def sourceSequence (K : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sequence K n

@[simp] theorem shift_sourceSequence (K : ℕ) : shift (sourceSequence K) = sequence K := by
  funext n
  rfl

private theorem source_strictMono (K : ℕ) (hK : 0 < K) : StrictMono (sourceSequence K) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  cases n with
  | zero => exact hK
  | succ n => exact sequence_strictMono K (Nat.lt_succ_self n)

/-- All parts of A stated with the one-based ratio, lattice minimum, and integer signs. -/
theorem source_fixed_K (K : ℕ) (hK : 0 < K) :
    let a := sourceSequence K
    StrictMono a ∧ (∀ n, 1 ≤ n → 0 < a n) ∧
    (∀ spacing : ℝ, 1 < spacing → ∀ bound : ℝ, ∃ N : ℕ, ∀ n, N ≤ n →
      bound ≤ ∑ i ∈ range n, latticeMinimum spacing (a (i + 1) : ℝ)) ∧
    limsup (fun n ↦ (sourceRatio a n : EReal)) atTop = ((1 / 2 : ℝ) : EReal) ∧
    ∀ j, signedMinimum (shift a) (1 + 3 * j) = (K : ℤ) := by
  refine ⟨source_strictMono K hK, ?_, ?_, ?_, ?_⟩
  · intro n hn
    cases n with
    | zero => omega
    | succ n => exact sequence_pos hK n
  · intro spacing hs bound
    simpa [sourceSequence, latticeMinimum_eq_gridDist hs, eventually_atTop] using
      (tendsto_atTop.1 (sequence_grid_diverges K spacing hs) bound)
  · rw [sourceRatio_limsup_eq, shift_sourceSequence]
    exact sequence_ratio_limsup K hK
  · intro j
    rw [shift_sourceSequence, add_comm 1]
    exact completed_prefix_minimum K j

/-- There is no single finite eventual bound shared by every admissible sequence. -/
theorem no_uniform_final_bound :
    ¬ ∃ C : ℕ, ∀ a : ℕ → ℕ, (∀ n, 1 ≤ n → 0 < a n) →
      (∀ spacing : ℝ, 1 < spacing → ∀ bound : ℝ, ∃ N : ℕ, ∀ n, N ≤ n →
        bound ≤ ∑ i ∈ range n, latticeMinimum spacing (a (i + 1) : ℝ)) →
      limsup (fun n ↦ (sourceRatio a n : EReal)) atTop < ((1 : ℝ) : EReal) →
      ∃ N : ℕ, ∀ n, N ≤ n → signedMinimum (shift a) n ≤ (C : ℤ) := by
  rintro ⟨C, h⟩
  obtain ⟨_, hpos, hdistance, hratio, hminimum⟩ := source_fixed_K (C + 1) (by omega)
  have hlt : limsup (fun n ↦ (sourceRatio (sourceSequence (C + 1)) n : EReal)) atTop <
      ((1 : ℝ) : EReal) := by
    rw [hratio, EReal.coe_lt_coe_iff]
    norm_num
  obtain ⟨N, hN⟩ := h (sourceSequence (C + 1)) hpos hdistance hlt
  have habs := hN (1 + 3 * N) (by omega)
  rw [hminimum N] at habs
  omega

end MO515847Extensions.FixedK

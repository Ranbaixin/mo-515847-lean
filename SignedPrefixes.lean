module

public import StatementAudit
import Mathlib.Tactic.Positivity
import all StatementAudit
import all Solution
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Push

/-!
# Signed prefixes for MathOverflow 515847

Use the definitions of the registered Solution and of the independent one-based
statement audit. A sign on natural indices can always be restricted to a prefix.
-/

@[expose] public section

namespace MO515847Extensions

open Filter Finset MO515847 MO515847Audit

set_option autoImplicit false

theorem prefixSum_succ (a : ℕ → ℕ) (n : ℕ) :
    prefixSum a (n + 1) = prefixSum a n + a n :=
  MO515847.prefixSum_succ a n

theorem prefixSum_pos_of_first (a : ℕ → ℕ) (h : 0 < a 0) {n : ℕ} (hn : 0 < n) :
    0 < prefixSum a n := by
  have hmon : Monotone (prefixSum a) := monotone_nat_of_le_succ fun i ↦ by
    rw [prefixSum_succ]
    omega
  have hfirst : 0 < prefixSum a 1 := by simpa [prefixSum] using h
  exact hfirst.trans_le (hmon (by omega))

theorem signedSum_succ (a : ℕ → ℕ) (sign : ℕ → Bool) (n : ℕ) :
    signedSum a sign (n + 1) =
      signedSum a sign n + (if sign n then (a n : ℤ) else -(a n : ℤ)) :=
  MO515847.signedSum_succ a sign n

theorem signedSum_abs_le (a : ℕ → ℕ) (sign : ℕ → Bool) (n : ℕ) :
    |signedSum a sign n| ≤ (prefixSum a n : ℤ) :=
  MO515847.signedSum_le_prefix a sign n

theorem finiteSignedSum_restrict (a : ℕ → ℕ) (sign : ℕ → Bool) (n : ℕ) :
    finiteSignedSum a (fun i : Fin n ↦ sign i) = signedSum a sign n :=
  MO515847.finiteSignedSum_restrict a sign n

theorem signedValues_eq_range (a : ℕ → ℕ) (n : ℕ) :
    signedValues a n = Set.range (fun sign : ℕ → Bool ↦ |signedSum a sign n|) := by
  ext d
  constructor
  · rintro ⟨ε, hε, rfl⟩
    let sign (i : ℕ) : Bool := if h : i < n then decide (ε ⟨i, h⟩ = 1) else false
    refine ⟨sign, ?_⟩
    change |signedSum a sign n| = _
    rw [← finiteSignedSum_restrict]
    congr 1
    unfold finiteSignedSum
    refine sum_congr rfl fun i _ ↦ ?_
    rcases hε i with h | h <;> simp [sign, i.isLt, h]
  · rintro ⟨sign, rfl⟩
    let ε (i : Fin n) : ℤ := if sign i then 1 else -1
    refine ⟨ε, fun i ↦ ?_, ?_⟩
    · cases h : sign i <;> simp [ε, h]
    · change |signedSum a sign n| = _
      rw [← finiteSignedSum_restrict]
      congr 1
      unfold finiteSignedSum
      refine sum_congr rfl fun i _ ↦ ?_
      cases h : sign i <;> simp [ε, h]

/-- The integer-sign minimum in the source is attained by a Boolean signing. -/
theorem signedMinimum_isLeast (a : ℕ → ℕ) (n : ℕ) :
    IsLeast (Set.range (fun sign : ℕ → Bool ↦ |signedSum a sign n|)) (signedMinimum a n) := by
  rw [← signedValues_eq_range]
  have hnon := MO515847Audit.signedValues_nonempty a n
  have hbelow := MO515847Audit.signedValues_bddBelow a n
  exact ⟨Int.csInf_mem hnon hbelow, fun _ hx ↦ csInf_le hbelow hx⟩

theorem signedMinimum_le_iff (a : ℕ → ℕ) (n : ℕ) (c : ℤ) :
    signedMinimum a n ≤ c ↔ ∃ sign : ℕ → Bool, |signedSum a sign n| ≤ c := by
  constructor
  · intro hc
    obtain ⟨sign, hsign⟩ := (signedMinimum_isLeast a n).1
    exact ⟨sign, hsign.le.trans hc⟩
  · rintro ⟨sign, hsign⟩
    exact ((signedMinimum_isLeast a n).2 ⟨sign, rfl⟩).trans hsign

/-- The analysis uses exactly the sum of the terms strictly before index `n`. -/
noncomputable def prefixRatio (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  (a n : ℝ) / (prefixSum a n : ℝ)

/-- Shifting the source index by one leaves its extended-real upper limit unchanged. -/
theorem sourceRatio_limsup_eq (a : ℕ → ℕ) :
    limsup (fun n ↦ (sourceRatio a n : EReal)) atTop =
      limsup (fun n ↦ (prefixRatio (shift a) n : EReal)) atTop := by
  rw [← limsup_nat_add (fun n ↦ (sourceRatio a n : EReal)) 1]
  simp [sourceRatio, prefixRatio, shift, prefixSum, Nat.cast_sum]

end MO515847Extensions

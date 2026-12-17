module

public import SignedPrefixes
import all StatementAudit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
# Bounds on all signed-prefix minima

The size by which an entry exceeds its preceding sum controls the uniform
error for approximating any target in a prefix's signed-sum interval.
-/

public section

namespace MO515847Extensions

open Filter Finset MO515847 MO515847Audit

set_option autoImplicit false

private theorem signedSum_append (a : ℕ → ℕ) (sign : ℕ → Bool) (n : ℕ) (b : Bool) :
    signedSum a (Function.update sign n b) (n + 1) =
      signedSum a sign n + (if b then (a n : ℤ) else -(a n : ℤ)) := by
  rw [signedSum_succ, Function.update_self]
  congr 1
  unfold signedSum
  refine sum_congr rfl fun i hi ↦ ?_
  rw [Function.update_of_ne (ne_of_lt (mem_range.mp hi))]

private theorem signedSum_true (a : ℕ → ℕ) (n : ℕ) :
    signedSum a (fun _ ↦ true) n = (prefixSum a n : ℤ) := by
  simp [signedSum, prefixSum, Nat.cast_sum]

private theorem signedSum_false (a : ℕ → ℕ) (n : ℕ) :
    signedSum a (fun _ ↦ false) n = -(prefixSum a n : ℤ) := by
  simp [signedSum, prefixSum, Nat.cast_sum]

/-- If each term exceeds the preceding total by at most `C`, every integer
target in a prefix's signed interval is within `C` of a signed sum. -/
theorem signedSum_approx_of_excess_le (a : ℕ → ℕ) (C : ℕ)
    (hC : ∀ i, a i ≤ prefixSum a i + C) (n : ℕ) (t : ℤ)
    (ht : |t| ≤ (prefixSum a n : ℤ)) :
    ∃ sign : ℕ → Bool, |signedSum a sign n - t| ≤ (C : ℤ) := by
  induction n generalizing t with
  | zero =>
    have ht0 : t = 0 := by
      simp only [prefixSum, range_zero, sum_empty, Nat.cast_zero, abs_le] at ht
      omega
    exact ⟨fun _ ↦ true, by simp [signedSum, ht0]⟩
  | succ n ih =>
    let P : ℤ := prefixSum a n
    let x : ℤ := a n
    have hP : 0 ≤ P := by dsimp [P]; positivity
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have he : x ≤ P + (C : ℤ) := by
      dsimp [P, x]
      exact_mod_cast hC n
    have ht' : - (P + x) ≤ t ∧ t ≤ P + x := by
      apply abs_le.mp
      simpa only [prefixSum_succ, Nat.cast_add, P, x] using ht
    by_cases ht0 : 0 ≤ t
    · by_cases hshift : -P ≤ t - x
      · obtain ⟨sign, hsign⟩ := ih (t - x) (abs_le.mpr ⟨hshift, by omega⟩)
        refine ⟨Function.update sign n true, ?_⟩
        rw [signedSum_append]
        change |signedSum a sign n + x - t| ≤ (C : ℤ)
        rwa [show signedSum a sign n + x - t = signedSum a sign n - (t - x) by omega]
      · refine ⟨Function.update (fun _ ↦ false) n true, ?_⟩
        rw [signedSum_append, signedSum_false]
        change |-P + x - t| ≤ (C : ℤ)
        exact abs_le.mpr ⟨by omega, by omega⟩
    · by_cases hshift : t + x ≤ P
      · obtain ⟨sign, hsign⟩ := ih (t + x) (abs_le.mpr ⟨by omega, hshift⟩)
        refine ⟨Function.update sign n false, ?_⟩
        rw [signedSum_append]
        change |signedSum a sign n - x - t| ≤ (C : ℤ)
        rwa [show signedSum a sign n - x - t = signedSum a sign n - (t + x) by omega]
      · refine ⟨Function.update (fun _ ↦ true) n false, ?_⟩
        rw [signedSum_append, signedSum_true]
        change |P - x - t| ≤ (C : ℤ)
        exact abs_le.mpr ⟨by omega, by omega⟩

/-- Exact criterion for one bound on all prefixes, with no ordering hypothesis. -/
theorem signedMinimum_all_le_iff (a : ℕ → ℕ) (C : ℕ) :
    (∀ n, signedMinimum a n ≤ (C : ℤ)) ↔
      ∀ n, a n ≤ prefixSum a n + C := by
  constructor
  · intro h n
    obtain ⟨sign, hsign⟩ := (signedMinimum_le_iff a (n + 1) C).1 (h (n + 1))
    have hp := abs_le.mp (signedSum_abs_le a sign n)
    rw [signedSum_succ] at hsign
    have hz : (a n : ℤ) ≤ (prefixSum a n : ℤ) + (C : ℤ) := by
      cases hs : sign n <;> simp only [hs, Bool.false_eq_true, ↓reduceIte, abs_le] at hsign <;> omega
    exact_mod_cast hz
  · intro h n
    apply (signedMinimum_le_iff a n C).2
    obtain ⟨sign, hsign⟩ := signedSum_approx_of_excess_le a C h n 0 (by simp)
    exact ⟨sign, by simpa only [sub_zero] using hsign⟩

theorem signedMinimum_bounded_of_eventually_term_le_prefix (a : ℕ → ℕ)
    (h : ∀ᶠ n in atTop, a n ≤ prefixSum a n) :
    ∃ C : ℕ, ∀ n, signedMinimum a n ≤ (C : ℤ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  let C := (range N).sup (fun n ↦ a n - prefixSum a n)
  refine ⟨C, (signedMinimum_all_le_iff a C).2 fun n ↦ ?_⟩
  by_cases hn : N ≤ n
  · exact (hN n hn).trans (Nat.le_add_right _ _)
  · have hexcess : a n - prefixSum a n ≤ C :=
      le_sup (f := fun i ↦ a i - prefixSum a i) (mem_range.mpr (by omega : n < N))
    omega

/-- The growth condition alone gives one finite bound for the entire sequence. -/
theorem signedMinimum_bounded_of_ratio (a : ℕ → ℕ) (hpos : 0 < a 0)
    (hratio : limsup (fun n ↦ (prefixRatio a n : EReal)) atTop < ((1 : ℝ) : EReal)) :
    ∃ C : ℕ, ∀ n, signedMinimum a n ≤ (C : ℤ) := by
  obtain ⟨c, hc, hupper⟩ := (ereal_limsup_lt_one_iff (prefixRatio a)).1 hratio
  apply signedMinimum_bounded_of_eventually_term_le_prefix
  filter_upwards [hupper, eventually_ge_atTop (1 : ℕ)] with n hn h1
  have hp : (0 : ℝ) < prefixSum a n := by
    exact_mod_cast prefixSum_pos_of_first a hpos (by omega : 0 < n)
  have hmul := (div_le_iff₀ hp).mp hn
  have hle : (a n : ℝ) ≤ prefixSum a n := hmul.trans (mul_le_of_le_one_left hp.le hc.le)
  exact_mod_cast hle

/-- Milestone B in the source's one-based notation, with a bound at every prefix. -/
theorem source_signedMinimum_bounded (a : ℕ → ℕ) (hpos : 0 < a 1)
    (hratio : limsup (fun n ↦ (sourceRatio a n : EReal)) atTop < ((1 : ℝ) : EReal)) :
    ∃ C : ℕ, ∀ n, signedMinimum (shift a) n ≤ (C : ℤ) := by
  rw [sourceRatio_limsup_eq] at hratio
  apply signedMinimum_bounded_of_ratio (shift a)
  · simpa [shift] using hpos
  · exact hratio

theorem source_signedMinimum_limsup_lt_top (a : ℕ → ℕ) (hpos : 0 < a 1)
    (hratio : limsup (fun n ↦ (sourceRatio a n : EReal)) atTop < ((1 : ℝ) : EReal)) :
    limsup (fun n ↦ ((signedMinimum (shift a) n : ℝ) : EReal)) atTop < ⊤ := by
  obtain ⟨C, hC⟩ := source_signedMinimum_bounded a hpos hratio
  have hevent : ∀ᶠ n in atTop, ((signedMinimum (shift a) n : ℝ) : EReal) ≤ ((C : ℝ) : EReal) := by
    refine Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr ?_
    exact_mod_cast hC n
  exact (limsup_le_of_le (h := hevent)).trans_lt (EReal.coe_lt_top _)

end MO515847Extensions

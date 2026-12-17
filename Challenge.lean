module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Int.ConditionallyCompleteOrder

/-!
# Signed-prefix minima, pointwise bounds and uniform bounds

This challenge gives the independent statements for the extensions to
MathOverflow 515847. Each signed minimum is computed with fresh signs.
Only the six theorem statements below have placeholder proofs.
-/

@[expose] public section

open Filter Finset

namespace MO515847

def prefixSum (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, a i

def signedSum (a : ℕ → ℕ) (sign : ℕ → Bool) (n : ℕ) : ℤ :=
  ∑ i ∈ range n, if sign i then (a i : ℤ) else -(a i : ℤ)

end MO515847

namespace MO515847Audit

noncomputable def latticeMinimum (spacing x : ℝ) : ℝ :=
  sInf {d : ℝ | ∃ k : ℤ, d = |x - spacing * (k : ℝ)|}

def signedValues (a : ℕ → ℕ) (n : ℕ) : Set ℤ :=
  {d | ∃ ε : Fin n → ℤ, (∀ i, ε i = -1 ∨ ε i = 1) ∧
    d = |∑ i : Fin n, ε i * (a i : ℤ)|}

noncomputable def signedMinimum (a : ℕ → ℕ) (n : ℕ) : ℤ :=
  sInf (signedValues a n)

def shift (a : ℕ → ℕ) (n : ℕ) : ℕ := a (n + 1)

noncomputable def sourceRatio (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  (a n : ℝ) / (∑ i ∈ range (n - 1), (a (i + 1) : ℝ))

end MO515847Audit

namespace MO515847Extensions.FixedK

open MO515847 MO515847Audit

def blockStart (K : ℕ) : ℕ → ℕ
  | 0 => K + 1
  | j + 1 => 3 * blockStart K j + 2

def sequence (K : ℕ) : ℕ → ℕ
  | 0 => K
  | i + 1 =>
    let x := blockStart K (i / 3)
    if i % 3 = 0 then x else if i % 3 = 1 then x + 1 else 2 * x + 1

def sourceSequence (K : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sequence K n

theorem source_fixed_K (K : ℕ) (hK : 0 < K) :
    let a := sourceSequence K
    StrictMono a ∧ (∀ n, 1 ≤ n → 0 < a n) ∧
    (∀ spacing : ℝ, 1 < spacing → ∀ bound : ℝ, ∃ N : ℕ, ∀ n, N ≤ n →
      bound ≤ ∑ i ∈ range n, latticeMinimum spacing (a (i + 1) : ℝ)) ∧
    limsup (fun n ↦ (sourceRatio a n : EReal)) atTop = ((1 / 2 : ℝ) : EReal) ∧
    ∀ j, signedMinimum (shift a) (1 + 3 * j) = (K : ℤ) := by
  sorry

theorem no_uniform_final_bound :
    ¬ ∃ C : ℕ, ∀ a : ℕ → ℕ, (∀ n, 1 ≤ n → 0 < a n) →
      (∀ spacing : ℝ, 1 < spacing → ∀ bound : ℝ, ∃ N : ℕ, ∀ n, N ≤ n →
        bound ≤ ∑ i ∈ range n, latticeMinimum spacing (a (i + 1) : ℝ)) →
      limsup (fun n ↦ (sourceRatio a n : EReal)) atTop < ((1 : ℝ) : EReal) →
      ∃ N : ℕ, ∀ n, N ≤ n → signedMinimum (shift a) n ≤ (C : ℤ) := by
  sorry

end MO515847Extensions.FixedK

namespace MO515847Extensions

open MO515847 MO515847Audit

theorem signedSum_approx_of_excess_le (a : ℕ → ℕ) (C : ℕ)
    (hC : ∀ i, a i ≤ prefixSum a i + C) (n : ℕ) (t : ℤ)
    (ht : |t| ≤ (prefixSum a n : ℤ)) :
    ∃ sign : ℕ → Bool, |signedSum a sign n - t| ≤ (C : ℤ) := by
  sorry

theorem signedMinimum_all_le_iff (a : ℕ → ℕ) (C : ℕ) :
    (∀ n, signedMinimum a n ≤ (C : ℤ)) ↔
      ∀ n, a n ≤ prefixSum a n + C := by
  sorry

theorem source_signedMinimum_bounded (a : ℕ → ℕ) (hpos : 0 < a 1)
    (hratio : limsup (fun n ↦ (sourceRatio a n : EReal)) atTop < ((1 : ℝ) : EReal)) :
    ∃ C : ℕ, ∀ n, signedMinimum (shift a) n ≤ (C : ℤ) := by
  sorry

theorem source_signedMinimum_limsup_lt_top (a : ℕ → ℕ) (hpos : 0 < a 1)
    (hratio : limsup (fun n ↦ (sourceRatio a n : EReal)) atTop < ((1 : ℝ) : EReal)) :
    limsup (fun n ↦ ((signedMinimum (shift a) n : ℝ) : EReal)) atTop < ⊤ := by
  sorry

end MO515847Extensions

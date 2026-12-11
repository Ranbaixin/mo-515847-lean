module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.LiminfLimsup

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

/-- MathOverflow 515847 is false. -/
theorem disproof : ¬ Conjecture := by
  sorry

end MO515847

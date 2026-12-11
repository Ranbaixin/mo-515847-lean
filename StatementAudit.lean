module

public import Solution
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Int.ConditionallyCompleteOrder

/-!
# Statement audit for MathOverflow 515847

The source statement uses one-based indices, lattice minima, an extended-real
limsup, and integer signs. This module verifies its equivalence with the
zero-indexed statement used by Comparator.
-/

public section

namespace MO515847Audit

open Filter Finset

private theorem real_bound_of_lt_one {b : EReal} (hb : b < ((1 : ℝ) : EReal)) :
    ∃ c : ℝ, b ≤ (c : EReal) ∧ c < 1 := by
  by_cases hbot : b = ⊥
  · exact ⟨0, hbot.le.trans bot_le, zero_lt_one⟩
  have hcoe := EReal.coe_toReal (ne_of_lt (hb.trans_le le_top)) hbot
  exact ⟨b.toReal, hcoe.ge, EReal.coe_lt_coe_iff.mp (by simpa only [hcoe] using hb)⟩

/-- The source's extended-real limsup bound allows an eventual finite upper bound below one. -/
theorem ereal_limsup_lt_one_iff (u : ℕ → ℝ) :
    limsup (fun n ↦ (u n : EReal)) atTop < ((1 : ℝ) : EReal) ↔
      ∃ c : ℝ, c < 1 ∧ ∀ᶠ n in atTop, u n ≤ c := by
  rw [Filter.limsup_eq, sInf_lt_iff]
  constructor
  · rintro ⟨b, hbound, hb⟩
    obtain ⟨c, hbc, hc⟩ := real_bound_of_lt_one hb
    change ∀ᶠ n in atTop, (u n : EReal) ≤ b at hbound
    exact ⟨c, hc, hbound.mono fun _ hn ↦ EReal.coe_le_coe_iff.mp (hn.trans hbc)⟩
  · rintro ⟨c, hc, hbound⟩
    exact ⟨(c : EReal), hbound.mono fun _ hn ↦ EReal.coe_le_coe_iff.mpr hn,
      EReal.coe_lt_coe_iff.mpr hc⟩

noncomputable def latticeMinimum (spacing x : ℝ) : ℝ :=
  sInf {d : ℝ | ∃ k : ℤ, d = |x - spacing * (k : ℝ)|}

/-- Rounding yields an achieved minimum over the lattice of all integer multiples. -/
theorem latticeMinimum_eq_gridDist {spacing : ℝ} (h : 1 < spacing) (x : ℝ) :
    latticeMinimum spacing x = MO515847.gridDist spacing x :=
  (MO515847.gridDist_isLeast (zero_lt_one.trans h) x).csInf_eq

/-- The absolute sums obtained using actual integer signs. -/
def signedValues (a : ℕ → ℕ) (n : ℕ) : Set ℤ :=
  {d | ∃ ε : Fin n → ℤ, (∀ i, ε i = -1 ∨ ε i = 1) ∧
    d = |∑ i : Fin n, ε i * (a i : ℤ)|}

noncomputable def signedMinimum (a : ℕ → ℕ) (n : ℕ) : ℤ :=
  sInf (signedValues a n)

private theorem signedValues_nonempty (a : ℕ → ℕ) (n : ℕ) : (signedValues a n).Nonempty :=
  ⟨|∑ i : Fin n, (a i : ℤ)|, fun _ ↦ 1, fun _ ↦ Or.inr rfl, by simp⟩

private theorem signedValues_bddBelow (a : ℕ → ℕ) (n : ℕ) : BddBelow (signedValues a n) :=
  ⟨0, fun _ ⟨_, _, hd⟩ ↦ hd.symm ▸ abs_nonneg _⟩

/-- The minimum of the integer-sign sums is attained and agrees with the Boolean-sign test. -/
theorem signedMinimum_le_one_iff (a : ℕ → ℕ) (n : ℕ) :
    signedMinimum a n ≤ 1 ↔ ∃ sign : Fin n → Bool, |MO515847.finiteSignedSum a sign| ≤ 1 := by
  unfold signedMinimum
  constructor
  · intro h
    obtain ⟨ε, hε, hd⟩ := Int.csInf_mem (signedValues_nonempty a n) (signedValues_bddBelow a n)
    let sign (i : Fin n) : Bool := decide (ε i = 1)
    have hsum : MO515847.finiteSignedSum a sign = ∑ i : Fin n, ε i * (a i : ℤ) := by
      unfold MO515847.finiteSignedSum
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases hε i with hsign | hsign <;> simp [sign, hsign]
    exact ⟨sign, by simpa only [hsum, ← hd] using h⟩
  · rintro ⟨sign, h⟩
    let ε (i : Fin n) : ℤ := if sign i then 1 else -1
    have hε (i : Fin n) : ε i = -1 ∨ ε i = 1 := by
      cases hsign : sign i <;> simp [ε, hsign]
    have hsum : ∑ i : Fin n, ε i * (a i : ℤ) = MO515847.finiteSignedSum a sign := by
      unfold MO515847.finiteSignedSum
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases hsign : sign i <;> simp [ε, hsign]
    have hvalue : |MO515847.finiteSignedSum a sign| ∈ signedValues a n :=
      ⟨ε, hε, congrArg (fun d : ℤ ↦ |d|) hsum.symm⟩
    exact (csInf_le (signedValues_bddBelow a n) hvalue).trans h

def shift (a : ℕ → ℕ) (n : ℕ) : ℕ := a (n + 1)

private def oneBased (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => a n

/-- The term with index `n` divided by the sum through index `n - 1`. -/
noncomputable def sourceRatio (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  (a n : ℝ) / (∑ i ∈ range (n - 1), (a (i + 1) : ℝ))

private theorem eventually_add_one_iff (p : ℕ → Prop) :
    (∀ᶠ n in atTop, p (n + 1)) ↔ ∀ᶠ n in atTop, p n := by
  change (∀ᶠ n in map (fun i : ℕ ↦ i + 1) atTop, p n) ↔ _
  rw [map_add_atTop_eq_nat]

private theorem sourceRatio_bound_iff (a : ℕ → ℕ) :
    limsup (fun n ↦ (sourceRatio a n : EReal)) atTop < ((1 : ℝ) : EReal) ↔
      ∃ c : ℝ, c < 1 ∧ ∀ᶠ n in atTop,
        (shift a n : ℝ) / (MO515847.prefixSum (shift a) n : ℝ) ≤ c := by
  rw [ereal_limsup_lt_one_iff]
  refine exists_congr fun c ↦ and_congr Iff.rfl ?_
  rw [← eventually_add_one_iff (fun n ↦ sourceRatio a n ≤ c)]
  simp [sourceRatio, shift, MO515847.prefixSum, Nat.cast_sum]

private theorem distanceDivergence_iff (a : ℕ → ℕ) :
    (∀ spacing : ℝ, 1 < spacing → ∀ bound : ℝ, ∃ N : ℕ, ∀ n, N ≤ n →
      bound ≤ ∑ i ∈ range n, latticeMinimum spacing (a (i + 1) : ℝ)) ↔
    (∀ spacing : ℝ, 1 < spacing →
      Tendsto (fun n : ℕ ↦ ∑ i ∈ range n, MO515847.gridDist spacing (shift a i : ℝ))
        atTop atTop) :=
  forall_congr' fun spacing ↦ forall_congr' fun hspacing ↦ by
    simp only [tendsto_atTop, eventually_atTop, latticeMinimum_eq_gridDist hspacing, shift]

private theorem signedConclusion_iff (a : ℕ → ℕ) :
    (∃ N : ℕ, ∀ n, N ≤ n → signedMinimum (shift a) n ≤ 1) ↔
    (∀ᶠ n : ℕ in atTop, ∃ sign : Fin n → Bool, |MO515847.finiteSignedSum (shift a) sign| ≤ 1) := by
  simp only [eventually_atTop, signedMinimum_le_one_iff]

/-- The MathOverflow statement with one-based indices and its two minima. -/
def SourceConjecture : Prop :=
  ∀ a : ℕ → ℕ, (∀ n, 1 ≤ n → 0 < a n) →
    (∀ spacing : ℝ, 1 < spacing → ∀ bound : ℝ, ∃ N : ℕ, ∀ n, N ≤ n →
      bound ≤ ∑ i ∈ range n, latticeMinimum spacing (a (i + 1) : ℝ)) →
    limsup (fun n ↦ (sourceRatio a n : EReal)) atTop < ((1 : ℝ) : EReal) →
    ∃ N : ℕ, ∀ n, N ≤ n → signedMinimum (shift a) n ≤ 1

/-- The source statement and the statement selected by Comparator agree in both directions. -/
theorem sourceStatement_iff : SourceConjecture ↔ MO515847.Conjecture := by
  constructor
  · intro original a hpos hdistance hratio
    have hpositive (n : ℕ) (hn : 1 ≤ n) : 0 < oneBased a n := by
      cases n with
      | zero => omega
      | succ n => exact hpos n
    exact (signedConclusion_iff (oneBased a)).1
      (original (oneBased a) hpositive ((distanceDivergence_iff (oneBased a)).2 hdistance)
        ((sourceRatio_bound_iff (oneBased a)).2 hratio))
  · intro compared a hpos hdistance hratio
    have hpositive (n : ℕ) : 0 < shift a n := hpos (n + 1) (by omega)
    exact (signedConclusion_iff a).2
      (compared (shift a) hpositive ((distanceDivergence_iff a).1 hdistance)
        ((sourceRatio_bound_iff a).1 hratio))

/-- The checked counterexample refutes the statement as written at MathOverflow. -/
theorem source_disproof : ¬ SourceConjecture :=
  fun h ↦ MO515847.disproof (sourceStatement_iff.mp h)

private theorem natCast_no_eventual_bound (c : ℝ) :
    ¬ ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ c := by
  intro hc
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  obtain ⟨k, hk⟩ := exists_nat_gt c
  have hkmax : (k : ℝ) ≤ ((max N k : ℕ) : ℝ) := by exact_mod_cast le_max_right N k
  exact (not_lt_of_ge (hN (max N k) (le_max_left N k))) (hk.trans_le hkmax)

/-- The unbounded sequence of natural numbers exhibits the real-limsup pitfall. -/
theorem unbounded_ratio_regression :
    limsup (fun n : ℕ ↦ (n : ℝ)) atTop = 0 ∧
      ¬ (limsup (fun n : ℕ ↦ ((n : ℝ) : EReal)) atTop < ((1 : ℝ) : EReal)) := by
  have hempty : {c : ℝ | ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ c} = ∅ := by
    ext c
    change (∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ c) ↔ False
    exact iff_false_intro (natCast_no_eventual_bound c)
  refine ⟨by rw [Filter.limsup_eq, hempty, Real.sInf_empty], ?_⟩
  rw [ereal_limsup_lt_one_iff]
  exact fun ⟨c, _, hc⟩ ↦ natCast_no_eventual_bound c hc

end MO515847Audit

import Mathlib

/-!
# Kräuter's minimum positive permanent conjecture for sign matrices

Source: https://yair-lavi.com/mincs-list/conjecture-36/
Credit: @ShawnLi7777

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_minc_krauter_minimum_positive_sign_matrix_permanent

/-- The set of `n × n` sign matrices with entries in `{+1, -1}`. -/
def SignMatrices (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {A | ∀ i j, A i j = 1 ∨ A i j = -1}

/-- The minimum positive permanent over all `n × n` sign matrices. -/
noncomputable def minPositivePermanent (n : ℕ) : ℝ :=
  sInf ((fun A : Matrix (Fin n) (Fin n) ℝ => Matrix.permanent A) ''
    {A | A ∈ SignMatrices n ∧ 0 < Matrix.permanent A})

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      minPositivePermanent n = (2 : ℝ) ^ (n - Nat.log 2 (n + 1)) := by
  sorry

end OMA.S_minc_krauter_minimum_positive_sign_matrix_permanent

import Mathlib

/-!
# Minc's monotonicity conjecture for normalized minimum permanents

Source: https://yair-lavi.com/mincs-list/conjecture-6/
Credit: @ShawnLi7777

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_minc_normalized_minimum_permanent_monotonicity

/-- The set `Λ_v^k` of `v × v` `{0,1}`-matrices with every row and column sum equal to `k`. -/
def Lambda (v k : ℕ) : Set (Matrix (Fin v) (Fin v) ℝ) :=
  {A | (∀ i j, A i j = 0 ∨ A i j = 1) ∧
    (∀ i, ∑ j : Fin v, A i j = (k : ℝ)) ∧
    (∀ j, ∑ i : Fin v, A i j = (k : ℝ))}

/-- `per((1/k) A)` for a `v × v` matrix `A`. -/
noncomputable def normalizedPermanent {v : ℕ} (k : ℕ)
    (A : Matrix (Fin v) (Fin v) ℝ) : ℝ :=
  Matrix.permanent (fun i j => A i j / (k : ℝ))

/-- The normalized minimum permanent `m̃(v,k)`. -/
noncomputable def m (v k : ℕ) : ℝ :=
  sInf (normalizedPermanent k '' Lambda v k)

theorem main :
    ∀ v : ℕ, 2 ≤ v → ∀ k : ℕ, 1 ≤ k → k < v → m v (k + 1) ≤ m v k := by
  sorry

end OMA.S_minc_normalized_minimum_permanent_monotonicity

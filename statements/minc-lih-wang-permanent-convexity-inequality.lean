import Mathlib

/-!
# Lih-Wang half-segment permanent convexity inequality

Source: https://yair-lavi.com/mincs-list/conjecture-34/
Credit: @ShawnLi7777

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_minc_lih_wang_permanent_convexity_inequality

/-- The uniform `n × n` matrix `J_n` with every entry equal to `1 / n`. -/
noncomputable def J (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun _ _ => (n : ℝ)⁻¹

theorem main :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ A : Matrix (Fin n) (Fin n) ℝ,
        (∀ i j, 0 ≤ A i j) →
        (∀ i, ∑ j : Fin n, A i j = 1) →
        (∀ j, ∑ i : Fin n, A i j = 1) →
        ∀ α : ℝ, (1 / 2 : ℝ) ≤ α → α ≤ 1 →
          Matrix.permanent (α • J n + (1 - α) • A) ≤
            α * Matrix.permanent (J n) + (1 - α) * Matrix.permanent A := by
  sorry

end OMA.S_minc_lih_wang_permanent_convexity_inequality

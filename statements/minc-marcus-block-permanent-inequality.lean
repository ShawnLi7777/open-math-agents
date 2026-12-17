import Mathlib

/-!
# Marcus's block-permanent inequality for Hermitian positive semidefinite matrices

Source: https://yair-lavi.com/mincs-list/conjecture-9/
Credit: @ShawnLi7777

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_minc_marcus_block_permanent_inequality

open scoped ComplexOrder

/-- The contiguous `k × k` block `(i,j)` of an `(mk) × (mk)` matrix. -/
def block (m k : ℕ) (A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ)
    (i j : Fin m) : Matrix (Fin k) (Fin k) ℂ :=
  fun r s =>
    A ⟨i.1 * k + r.1, by
      have hlt : i.1 * k + r.1 < i.1 * k + k := Nat.add_lt_add_left r.2 _
      rw [← Nat.succ_mul] at hlt
      exact lt_of_lt_of_le hlt (Nat.mul_le_mul_right k (Nat.succ_le_of_lt i.2))⟩
      ⟨j.1 * k + s.1, by
      have hlt : j.1 * k + s.1 < j.1 * k + k := Nat.add_lt_add_left s.2 _
      rw [← Nat.succ_mul] at hlt
      exact lt_of_lt_of_le hlt (Nat.mul_le_mul_right k (Nat.succ_le_of_lt j.2))⟩

/-- The `m × m` matrix of block permanents `G_{i,j} = per(A_{i,j})`. -/
noncomputable def blockPermanent (m k : ℕ)
    (A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j => Matrix.permanent (block m k A i j)

theorem main :
    (∀ (m k : ℕ), 1 ≤ m → 1 ≤ k →
      ∀ A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ,
        A.PosSemidef →
        (Matrix.permanent (blockPermanent m k A)).re ≤
          (Matrix.permanent A).re) ∧
    (∀ (m k : ℕ), 1 ≤ m → 2 ≤ k →
      ∀ A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ,
        A.PosSemidef →
        (∀ i : Fin m, (block m k A i i).PosDef) →
        ((Matrix.permanent A).re =
            (Matrix.permanent (blockPermanent m k A)).re ↔
          ∀ i j : Fin m, i ≠ j → block m k A i j = 0)) := by
  sorry

end OMA.S_minc_marcus_block_permanent_inequality

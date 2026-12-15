import Mathlib

open scoped BigOperators ComplexOrder

/-- The unnormalized cross-sum over two permutation subgroups. -/
noncomputable def MalkounSingleTrivialSubgroup.crossSum {n : ℕ}
    (G K : Subgroup (Equiv.Perm (Fin n))) (H : Matrix (Fin n) (Fin n) ℂ) : ℂ := by
  classical
  exact ∑ σ : G, ∑ τ : K, ∏ i, H (σ.val i) (τ.val i)

/-- MathOverflow 456248, revision 8, Additional questions item 1. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G K : Subgroup (Equiv.Perm (Fin n))),
    (G = ⊥ ∨ K = ⊥) →
      ∃ c : ℝ, 0 < c ∧ ∀ H : Matrix (Fin n) (Fin n) ℂ,
        H.IsHermitian → H.PosSemidef →
          c * (∏ i, (H i i).re) ≤ (MalkounSingleTrivialSubgroup.crossSum G K H).re

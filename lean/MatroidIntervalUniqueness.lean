import MatroidInverseKL
import RankedIntervals

namespace BadalovMatroid
open BadalovIncidence
noncomputable section

variable {P : Type} [Finite P]

/-- Our rank layer contains exactly the genuine flats of the specified
Mathlib matroid with the specified Mathlib rank. -/
theorem mem_layer (M : Matroid P) (r : ℕ) (A : Set P) :
    A ∈ layer M r ↔ M.IsFlat A ∧ M.eRk A = (r : ℕ∞) := by
  classical
  unfold layer
  simp

/-- The interval predicate is precisely a comparable pair of actual flats
whose ranks differ by r. -/
theorem valid_iff (M : Matroid P) (b r : ℕ) (A B : Set P) :
    ValidInterval (layer M) (· ⊆ ·) b r A B ↔
      (M.IsFlat A ∧ M.eRk A = (b : ℕ∞)) ∧
      (M.IsFlat B ∧ M.eRk B = ((b+r : ℕ) : ℕ∞)) ∧ A ⊆ B := by
  simp only [ValidInterval, mem_layer]

/-- The interval from the closure of the empty set to the ground set is valid,
including for a finite matroid with loops. -/
theorem valid_full (M : Matroid P) :
    ValidInterval (layer M) (· ⊆ ·) 0 M.eRank.toNat (M.closure ∅) M.E := by
  apply (valid_iff ..).2
  have fin : M.eRank ≠ ⊤ := M.eRank_ne_top_iff.mpr inferInstance
  simp only [Nat.cast_zero, Nat.zero_add, M.eRk_closure_eq, M.eRk_empty,
    M.eRk_ground, ENat.natCast_toNat fin]
  exact ⟨⟨M.isFlat_closure _, trivial⟩,⟨M.ground_isFlat,trivial⟩,M.closure_subset_ground _⟩

/-- Given any candidate on this matroid satisfying the three defining conditions
on actual intervals of flats through rank five, its full-interval coefficient
is the exact `inverseCoeff` used by the counterexample. -/
theorem inverseCoeff_unique (M : Matroid P) (Q : IntervalFamily (Set P))
    (hQ : IsInverseOnIntervals (layer M) (· ⊆ ·) Q) (hr : M.eRank.toNat ≤ 5) (k : ℕ) :
    Q 0 M.eRank.toNat (M.closure ∅) M.E k = inverseCoeff M k :=
  inverseKL_unique_onIntervals (layer M) (· ⊆ ·) (fun _ _ _ h g => h.trans g) Q hQ
    M.eRank.toNat hr 0 (M.closure ∅) M.E (valid_full M) k

/-- Existence on genuine intervals of the same matroid. -/
theorem inverseCoeff_conditions (M : Matroid P) :
    IsInverseOnIntervals (layer M) (· ⊆ ·) (inverseKL (layer M) (zeta (· ⊆ ·))) :=
  inverseKL_onIntervals (layer M) (· ⊆ ·) (fun _ _ _ h g => h.trans g)

end
end BadalovMatroid

#print axioms BadalovMatroid.inverseCoeff_unique
#print axioms BadalovMatroid.inverseCoeff_conditions

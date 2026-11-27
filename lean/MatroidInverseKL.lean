import Conjectures.CaioloFerroniHosterFlags
import IntervalKL

namespace BadalovMatroid
open CaioloFerroniHoster BadalovIncidence Finset
open scoped Classical BigOperators
noncomputable section

/-- Enumerate exactly the actual flats of M of extended rank r. -/
def layer {P : Type} [Finite P] (M : Matroid P) (r : ℕ) : List (Set P) := by
  let T := {A : Set P // M.IsFlat A ∧ M.eRk A = (r : ℕ∞)}
  letI := Fintype.ofFinite T
  exact (Finset.univ : Finset T).toList.map Subtype.val

/-- The coefficient of the inverse Kazhdan–Lusztig polynomial, given by the
palindromic inverse-Z recurrence on the actual lattice of flats. Both the
rank and endpoints come from the Mathlib matroid. -/
def inverseCoeff {P : Type} [Finite P] (M : Matroid P) (k : ℕ) : ℤ :=
  inverseKL (layer M) (zeta (· ⊆ ·)) 0 M.eRank.toNat (M.closure ∅) M.E k

variable {F V X : Type} [Field F] [AddCommGroup V] [Module F V]
  [Finite V] [Finite X]

private theorem flag_eq_card (M : Matroid (Point F V X)) (s : List ℕ)
    (A : Set (Point F V X)) (hA : M.IsFlat A) :
    flag (layer M) (zeta (· ⊆ ·)) (M.closure ∅) A s =
      (Nat.card (FlatFlag M A s) : ℤ) := by
  classical
  induction s generalizing A with
  | nil =>
    have h : M.closure ∅ ⊆ A := (M.closure_subset_closure (Set.empty_subset A)).trans_eq hA.closure
    simp [flag, zeta, h, FlatFlag]
  | cons r s ih =>
    let := Fintype.ofFinite (RankedFlat M r)
    let := Fintype.ofFinite {B : RankedFlat M r // B.val ⊆ A}
    change _ = (Nat.card (Σ B : {B : RankedFlat M r // B.val ⊆ A}, FlatFlag M B.val.val s) : ℤ)
    rw [Nat.card_sigma, Nat.cast_sum]
    simp only [flag, layer, sumValues, List.map_map, Finset.sum_map_toList, Function.comp_apply]
    simp_rw [fun B : RankedFlat M r => ih B.val B.property.1]
    simp only [zeta, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    apply Finset.sum_subtype
    intro B
    simp

theorem inverseCoeff_eq (M : Matroid (Point F V X)) (hr : M.eRank = 5) (k : ℕ) :
    inverseCoeff M k = BadalovKL.coeff 5 k
      (fun s => (Nat.card (FlatFlag M M.E s.reverse) : ℤ)) := by
  rw [inverseCoeff, hr, ENat.toNat_ofNat, inverseKL_as_coeff _ _ _ _ _ _ _ (by decide)]
  congr 1
  funext s
  simpa using flag_eq_card M s.reverse M.E M.ground_isFlat

end
end BadalovMatroid

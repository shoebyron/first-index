import MobiusBridge
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Tactic

namespace BadalovIncidence
noncomputable section
open Finset
open scoped Classical

variable {α β : Type*} [Fintype α] [PartialOrder α] [LocallyFiniteOrder α]

omit [PartialOrder α] [LocallyFiniteOrder α] in
theorem sum_middle_ranks (b r : Nat) (hpos : 0 < r)
    (rank : α → Nat) (v : α → Int) :
    sumValues ((List.range r).drop 1) (fun t =>
      ∑ z : α, if rank z = b + t then v z else 0) =
      ∑ z : α, if b < rank z ∧ rank z < b+r then v z else 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [List.range_succ_eq_map]
  simp only [List.drop_succ_cons, List.drop_zero, sum_map]
  unfold sumValues
  rw [←List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : b < rank z
  · have iffEq (t : Nat) : rank z = b + t.succ ↔ t = rank z - b - 1 := by omega
    simp only [iffEq, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs <;> omega
  · have un (t : Nat) : rank z ≠ b+t.succ := by omega
    simp [un,hz]

private theorem mu_slices (rank : α → Nat) (hmono : StrictMono rank) (x y : α)
    (hxy : rank x < rank y) :
    IncidenceAlgebra.mu ℤ x y =
      -((if x ≤ y then 1 else 0) +
        ∑ z : α, if rank x < rank z ∧ rank z < rank y
          then IncidenceAlgebra.mu ℤ x z * (if z ≤ y then 1 else 0) else 0) := by
  have ne : x ≠ y := fun h => by simp [h] at hxy
  rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne ne]
  congr 1
  have fs : Ico x y = univ.filter (fun z => x ≤ z ∧ z < y) := by ext; simp
  rw [fs, Finset.sum_filter]
  have bottom : (if x ≤ y then 1 else 0 : ℤ) =
      ∑ z : α, if z=x then (if x ≤ y then 1 else 0 : ℤ) else 0 := by simp
  rw [bottom, ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hx : x=z
  · subst z
    simpa only [lt_irrefl, false_and, ite_false, ite_true, add_zero, le_refl, true_and,
      IncidenceAlgebra.mu_self] using
      (show (if x < y then (1:ℤ) else 0) = (if x ≤ y then 1 else 0) from
        if_congr (le_iff_lt_or_eq.trans (or_iff_left ne)).symm rfl rfl)
  · by_cases hz : z=y
    · subst z; simp [Ne.symm hx]
    · by_cases h1 : x ≤ z
      · by_cases h2 : z ≤ y
        · have l := hmono (lt_of_le_of_ne h1 hx)
          have u := hmono (lt_of_le_of_ne h2 hz)
          simp [h1,h2,lt_of_le_of_ne h2 hz,Ne.symm hx,l,u]
        · simp [h2,(show ¬z < y from fun h => h2 h.le),Ne.symm hx]
      · simp [h1, IncidenceAlgebra.apply_eq_zero_of_not_le h1,Ne.symm hx]

/-- The Hall-chain kernel specializes to Mathlib's existing incidence-algebra
Möbius function on a finite ranked partial order. The enumerator may store the
objects in a different ambient type; the layer hypothesis states that its sum
enumerates each object of the indicated rank once. -/
theorem mobius_eq_mathlib (rank : α → Nat) (hm : StrictMono rank)
    (val : α → β) (layer : Nat → List β) (edge : β → β → Int)
    (hedge : ∀ x y, edge (val x) (val y) = if x ≤ y then 1 else 0)
    (hlayer : ∀ n (f : β → Int), sumValues (layer n) f =
      ∑ z : α, if rank z = n then f (val z) else 0)
    (base r : Nat) (x y : α) (hx : rank x = base) (hy : rank y = base+r)
    (hr : r ≤ 5) :
    mobius layer edge base r (val x) (val y) = IncidenceAlgebra.mu ℤ x y := by
  induction r using Nat.strongRecOn generalizing base x y with
  | ind r ih =>
    by_cases h0 : r=0
    · subst r
      rw [mobius_rank_zero, hedge]
      by_cases he : x=y
      · simp [he]
      · have hle : ¬x≤y := fun h => by have := hm (lt_of_le_of_ne h he); omega
        simp [hle, IncidenceAlgebra.apply_eq_zero_of_not_le hle]
    · have pos : 0<r := by omega
      rw [mobius_recursion _ _ _ _ _ _ pos hr, hedge, mu_slices rank hm x y (by omega)]
      congr 2
      rw [hx, hy, ←sum_middle_ranks base r pos rank (fun z => IncidenceAlgebra.mu ℤ x z *
        (if z ≤ y then 1 else 0))]
      apply sum_congr
      intro t ht
      rw [hlayer]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : rank z = base+t
      · simp only [ite_eq_left hz]
        rw [hedge, ih t (List.mem_range.mp (List.mem_of_mem_drop ht)) base x z hx hz (by
          have := List.mem_range.mp (List.mem_of_mem_drop ht); omega)]
      · simp [hz]

#print axioms mobius_eq_mathlib
end
end BadalovIncidence

import MathlibMobius
import MatroidInverseKL

namespace BadalovMatroid
noncomputable section
open BadalovIncidence Finset
open scoped Classical
variable {P : Type} [Finite P] (M : Matroid P)

/-- All flats ordered by inclusion, a finite partial order. -/
abbrev FlatObject := {A : Set P // M.IsFlat A}
local instance : Fintype (FlatObject M) := Fintype.ofFinite _
local instance : LocallyFiniteOrder (FlatObject M) := Fintype.toLocallyFiniteOrder

theorem rank_strict_on_flats :
    StrictMono (fun A : FlatObject M => (M.eRk A.val).toNat) := by
  intro A B h
  have hA := M.isRkFinite_of_finite A.val.toFinite
  have hB := M.isRkFinite_of_finite B.val.toFinite
  apply ENat.natCast_lt_natCast.mp
  rw [ENat.natCast_toNat hA.eRk_lt_top.ne, ENat.natCast_toNat hB.eRk_lt_top.ne]
  refine lt_of_le_of_ne (M.eRk_mono h.le) ?_
  intro same
  exact h.ne (Subtype.ext (A.property.closure.symm.trans
    ((hA.closure_eq_closure_of_subset_of_eRk_ge_eRk h.le same.ge).trans B.property.closure)))

theorem flatten_layer_sum (n : Nat) (f : Set P → Int) :
    sumValues (layer M n) f = ∑ z : FlatObject M,
      if (M.eRk z.val).toNat = n then f z.val else 0 := by
  classical
  let T := {A : Set P // M.IsFlat A ∧ M.eRk A = (n : ℕ∞)}
  let S := {A : FlatObject M // M.eRk A.val = (n : ℕ∞)}
  let _ : Fintype T := Fintype.ofFinite T
  let _ : Fintype S := Fintype.ofFinite S
  have iffRank (z : FlatObject M) : (M.eRk z.val).toNat = n ↔ M.eRk z.val = (n:ℕ∞) := by
    have h := (M.isRkFinite_of_finite z.val.toFinite).eRk_lt_top.ne
    rw [←ENat.natCast_toNat h, ENat.toNat_natCast, Nat.cast_inj]
  simp only [layer, sumValues, List.map_map, Finset.sum_map_toList, Function.comp_apply,iffRank]
  rw [←Finset.sum_filter]
  change (∑ z : T, f z.val) = _
  have reps : ∑ z : T, f z.val = ∑ z : S, f z.val.val :=
    Fintype.sum_equiv (Equiv.subtypeSubtypeEquivSubtypeInter M.IsFlat
      (fun A => M.eRk A = (n:ℕ∞))).symm _ _ (fun _ => rfl)
  rw [reps]
  symm
  exact Finset.sum_subtype _ (fun _ => by simp) _

/-- In every interval of the actual lattice of flats of a finite matroid of
length at most five, the Möbius factor of the inverse-Z recurrence agrees
with Mathlib's canonical incidence-algebra Möbius function, including its
rank sign. This also holds for incomparable endpoints of the specified ranks. -/
theorem signedMu_eq_mathlib_on_flats (x y : FlatObject M) (base r : Nat)
    (hx : (M.eRk x.val).toNat = base) (hy : (M.eRk y.val).toNat = base+r)
    (hr : r ≤ 5) :
    signedMu (layer M) (zeta (· ⊆ ·)) base r x.val y.val =
      BadalovKL.paritySign r * IncidenceAlgebra.mu ℤ x y := by
  rw [signedMu_eq_twist]
  apply congrArg (BadalovKL.paritySign r * ·)
  convert! mobius_eq_mathlib _ (rank_strict_on_flats M) Subtype.val (layer M) (zeta (· ⊆ ·))
    (fun _ _ => rfl) (flatten_layer_sum M) base r x y hx hy hr using 4

#print axioms signedMu_eq_mathlib_on_flats
end
end BadalovMatroid

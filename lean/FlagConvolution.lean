import Lean.Elab.Tactic.Omega

namespace BadalovIncidence

/-- A sum over a finite enumerated rank layer. -/
def sumValues (xs : List α) (f : α → Int) : Int := (xs.map f).sum

theorem sum_congr {xs : List α} {f g : α → Int} (h : ∀ z ∈ xs, f z = g z) :
    sumValues xs f = sumValues xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumValues, List.map_cons, List.sum_cons] at *
    rw [h x (by simp), ih (fun z hz => h z (by simp [hz]))]

theorem sum_add (xs : List α) (f g : α → Int) :
    sumValues xs (fun x => f x + g x) = sumValues xs f + sumValues xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumValues, List.map_cons, List.sum_cons] at *
    omega

theorem sum_zero (xs : List α) : sumValues xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumValues, List.map_cons, List.sum_cons] at *
    omega

theorem sum_mul (xs : List α) (f : α → Int) (t : Int) :
    sumValues xs f * t = sumValues xs (fun x => f x * t) := by
  induction xs with
  | nil => simp [sumValues]
  | cons x xs ih =>
    simp only [sumValues, List.map_cons, List.sum_cons] at *
    rw [Int.add_mul, ih]

theorem mul_sum (xs : List α) (t : Int) (f : α → Int) :
    t * sumValues xs f = sumValues xs (fun x => t * f x) := by
  rw [Int.mul_comm, sum_mul]
  exact sum_congr (fun _ _ => Int.mul_comm ..)

theorem commute (xs : List α) (ys : List β) (f : α → β → Int) :
    sumValues xs (fun x => sumValues ys (f x)) =
      sumValues ys (fun y => sumValues xs (fun x => f x y)) := by
  induction xs with
  | nil => exact (sum_zero ys).symm
  | cons x xs ih =>
    change sumValues ys (f x) + sumValues xs _ = sumValues ys (fun y => f x y + sumValues xs _)
    rw [sum_add, ih]

/-- Indicator of the order relation. -/
noncomputable def zeta (le : α → α → Prop) (lo hi : α) : Int := by
  classical exact if le lo hi then 1 else 0

/-- The count of weakly nested flats in [lo,hi] with the prescribed descending
absolute ranks. Using strictly decreasing ranks gives strict chains. -/
def flag (layer : Nat → List α) (edge : α → α → Int) (lo hi : α) : List Nat → Int
  | [] => edge lo hi
  | t :: low => sumValues (layer t) (fun z => flag layer edge lo z low * edge z hi)

/-- Split a flag at its specified middle rank. The product counts a lower and
upper flag meeting at the *same* element, then sums over all middle elements. -/
theorem flag_split (layer : Nat → List α) (edge : α → α → Int)
    (lo hi : α) (t : Nat) (upper lower : List Nat) :
    flag layer edge lo hi (upper ++ t :: lower) =
      sumValues (layer t) (fun z => flag layer edge lo z lower * flag layer edge z hi upper) := by
  induction upper generalizing hi with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.cons_append, flag]
    calc
      _ = sumValues (layer r) (fun y => sumValues (layer t)
          (fun z => (flag layer edge lo z lower * flag layer edge z y rs) * edge y hi)) := by
        apply sum_congr; intro y _
        rw [ih, sum_mul]
      _ = sumValues (layer t) (fun z => sumValues (layer r)
          (fun y => (flag layer edge lo z lower * flag layer edge z y rs) * edge y hi)) :=
        commute .. 
      _ = _ := by
        apply sum_congr; intro z _
        rw [mul_sum]
        apply sum_congr; intro y _
        exact Int.mul_assoc .. 

#print axioms flag_split
end BadalovIncidence

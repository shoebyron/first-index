import IntervalKL

namespace BadalovIncidence
open BadalovKL

/-- Unsigned here refers to the absence of the extra rank twist: a chain of
length m contributes (-1)^m to the ordinary Möbius function. -/
def mobiusWord (w : List Nat) : Int := paritySign w.length

/-- The order indicator is represented by the chain with no internal flat. -/
def zetaWord (w : List Nat) : Int := if w.length ≤ 1 then 1 else 0

def mobius (layer : Nat → List α) (edge : α → α → Int)
    (base r : Nat) (x y : α) : Int :=
  eval layer edge base r x y mobiusWord

private def properMobiusZetaWord (w : List Nat) : Int :=
  sumValues (List.range w.length)
    (fun i => mobiusWord (w.take i) * zetaWord (w.drop i))

private theorem mobiusWord_cancel {r : Nat} (hp : 0 < r) (hr : r ≤ 5)
    {w : List Nat} (hw : w ∈ compositions r) :
    mobiusWord w + properMobiusZetaWord w = 0 := by
  have allW : (compositions r).all (fun w =>
      decide (mobiusWord w + properMobiusZetaWord w = 0)) = true := by
    have cs : r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
    rcases cs with h|h|h|h|h <;> subst r <;> decide
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp allW w hw

/-- The inverse of the order indicator sums to zero over every positive-rank
interval. In the contribution for a proper intermediate flat z, the lower
interval carries the ordinary Möbius number and the upper interval carries
the order indicator. The endpoint contribution is μ(x,y). -/
theorem mobius_zeta_pos (layer : Nat → List α) (edge : α → α → Int)
    (base r : Nat) (x y : α) (hp : 0 < r) (hr : r ≤ 5) :
    mobius layer edge base r x y +
      intervalConvolution layer edge base r x y (fun _ => mobiusWord) zetaWord = 0 := by
  rw [←cut_convolution _ _ _ _ _ _ hp hr]
  unfold mobius eval
  rw [←sum_add]
  calc
    _ = sumValues (compositions r) (fun _ => 0) := by
      apply sum_congr; intro w hw
      change mobiusWord w * _ + properMobiusZetaWord w * _ = 0
      rw [←Int.add_mul, mobiusWord_cancel hp hr hw, Int.zero_mul]
    _ = 0 := sum_zero _

private theorem paritySign_add (r s : Nat) :
    paritySign (r+s) = paritySign r * paritySign s := by
  unfold paritySign
  rw [Nat.add_mod]
  split <;> split <;> split <;> simp_all <;> omega

/-- The sign twist in the inverse-Z recurrence is exactly (-1)^r times
the ordinary Möbius function for each rank-r interval. -/
theorem signedMu_eq_twist (layer : Nat → List α) (edge : α → α → Int)
    (base r : Nat) (x y : α) :
    signedMu layer edge base r x y = paritySign r * mobius layer edge base r x y := by
  unfold signedMu mobius eval
  rw [mul_sum]
  apply sum_congr
  intro w hw
  rw [signedMobiusWord, paritySign_add, (mem_compositions_properties _ _ hw).1, mobiusWord,
    Int.mul_assoc]

/-- On the diagonal the Möbius number is the order indicator, equal to 1 at
every flat. -/
theorem mobius_rank_zero (layer : Nat → List α) (edge : α → α → Int)
    (base : Nat) (x y : α) :
    mobius layer edge base 0 x y = edge x y := by
  simp [mobius,eval,sumValues,compositions,mobiusWord,paritySign,wordVal,fromRank,flag]

/-- Evaluation of the one-jump kernel is the indicator of x ≤ y. -/
theorem zeta_evaluates (layer : Nat → List α) (edge : α → α → Int)
    (base r : Nat) (x y : α) (hr : r ≤ 5) :
    eval layer edge base r x y zetaWord = edge x y := by
  have cs : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
  rcases cs with h|h|h|h|h|h <;> subst r <;>
    simp [eval,compositions,zetaWord,wordVal,fromRank,flag,sumValues]

/-- The ordinary Möbius recursion, in its usual form: apart from the
left endpoint, sum the Möbius numbers of all proper lower intervals ending
at a flat below y. Specializing edge to an order indicator makes the
summand zero precisely when it lies outside the interval. -/
theorem mobius_recursion (layer : Nat → List α) (edge : α → α → Int)
    (base r : Nat) (x y : α) (hp : 0 < r) (hr : r ≤ 5) :
    mobius layer edge base r x y =
      -(edge x y + sumValues ((List.range r).drop 1) (fun t =>
        sumValues (layer (base+t)) (fun z =>
          mobius layer edge base t x z * edge z y))) := by
  have h := mobius_zeta_pos layer edge base r x y hp hr
  unfold intervalConvolution at h
  simp only [mobiusWord, List.length_nil, paritySign, Nat.zero_mod,
    ↓reduceIte, Int.one_mul, zeta_evaluates _ _ _ r _ _ hr] at h
  change mobius layer edge base r x y + (edge x y +
    sumValues ((List.range r).drop 1) (fun t => sumValues (layer (base+t))
      (fun z => mobius layer edge base t x z *
        eval layer edge (base+t) (r-t) z y zetaWord))) = 0 at h
  have termsEq : sumValues ((List.range r).drop 1) (fun t => sumValues (layer (base+t))
      (fun z => mobius layer edge base t x z * eval layer edge (base+t) (r-t) z y zetaWord)) =
      sumValues ((List.range r).drop 1) (fun t => sumValues (layer (base+t))
      (fun z => mobius layer edge base t x z * edge z y)) := by
    apply sum_congr; intro t _
    apply sum_congr; intro z _
    rw [zeta_evaluates _ _ _ _ _ _ (by omega)]
  rw [termsEq] at h
  omega

/-- Uniqueness for the ordinary interval Möbius function. Its rank-zero and
positive-rank equations determine it on every interval of rank at most five. -/
theorem mobius_unique (layer : Nat → List α) (edge : α → α → Int)
    (M : Nat → Nat → α → α → Int)
    (unit : ∀ base x y, M base 0 x y = edge x y)
    (recur : ∀ base r x y, 0 < r → r ≤ 5 →
      M base r x y = -(edge x y +
        sumValues ((List.range r).drop 1) (fun t =>
          sumValues (layer (base+t)) (fun z => M base t x z * edge z y))))
    (base r : Nat) (x y : α) (hr : r ≤ 5) :
    M base r x y = mobius layer edge base r x y := by
  induction r using Nat.strongRecOn generalizing x y base with
  | ind r ih =>
    by_cases zero : r = 0
    · subst r; rw [unit, mobius_rank_zero]
    · have pos : 0 < r := by omega
      rw [recur base r x y pos hr, mobius_recursion layer edge base r x y pos hr]
      congr 2
      apply sum_congr
      intro t ht
      apply sum_congr
      intro z _
      have lower : t < r := List.mem_range.mp (List.mem_of_mem_drop ht)
      rw [ih t lower base x z (by omega)]

#print axioms mobius_unique
#print axioms mobius_recursion
#print axioms mobius_zeta_pos
#print axioms signedMu_eq_twist
end BadalovIncidence

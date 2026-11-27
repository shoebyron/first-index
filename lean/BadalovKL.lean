import Lean.Elab.Tactic.Omega
/-!
The incidence algebra on ranked flags, in word coordinates. A word records the
successive positive jumps in rank along a chain, including the last jump to
the upper endpoint. Concatenating two words is incidence convolution, cut at
the rank reached by the first word. The sign-twisted Möbius coefficient of a
word w of total rank d is (-1)^(d + w.length), by the strict-chain formula.

Braden, Ferroni, Matherne and Nepal, *Inverse Kazhdan–Lusztig polynomials of
matroids under deletion*, Theorem 2.2, characterize the ordinary inverse KL
polynomial Q by Q=1 at rank zero, deg Q < rank/2 at positive rank, and
palindromicity of Y = sum_F Q(lower) (-1)^corank μ(upper) t^corank.
At a positive-rank interval, Q itself is the summand F=top. Each remaining
summand has an upper word containing at least one rank jump. The following
recursive coefficient pairs degrees k and r-k to recover Q.
-/
namespace BadalovKL

def paritySign (n : Nat) : Int := if n%2 = 0 then 1 else -1

/-- Proper ascending partial sums of the rank jumps. -/
def fromRank (a : Nat) : List Nat → List Nat
  | [] => []
  | [_] => []
  | g::h::t => (a+g) :: fromRank (a+g) (h::t)

def internalRanks := fromRank 0

theorem fromRank_add (a b : Nat) (w : List Nat) :
    fromRank (a+b) w = (fromRank b w).map (a+·) := by
  induction w generalizing a b with
  | nil => rfl
  | cons g gs ih =>
    cases gs with
    | nil => rfl
    | cons h t =>
      simp only [fromRank, List.map_cons, Nat.add_assoc]
      rw [ih]

theorem fromRank_offset (a : Nat) (w : List Nat) :
    fromRank a w = (internalRanks w).map (a+·) := by
  simpa only [Nat.add_zero,internalRanks] using fromRank_add a 0 w

/-- The characteristic function for each possible strict chain in the
signed Möbius kernel. All words here have rank equal to their sum. -/
def signedMobiusWord (w : List Nat) : Int := paritySign (w.sum+w.length)

/-- The proper-cut part of Y: at least one jump lies above the middle flat.
`q lo j` is the coefficient of degree j of the lower-interval Q on word lo.
Every prefix length below the length of `w` is one possible cut. -/
def properWord (q : List Nat → Nat → Int) (w : List Nat) (e : Nat) : Int :=
  ((List.range w.length).map (fun cut =>
    let lo := w.take cut
    let hi := w.drop cut
    if hi.sum ≤ e then q lo (e-hi.sum) * signedMobiusWord hi else 0)).sum

/-- Prefix recursion with word length as a fuel bound. The cut sums always
use strictly shorter prefixes. -/
def qDepth : Nat → List Nat → Nat → Int
  | 0, [], k => if k=0 then 1 else 0
  | 0, _::_, _ => 0
  | _+1, [], k => if k=0 then 1 else 0
  | n+1, g::gs, k =>
    let w := g::gs
    if 2*k < w.sum then
      properWord (qDepth n) w (w.sum-k) - properWord (qDepth n) w k
    else 0

/-- The coefficient of the given flag in inverse Kazhdan–Lusztig degree k. -/
def qWord (w : List Nat) (k : Nat) : Int := qDepth w.length w k

private theorem proper_congr {q q' : List Nat → Nat → Int} (w : List Nat) (e : Nat)
    (h : ∀ cut < w.length, ∀ j, q (w.take cut) j = q' (w.take cut) j) :
    properWord q w e = properWord q' w e := by
  unfold properWord
  congr 1
  apply List.map_congr_left
  intro i hi
  have hc := List.mem_range.mp hi
  dsimp only
  rw [h i hc]

private theorem q_stable (n : Nat) (w : List Nat) (h : w.length ≤ n) (k : Nat) :
    qDepth (n+1) w k = qDepth n w k := by
  induction n generalizing w k with
  | zero => cases w <;> simp_all [qDepth]
  | succ n ih =>
    cases w with
    | nil => rfl
    | cons g gs =>
      simp only [qDepth]
      split
      · congr 1
        all_goals
          apply proper_congr
          intro cut hc j
          apply ih
          simp only [List.length_take]
          omega
      · rfl

private theorem q_depth_eq {n : Nat} (w : List Nat) (h : w.length ≤ n) (k : Nat) :
    qDepth n w k = qWord w k := by
  induction n with
  | zero =>
    have hh : w.length = 0 := by omega
    simp [qWord,hh]
  | succ n ih =>
    by_cases h' : w.length ≤ n
    · rw [q_stable n w h' k]; exact ih h'
    · have : w.length = n+1 := by omega
      simp [qWord,this]

/-- The coefficient recursion with its exact cut range and no fuel parameter. -/
theorem qWord_recurrence (g : Nat) (gs : List Nat) (k : Nat) :
    qWord (g::gs) k = if 2*k < (g::gs).sum then
        properWord qWord (g::gs) ((g::gs).sum-k) - properWord qWord (g::gs) k
      else 0 := by
  unfold qWord
  simp only [List.length_cons, qDepth]
  split
  · congr 1
    all_goals
      apply proper_congr
      intro cut hc j
      apply q_depth_eq
      simp only [List.length_take, List.length_cons] at *
      omega
  · rfl

theorem qWord_base (k : Nat) : qWord [] k = if k=0 then 1 else 0 := rfl

theorem qWord_degree (g : Nat) (gs : List Nat) (k : Nat) (h : (g::gs).sum ≤ 2*k) :
    qWord (g::gs) k = 0 := by
  rw [qWord_recurrence]
  split <;> omega

/-- The coefficient function of Y in the usual defining recurrence. -/
def yWord (w : List Nat) (k : Nat) := qWord w k + properWord qWord w k

/-- The defining palindromicity holds word-by-word, hence after any flag count. -/
theorem yWord_palindromic (w : List Nat) (k : Nat) (h : k ≤ w.sum) :
    yWord w k = yWord w (w.sum-k) := by
  cases w with
  | nil =>
    have hh : k=0 := by simpa using h
    subst k
    rfl
  | cons g gs =>
    by_cases mid : 2*k = (g::gs).sum
    · have hd : (g::gs).sum-k = k := by omega
      rw [hd]
    · unfold yWord
      rw [qWord_recurrence g gs k, qWord_recurrence g gs ((g::gs).sum-k)]
      have back : (g::gs).sum-((g::gs).sum-k) = k := by omega
      rw [back]
      split <;> split <;> omega

/-- On the free flag basis, the characteristic equations determine Q uniquely.
They require a unit at rank zero, the degree bound at positive rank, and
palindromic coefficients of Y on every word. This proof uses induction on
word length, so it is valid independently of any particular rank-five data. -/
theorem unique_qWord (u : List Nat → Nat → Int)
    (unit : ∀ k, u [] k = if k=0 then 1 else 0)
    (degree : ∀ g gs k, (g::gs).sum ≤ 2*k → u (g::gs) k = 0)
    (pal : ∀ w k, k ≤ w.sum →
      u w k + properWord u w k = u w (w.sum-k) + properWord u w (w.sum-k))
    (w : List Nat) (k : Nat) : u w k = qWord w k := by
  have bounded (n : Nat) : ∀ w : List Nat, w.length ≤ n → ∀ k, u w k = qWord w k := by
    induction n with
    | zero =>
      intro w hw k
      cases w with
      | nil => exact (unit k).trans (qWord_base k).symm
      | cons g gs => simp at hw
    | succ n ih =>
      intro w hw k
      cases w with
      | nil => exact (unit k).trans (qWord_base k).symm
      | cons g gs =>
        let r := (g::gs).sum
        by_cases low : 2*k < r
        · have hc (e : Nat) : properWord u (g::gs) e = properWord qWord (g::gs) e := by
            apply proper_congr
            intro cut hcut j
            apply ih
            simp only [List.length_take, List.length_cons] at *
            omega
          have high : r ≤ 2*(r-k) := by omega
          have p := pal (g::gs) k (show k ≤ r by omega)
          change u (g::gs) k + properWord u (g::gs) k =
              u (g::gs) (r-k) + properWord u (g::gs) (r-k) at p
          rw [degree _ _ _ high, hc k, hc (r-k)] at p
          rw [qWord_recurrence]
          change u (g::gs) k = if 2*k < r then _ else _
          simp only [ite_eq_left low]
          change u (g::gs) k = properWord qWord (g::gs) (r-k) - properWord qWord (g::gs) k
          omega
        · have high : r ≤ 2*k := by omega
          rw [degree _ _ _ high, qWord_degree _ _ _ high]
  exact bounded w.length w (Nat.le_refl _) k

/-- All positive compositions of n. Each word describes the ranks of a strict
chain in a length-n interval. At rank zero the empty chain is the unit. -/
def compositions : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (compositions n).flatMap (fun w =>
      match w with
      | [] => [[1]]
      | g::gs => [(g+1)::gs, 1::g::gs])

def terms (r k : Nat) : List (List Nat × Int) :=
  ((compositions r).map (fun w => (internalRanks w, qWord w k))).filter (fun t => t.2 ≠ 0)

def coeff (r k : Nat) (flag : List Nat → Int) : Int :=
  ((terms r k).map (fun p => p.2 * flag p.1)).sum


private theorem filtered_eval_eq (l : List (List Nat × Int)) (flag : List Nat → Int) :
    (((l.filter (fun t => t.2 ≠ 0)).map (fun p => p.2 * flag p.1)).sum) =
    (l.map (fun p => p.2 * flag p.1)).sum := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    by_cases h : hd.2=0 <;> simp_all

theorem coeff_eq_word_sum (r k : Nat) (flag : List Nat → Int) :
    coeff r k flag =
      ((compositions r).map (fun w => qWord w k * flag (internalRanks w))).sum := by
  rw [coeff, terms, filtered_eval_eq]
  simp [List.map_map, Function.comp_def]

/-- Every generated word has total rank r and strictly positive jumps. -/
theorem mem_compositions_properties (r : Nat) (w : List Nat) (hw : w ∈ compositions r) :
    w.sum = r ∧ ∀ i ∈ w, 0 < i := by
  induction r generalizing w with
  | zero =>
    simp [compositions] at hw
    subst w
    simp
  | succ n ih =>
    simp only [compositions, List.mem_flatMap] at hw
    obtain ⟨u, hu, h⟩ := hw
    have ⟨hs, hp⟩ := ih u hu
    cases u with
    | nil =>
      simp at h; subst w
      simp at hs
      simp [←hs]
    | cons i t =>
      simp at h
      rcases h with h|h <;> subst w
      · constructor
        · simp only [List.sum_cons] at hs ⊢
          omega
        · intro j hj
          rcases List.mem_cons.mp hj with hh|hh
          · omega
          · exact hp j (List.mem_cons_of_mem _ hh)
      · constructor
        · simp only [List.sum_cons] at hs ⊢
          omega
        · intro j hj
          rcases List.mem_cons.mp hj with hh|hh
          · omega
          · exact hp j hh

/-- Apply an arbitrary ranked flag count to the proper-cut contribution to Y. -/
def properCoeff (r k : Nat) (f : List Nat → Int) : Int :=
  ((compositions r).map (fun w => properWord qWord w k * f (internalRanks w))).sum

private theorem sum_dist (u v : α → Int) (xs : List α) :
    (xs.map (fun x => u x + v x)).sum = (xs.map u).sum + (xs.map v).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons,ih]; omega

/-- Evaluation of the defining palindromicity on flag counts. The proper
part of the incidence convolution cuts strictly below the upper endpoint. -/
theorem coeff_palindromic (r k : Nat) (hk : k ≤ r) (f : List Nat → Int) :
    coeff r k f + properCoeff r k f = coeff r (r-k) f + properCoeff r (r-k) f := by
  simp only [coeff_eq_word_sum, properCoeff]
  rw [←sum_dist, ←sum_dist]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  have hs := (mem_compositions_properties _ _ hw).1
  have h := yWord_palindromic w k (by omega)
  simp only [yWord, hs] at h
  simpa only [Int.add_mul] using congrArg (· * f (internalRanks w)) h

/-- Vanishing outside the strict inverse-KL half-degree bound. -/
theorem coeff_degree (r k : Nat) (hr : 0 < r) (hk : r ≤ 2*k) (f : List Nat → Int) :
    coeff r k f = 0 := by
  rw [coeff_eq_word_sum]
  have zeros : ((compositions r).map (fun w => qWord w k * f (internalRanks w))) =
      (compositions r).map (fun _ => (0:Int)) := by
    apply List.map_congr_left
    intro w hw
    have h := (mem_compositions_properties r w hw).1
    cases w with
    | nil => simp at h; omega
    | cons x xs => rw [qWord_degree _ _ _ (by omega),Int.zero_mul]
  rw [zeros]
  induction compositions r with
  | nil => rfl
  | cons x xs ih => simpa only [List.map_cons, List.sum_cons, Int.zero_add] using ih

/-- Rank-five degree 0, expanded from the defining recurrence. -/
theorem coeff_zero_rankFive (f : List Nat → Int) : coeff 5 0 f = 0
      + f []
      - f [1]
      - f [2]
      + f [1, 2]
      - f [3]
      + f [1, 3]
      + f [2, 3]
      - f [1, 2, 3]
      - f [4]
      + f [1, 4]
      + f [2, 4]
      - f [1, 2, 4]
      + f [3, 4]
      - f [1, 3, 4]
      - f [2, 3, 4]
      + f [1, 2, 3, 4] := by
  have weights : terms 5 0 = [([], 1), ([1], -1), ([2], -1), ([1, 2], 1), ([3], -1), ([1, 3], 1), ([2, 3], 1), ([1, 2, 3], -1), ([4], -1), ([1, 4], 1), ([2, 4], 1), ([1, 2, 4], -1), ([3, 4], 1), ([1, 3, 4], -1), ([2, 3, 4], -1), ([1, 2, 3, 4], 1)] := by decide
  simp [coeff,weights]
  <;> omega

/-- Rank-five degree 1, expanded from the defining recurrence. -/
theorem coeff_one_rankFive (f : List Nat → Int) : coeff 5 1 f = 0
      - f [1]
      + f [1, 2]
      + f [1, 3]
      - f [1, 2, 3]
      + f [4]
      - f [2, 4]
      - f [3, 4]
      + f [2, 3, 4] := by
  have weights : terms 5 1 = [([1], -1), ([1, 2], 1), ([1, 3], 1), ([1, 2, 3], -1), ([4], 1), ([2, 4], -1), ([3, 4], -1), ([2, 3, 4], 1)] := by decide
  simp [coeff,weights]
  <;> omega

/-- Rank-five degree 2, expanded from the defining recurrence. -/
theorem coeff_two_rankFive (f : List Nat → Int) : coeff 5 2 f = 0
      - f [2]
      + f [1, 2]
      + f [3]
      - f [2, 3]
      - f [1, 4]
      + f [2, 4] := by
  have weights : terms 5 2 = [([2], -1), ([1, 2], 1), ([3], 1), ([2, 3], -1), ([1, 4], -1), ([2, 4], 1)] := by decide
  simp [coeff,weights]
  <;> omega

end BadalovKL

import BadalovKL
import FlagConvolution

namespace BadalovIncidence
open BadalovKL

theorem sum_flat (xs : List α) (parts : α → List β) (f : β → Int) :
    sumValues (xs.flatMap parts) f = sumValues xs (fun x => sumValues (parts x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumValues, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at *
    rw [ih]

theorem sum_map (xs : List α) (g : α → β) (f : β → Int) :
    sumValues (xs.map g) f = sumValues xs (fun x => f (g x)) := by
  simp only [sumValues, List.map_map]; rfl

theorem sum_perm {xs ys : List α} (h : xs.Perm ys) (f : α → Int) :
    sumValues xs f = sumValues ys f := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [sumValues,List.map_cons,List.sum_cons] at *; rw [ih]
  | swap => simp only [sumValues,List.map_cons,List.sum_cons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

private theorem fromRank_app (u v : List Nat) (hu : u ≠ []) (hv : v ≠ []) (a : Nat) :
    fromRank a (u++v) = fromRank a u ++ (a+u.sum) :: fromRank (a+u.sum) v := by
  induction u generalizing a with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases v with
      | nil => contradiction
      | cons z zs => simp [fromRank]
    | cons z zs =>
      simp only [List.cons_append,fromRank,List.sum_cons]
      congr 1
      simpa only [List.cons_append, List.sum_cons, Nat.add_assoc] using ih (by simp) (a+x)

def wordVal (layer : Nat → List α) (edge : α → α → Int)
    (base : Nat) (x y : α) (w : List Nat) : Int :=
  flag layer edge x y (fromRank base w).reverse

theorem wordVal_append (layer : Nat → List α) (edge : α → α → Int)
    (base : Nat) (x y : α) (u v : List Nat) (hu : u ≠ []) (hv : v ≠ []) :
    wordVal layer edge base x y (u++v) =
      sumValues (layer (base+u.sum)) (fun z =>
        wordVal layer edge base x z u * wordVal layer edge (base+u.sum) z y v) := by
  unfold wordVal
  rw [fromRank_app u v hu hv base]
  simp only [List.reverse_append,List.reverse_cons,List.append_assoc,List.cons_append,
    List.nil_append]
  exact flag_split ..

/-- The coefficient of an interval function expressed in the rank-jump basis. -/
def eval (layer : Nat → List α) (edge : α → α → Int) (base r : Nat)
    (x y : α) (weight : List Nat → Int) : Int :=
  sumValues (compositions r) fun w => weight w * wordVal layer edge base x y w

private abbrev WordPair := List Nat × List Nat

private def byWord (r : Nat) : List WordPair :=
  (compositions r).flatMap (fun w => (List.range w.length).map (fun i => (w.take i,w.drop i)))

private def midRanks (r : Nat) := ((List.range r).drop 1)

private def byRank (r : Nat) : List WordPair :=
  (compositions r).map (fun v => ([],v)) ++ (midRanks r).flatMap (fun t =>
    (compositions t).flatMap (fun u => (compositions (r-t)).map (fun v => (u,v))))

/-- Exhaustive bijection between cuts of words and pairs of shorter words in all
ranks required by a rank-five lattice. Only the finite indexing check uses decide. -/
private theorem reindex {r : Nat} (positive : 0<r) (hr : r≤5) : (byWord r).Perm (byRank r) := by
  have z : r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
  rcases z with h|h|h|h|h <;> subst r <;> decide

private theorem comp_sound : ∀ r w, w ∈ compositions r → w.sum=r ∧ (0<r → w≠[]) := by
  intro r
  induction r with
  | zero => intro w h; simp [compositions] at h; subst w; simp
  | succ r ih =>
    intro w hw
    obtain ⟨u,hu,hw⟩ := List.mem_flatMap.mp hw
    have h := (ih u hu).1
    cases u with
    | nil => simp at h; simp at hw; subst w; simp [←h]
    | cons g gs =>
      change g + gs.sum = r at h
      simp at hw; rcases hw with rfl|rfl <;> constructor
      · simp only [List.sum_cons]; omega
      · intro _; exact List.cons_ne_nil _ _
      · simp only [List.sum_cons]; omega
      · intro _; exact List.cons_ne_nil _ _

private theorem mid_bounds {r t : Nat} (h : t ∈ midRanks r) : 0<t ∧ t<r := by
  have hr : 0<r := by
    cases r with
    | zero => simp [midRanks] at h
    | succ => omega
  cases r with
  | zero => omega
  | succ r =>
    simp [midRanks,List.range_succ_eq_map] at h
    omega

private def cutValue (layer : Nat → List α) (edge : α → α → Int)
    (base : Nat) (x y : α) (p : WordPair) (value : WordPair → Int) :=
  value p * wordVal layer edge base x y (p.1++p.2)

theorem evaluate_cuts (layer : Nat → List α) (edge : α → α → Int)
    (base r : Nat) (x y : α) (weight : WordPair → Int) :
    eval layer edge base r x y (fun w => sumValues (List.range w.length)
      (fun i => weight (w.take i,w.drop i))) =
      sumValues (byWord r) (fun p => cutValue layer edge base x y p weight) := by
  unfold eval byWord
  rw [sum_flat]
  apply sum_congr; intro w _
  rw [sum_mul, sum_map]
  apply sum_congr; intro i _
  simp [cutValue]

/-- Actual proper interval convolution. The bottom element contributes the
first term separately; the other proper cuts are positive internal ranks.
The right factor may include a corank-dependent weight. -/
def intervalConvolution (layer : Nat → List α) (edge : α → α → Int)
    (base r : Nat) (x y : α) (L : Nat → List Nat → Int) (U : List Nat → Int) : Int :=
  L r [] * eval layer edge base r x y U +
    sumValues (midRanks r) (fun t => sumValues (layer (base+t)) (fun z =>
      eval layer edge base t x z (L (r-t)) * eval layer edge (base+t) (r-t) z y U))

private theorem sum_cart (xs : List α) (ys : List β) (f : α → Int) (g : β → Int) :
    sumValues xs (fun x => sumValues ys (fun y => f x * g y)) =
      sumValues xs f * sumValues ys g := by
  rw [sum_mul]; apply sum_congr; intro x _; exact (mul_sum ys _ g).symm

/-- Evaluation intertwines cuts of rank words with the usual incidence-algebra
sum over common middle flats. The proof uses no numerical matroid data. -/
theorem cut_convolution (layer : Nat → List α) (edge : α → α → Int)
    (base r : Nat) (x y : α) (hr0 : 0<r) (hr : r≤5)
    (L : Nat → List Nat → Int) (U : List Nat → Int) :
    eval layer edge base r x y (fun w => sumValues (List.range w.length)
      (fun i => L (w.drop i).sum (w.take i) * U (w.drop i))) =
      intervalConvolution layer edge base r x y L U := by
  have E := evaluate_cuts layer edge base r x y (fun p => L p.2.sum p.1 * U p.2)
  simp only at E
  rw [E, sum_perm (reindex hr0 hr)]
  unfold byRank intervalConvolution
  simp only [sumValues, List.map_append,List.sum_append]
  congr 1
  · change sumValues ((compositions r).map _) _ = L r [] * eval layer edge base r x y U
    rw [sum_map, eval, mul_sum]
    apply sum_congr; intro v hv
    have hs := (comp_sound r v hv).1
    simp only [cutValue,List.nil_append,hs]
    exact Int.mul_assoc .. 
  · change sumValues ((midRanks r).flatMap _) _ = sumValues (midRanks r) _
    rw [sum_flat]
    apply sum_congr; intro t ht
    obtain ⟨tp,tr⟩ := mid_bounds ht
    rw [sum_flat]
    calc
      _ = sumValues (compositions t) (fun u => sumValues (compositions (r-t)) (fun v =>
          sumValues (layer (base+t)) (fun z =>
            (L (r-t) u * wordVal layer edge base x z u) *
            (U v * wordVal layer edge (base+t) z y v)))) := by
        apply sum_congr; intro u hu
        obtain ⟨su,nu⟩ := comp_sound t u hu
        rw [sum_map]; apply sum_congr; intro v hv
        obtain ⟨sv,nv⟩ := comp_sound (r-t) v hv
        simp only [cutValue,sv]
        rw [wordVal_append layer edge base x y u v (nu tp) (nv (by omega)),su,mul_sum]
        apply sum_congr; intro z _
        simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
      _ = _ := by
        calc
          _ = sumValues (compositions t) (fun u => sumValues (layer (base+t)) (fun z =>
                sumValues (compositions (r-t)) (fun v =>
                (L (r-t) u * wordVal layer edge base x z u) *
                (U v * wordVal layer edge (base+t) z y v)))) := by
            apply sum_congr; intro u _; exact commute .. 
          _ = _ := by
            rw [commute]
            apply sum_congr; intro z _
            exact sum_cart .. 


/-- The signed Möbius number (-1)^rank μ(x,y), by Philip Hall's alternating
sum over strict chains. Each positive rank-gap sequence contributes one sign. -/
def signedMu (layer : Nat → List α) (edge : α → α → Int)
    (base r : Nat) (x y : α) : Int :=
  eval layer edge base r x y signedMobiusWord

/-- The part of the coefficient of the inverse Z-polynomial contributed by proper
flats. A rank-t pivot has a signed Möbius factor from its upper interval at
degree (r-t). Its lower interval supplies the complementary coefficient of Q. -/
def properY (layer : Nat → List α) (edge : α → α → Int)
    (base r : Nat) (x y : α) (k : Nat) (Q : Nat → α → Nat → Int) : Int :=
  (if k=r then signedMu layer edge base r x y else 0) +
    sumValues (midRanks r) (fun t => sumValues (layer (base+t)) (fun z =>
      (if r-t ≤ k then Q t z (k-(r-t)) else 0) *
        signedMu layer edge (base+t) (r-t) z y))

def qFlags (layer : Nat → List α) (edge : α → α → Int)
    (base r : Nat) (x y : α) (k : Nat) : Int :=
  eval layer edge base r x y (fun w => qWord w k)

private theorem eval_zero (layer : Nat → List α) (edge : α → α → Int)
    (base r : Nat) (x y : α) :
    eval layer edge base r x y (fun _ => 0) = 0 := by
  unfold eval; simp only [Int.zero_mul]; exact sum_zero _

theorem actual_proper_eq (layer : Nat → List α) (edge : α → α → Int)
    (base r : Nat) (x y : α) (hr0 : 0<r) (hr : r≤5) (k : Nat) :
    eval layer edge base r x y (fun w => properWord qWord w k) =
      properY layer edge base r x y k (fun t z j => qFlags layer edge base t x z j) := by
  let L := fun d w => if d≤k then qWord w (k-d) else 0
  calc
    _ = eval layer edge base r x y (fun w => sumValues (List.range w.length)
           (fun i => L (w.drop i).sum (w.take i) * signedMobiusWord (w.drop i))) := by
      unfold eval; apply sum_congr; intro w _; congr 1
      unfold properWord; change sumValues _ _ = sumValues _ _
      apply sum_congr; intro i _
      simp only [L]; split <;> simp
    _ = _ := by
      rw [cut_convolution _ _ _ _ _ _ hr0 hr (L:=L)] <;> skip
      unfold intervalConvolution properY
      congr 1
      · simp only [L, qWord_base]
        by_cases e : k=r
        · subst k; simp [signedMu]
        · by_cases h : r≤k
          · have hk : ¬k-r=0 := by omega
            simp [h,hk,e]
          · simp [h,e]
      · apply sum_congr; intro t _
        apply sum_congr; intro z _
        change eval layer edge base t x z (fun w => if r-t≤k then qWord w (k-(r-t)) else 0) * _ = _
        by_cases h : r-t ≤ k
        · simp [h,qFlags,signedMu]
        · simp [h,eval_zero]

/-- Canonical ordinary inverse-KL coefficients on intervals, using only pairs
of opposite coefficients in the palindromic inverse Z-polynomial. The rank-zero
base is 1 on an interval [x,x]. The depth bounds the strictly descending ranks
and disappears at the public endpoint 'inverseKL'. -/
def inverseStep (layer : Nat → List α) (edge : α → α → Int) :
    Nat → Nat → Nat → α → α → Nat → Int
  | 0, _, r, x,y,k => if r=0 ∧ k=0 then edge x y else 0
  | depth+1, base,r,x,y,k =>
      if r=0 then (if k=0 then edge x y else 0) else if 2*k<r then
        let Q := fun t z j => inverseStep layer edge depth base t x z j
        properY layer edge base r x y (r-k) Q - properY layer edge base r x y k Q
      else 0

def inverseKL (layer : Nat → List α) (edge : α → α → Int)
    (base r : Nat) (x y : α) (k : Nat) :=
  inverseStep layer edge r base r x y k

private theorem properY_congr (layer : Nat → List α) (edge : α → α → Int)
    (base r : Nat) (x y : α) (k : Nat) (Q Q' : Nat → α → Nat → Int)
    (h : ∀ t<r, ∀ z j, Q t z j=Q' t z j) :
    properY layer edge base r x y k Q = properY layer edge base r x y k Q' := by
  unfold properY; congr 1
  apply sum_congr; intro t ht
  apply sum_congr; intro z _
  rw [h t (mid_bounds ht).2]

private theorem flagValue_offset (layer : Nat → List α) (edge : α → α → Int)
    (base : Nat) (x y : α) (w : List Nat) :
    wordVal layer edge base x y w =
      flag layer edge x y (((internalRanks w).map (base+·)).reverse) := by
  rw [wordVal,fromRank_offset]

theorem qFlags_as_coeff (layer : Nat → List α) (edge : α → α → Int)
    (base r : Nat) (x y : α) (k : Nat) :
    qFlags layer edge base r x y k =
      coeff r k (fun s => flag layer edge x y ((s.map (base+·)).reverse)) := by
  rw [coeff_eq_word_sum]
  unfold qFlags eval sumValues
  simp only [flagValue_offset]

private theorem inverseStep_eq (layer : Nat → List α) (edge : α → α → Int)
    (depth base r : Nat) (x y : α) (k : Nat) (hr : r≤5) (bound : r≤depth) :
    inverseStep layer edge depth base r x y k = qFlags layer edge base r x y k := by
  induction depth generalizing x y k base r with
  | zero =>
    have er : r=0 := by omega
    subst r; simp [inverseStep,qFlags,eval,compositions,qWord_base,
      wordVal, fromRank,flag,sumValues]; split <;> simp_all
  | succ depth ih =>
    by_cases eq : r=0
    · subst r; simp [inverseStep,qFlags,eval,compositions,qWord_base,
        wordVal,fromRank,flag,sumValues]; split <;> simp_all
    · have positive : 0<r := by omega
      simp only [inverseStep, eq, ↓reduceIte]
      have congrP (e) : properY layer edge base r x y e
          (fun t z j => inverseStep layer edge depth base t x z j) =
          eval layer edge base r x y (fun w => properWord qWord w e) := by
        rw [actual_proper_eq _ _ _ _ _ _ positive hr]
        apply properY_congr; intro t ht z j
        exact ih _ _ x z j (by omega) (by omega)
      by_cases low : 2*k<r
      · simp only [low, ↓reduceIte]
        rw [congrP,congrP]
        have h := coeff_palindromic r k (by omega)
          (fun s => flag layer edge x y ((s.map (base+·)).reverse))
        rw [← qFlags_as_coeff, coeff_degree _ _ positive (by omega)] at h
        have pr (e) : properCoeff r e (fun s => flag layer edge x y ((s.map (base+·)).reverse)) =
            eval layer edge base r x y (fun w => properWord qWord w e) := by
          unfold properCoeff eval sumValues
          simp only [flagValue_offset]
        rw [pr,pr] at h
        omega
      · simp only [low, ↓reduceIte]
        rw [qFlags_as_coeff, coeff_degree _ _ positive (by omega)]

/-- This relates an actual sum over the intervals of the poset, defined
recursively without the specialized rank-five formulas, to the rank-word
coefficients used by the numerical witness. -/
theorem inverseKL_as_coeff (layer : Nat → List α) (edge : α → α → Int)
    (base r : Nat) (x y : α) (k : Nat) (hr : r≤5) :
    inverseKL layer edge base r x y k =
      coeff r k (fun s => flag layer edge x y ((s.map (base+·)).reverse)) :=
  (inverseStep_eq _ _ _ _ _ _ _ _ hr (Nat.le_refl _)).trans (qFlags_as_coeff ..)

/-- An interval-valued family of coefficients. The natural-number arguments
are the rank of the lower endpoint, the rank difference, and the degree. -/
abbrev IntervalFamily (α : Type u) := Nat → Nat → α → α → Nat → Int

/-- Coefficient of the inverse Z-polynomial on a positive-rank interval from
its lower-interval inverse KL polynomials. The top flat contributes Q itself. -/
def inverseZ (layer : Nat → List α) (edge : α → α → Int) (Q : IntervalFamily α)
    (base r : Nat) (x y : α) (k : Nat) : Int :=
  Q base r x y k + properY layer edge base r x y k (fun t z j => Q base t x z j)

/-- Coefficient form of the ordinary inverse KL characterization on every
interval through rank five (Braden–Ferroni–Matherne–Nepal, Theorem 2.2).
On rank-zero intervals the order indicator evaluates to one. -/
structure IsInverseKL (layer : Nat → List α) (edge : α → α → Int) (Q : IntervalFamily α) : Prop where
  rankZero : ∀ b x y k, Q b 0 x y k = if k=0 then edge x y else 0
  degree : ∀ b r x y k, 0<r → r≤5 → r≤2*k → Q b r x y k = 0
  palindromic : ∀ b r x y k, 0<r → r≤5 → k≤r →
    inverseZ layer edge Q b r x y k = inverseZ layer edge Q b r x y (r-k)

private theorem inverseKL_qFlags (layer : Nat → List α) (edge : α → α → Int)
    (b r : Nat) (x y : α) (k : Nat) (hr : r≤5) :
    inverseKL layer edge b r x y k = qFlags layer edge b r x y k :=
  inverseStep_eq _ _ _ _ _ _ _ _ hr (Nat.le_refl _)

private theorem actualProperCoeff (layer : Nat → List α) (edge : α → α → Int)
    (b r : Nat) (x y : α) (k : Nat) (hr0 : 0<r) (hr : r≤5) :
    properY layer edge b r x y k (fun t z j => inverseKL layer edge b t x z j) =
    properCoeff r k (fun s => flag layer edge x y ((s.map (b+·)).reverse)) := by
  calc
    _ = properY layer edge b r x y k (fun t z j => qFlags layer edge b t x z j) := by
      apply properY_congr; intro t ht z j
      exact inverseKL_qFlags _ _ _ _ _ _ _ (by omega)
    _ = _ := by
      rw [← actual_proper_eq _ _ _ _ _ _ hr0 hr]
      unfold properCoeff eval sumValues
      simp only [flagValue_offset]

theorem inverseKL_characterization (layer : Nat → List α) (edge : α → α → Int) :
    IsInverseKL layer edge (inverseKL layer edge) := by
  constructor
  · intro b x y k; simp [inverseKL,inverseStep]
  · intro b r x y k hr0 hr hk
    rw [inverseKL_as_coeff _ _ _ _ _ _ _ hr, coeff_degree _ _ hr0 hk]
  · intro b r x y k hr0 hr hk
    unfold inverseZ
    simp only [inverseKL_as_coeff _ _ b r x y _ hr, actualProperCoeff _ _ b r x y _ hr0 hr]
    exact coeff_palindromic r k hk _

/-- Any coefficient family with normalized rank zero, the strict half-degree
bound, and the inverse-Z palindromicity agrees on every interval through rank
five with the recursively constructed ordinary inverse KL polynomial. -/
theorem inverseKL_unique (layer : Nat → List α) (edge : α → α → Int)
    (Q : IntervalFamily α) (H : IsInverseKL layer edge Q) (r : Nat) (hr : r≤5)
    (b : Nat) (x y : α) (k : Nat) : Q b r x y k = inverseKL layer edge b r x y k := by
  have A := inverseKL_characterization layer edge
  induction r using Nat.strongRecOn generalizing b x y k with
  | ind r ih =>
    by_cases zero : r=0
    · subst r; rw [H.rankZero,A.rankZero]
    · have pos : 0<r := by omega
      by_cases high : r≤2*k
      · rw [H.degree _ _ _ _ _ pos hr high,A.degree _ _ _ _ _ pos hr high]
      · have congrP (e) : properY layer edge b r x y e (fun t z j => Q b t x z j) =
            properY layer edge b r x y e (fun t z j => inverseKL layer edge b t x z j) := by
          apply properY_congr; intro t ht z j
          exact ih t ht (by omega) b x z j
        have HP := H.palindromic b r x y k pos hr (by omega)
        have AP := A.palindromic b r x y k pos hr (by omega)
        unfold inverseZ at HP AP
        rw [congrP,congrP,H.degree b r x y (r-k) pos hr (by omega)] at HP
        rw [A.degree b r x y (r-k) pos hr (by omega)] at AP
        omega

#print axioms inverseKL_as_coeff
#print axioms inverseKL_unique
end BadalovIncidence

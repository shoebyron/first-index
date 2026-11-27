import MatroidMobius
import MatroidIntervalUniqueness

namespace BadalovMatroid
noncomputable section
open BadalovIncidence Finset
open scoped Classical
variable {P : Type} [Finite P] (M : Matroid P)

local instance : Fintype (FlatObject M) := Fintype.ofFinite _
local instance : LocallyFiniteOrder (FlatObject M) := Fintype.toLocallyFiniteOrder

abbrev flatRank (x : FlatObject M) : Nat := (M.eRk x.val).toNat

/-- The coefficient of t^k in the inverse-Z polynomial. This is one sum over
the actual closed interval of flats, written using Mathlib's Möbius function.
The lower-interval coefficient is taken in degree k minus the corank. -/
def publishedZ (Q : IntervalFamily (Set P)) (x y : FlatObject M) (k : Nat) : ℤ :=
  ∑ z ∈ Icc x y,
    let d := flatRank M y - flatRank M z
    if d ≤ k then
      Q (flatRank M x) (flatRank M z - flatRank M x) x.val z.val (k-d) *
        ((-1:ℤ)^d * IncidenceAlgebra.mu ℤ z y)
    else 0

private theorem paritySign_pow (n : Nat) : BadalovKL.paritySign n = (-1:ℤ)^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, ← ih]
    unfold BadalovKL.paritySign
    split_ifs <;> first | rfl | omega

private theorem split_flats (x y : FlatObject M) (hl : x < y) (v : FlatObject M → Int) :
    ∑ z ∈ Icc x y, v z = v y + (v x + (∑ z : FlatObject M,
      if flatRank M x < flatRank M z ∧ flatRank M z < flatRank M y then
        (if x ≤ z ∧ z ≤ y then v z else 0) else 0)) := by
  classical
  have fs : Icc x y = univ.filter (fun z => x ≤ z ∧ z ≤ y) := by ext; simp
  rw [fs,Finset.sum_filter]
  have topterm : v y = ∑ z : FlatObject M, if z=y then v z else 0 := by simp
  have lowterm : v x = ∑ z : FlatObject M, if z=x then v z else 0 := by simp
  conv_rhs => rw [topterm,lowterm,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  by_cases zx : z=x
  · subst z; simp [hl.ne,hl.le]
  · by_cases zy : z=y
    · subst z; simp [zx,hl.le]
    · by_cases h1 : x≤z
      · by_cases h2 : z≤y
        · have l := rank_strict_on_flats M (lt_of_le_of_ne h1 (Ne.symm zx))
          have u := rank_strict_on_flats M (lt_of_le_of_ne h2 zy)
          simp [zx,zy,h1,h2,show flatRank M x < flatRank M z from l,
            show flatRank M z < flatRank M y from u]
        · simp [zx,zy,h2]
      · simp [zx,zy,h1]

/-- The interval recurrence used to check coefficients agrees with the
one-sum published expression, for every candidate satisfying the diagonal
condition. No inverse-KL recurrence or palindromicity is assumed here. -/
theorem publishedZ_eq_intervalZ (Q : IntervalFamily (Set P))
    (diag : ∀ (x : FlatObject M) k, Q (flatRank M x) 0 x.val x.val k = if k=0 then 1 else 0)
    (x y : FlatObject M) (hxy : x<y) (k : Nat) (hr : flatRank M y - flatRank M x ≤ 5) :
    publishedZ M Q x y k = intervalZ (layer M) (· ⊆ ·) Q
      (flatRank M x) (flatRank M y-flatRank M x) x.val y.val k := by
  classical
  let b := flatRank M x
  let r := flatRank M y - b
  have rankLt : flatRank M x < flatRank M y := rank_strict_on_flats M hxy
  have hy : flatRank M y = b+r := by dsimp [b,r]; omega
  have hp : 0 < r := by dsimp [r,b]; omega
  let v := fun z : FlatObject M =>
    let d := flatRank M y - flatRank M z
    if d ≤ k then Q b (flatRank M z - b) x.val z.val (k-d) *
      ((-1:ℤ)^d * IncidenceAlgebra.mu ℤ z y) else 0
  change ∑ z ∈ Icc x y, v z = intervalZ (layer M) (· ⊆ ·) Q b r x.val y.val k
  rw [split_flats M x y hxy]
  unfold intervalZ intervalProper properY
  have topterm : v y = Q b r x.val y.val k := by simp [v,r]
  have botterm : v x = (if k=r then signedMu (layer M) (zeta (· ⊆ ·)) b r x.val y.val else 0) := by
    have mu := signedMu_eq_mathlib_on_flats M x y b r rfl hy hr
    rw [paritySign_pow] at mu
    simp only [v,show flatRank M x - b = 0 from Nat.sub_self _]
    change (if r ≤ k then Q b 0 x.val x.val (k-r) * _ else 0) = _ 
    rw [diag x]
    rw [mu]
    by_cases eq : k=r
    · subst k; simp [r,b]
    · by_cases le : r≤k
      · have ne0 : k-r≠0 := by omega
        simp [ne0,le,eq]
      · simp [le,eq]
  rw [topterm,botterm]
  congr 2
  rw [hy, ←sum_middle_ranks b r hp (flatRank M) (fun z =>
    if x ≤ z ∧ z ≤ y then v z else 0)]
  apply BadalovIncidence.sum_congr
  intro t ht
  have ht' : t<r := List.mem_range.mp (List.mem_of_mem_drop ht)
  rw [flatten_layer_sum]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : flatRank M z = b+t
  · simp only [show (M.eRk z.val).toNat = b+t from hz,ite_true]
    have gap : flatRank M y - flatRank M z = r-t := by omega
    have botgap : flatRank M z - b = t := by omega
    have mu := signedMu_eq_mathlib_on_flats M z y (b+t) (r-t) hz (by change flatRank M y = b+t+(r-t); omega) (by omega)
    rw [paritySign_pow] at mu
    change _ = (if r-t ≤ k then if x ≤ z ∧ z ≤ y then Q b t x.val z.val _ else 0 else 0) * _
    simp only [v,gap,botgap,mu]
    split_ifs <;> simp_all
  · simp only [hz,ite_false]

/-- The published defining equations through rank five. Every input is a flat of
M. The positive-rank degree bound and the symmetry of the single finite sum
are imposed only on genuine intervals. -/
structure PublishedConditions (Q : IntervalFamily (Set P)) : Prop where
  diagonal : ∀ (x : FlatObject M) k,
    Q (flatRank M x) 0 x.val x.val k = if k=0 then 1 else 0
  degree : ∀ (x y : FlatObject M) k, x<y → flatRank M y-flatRank M x≤5 →
    flatRank M y-flatRank M x≤2*k →
    Q (flatRank M x) (flatRank M y-flatRank M x) x.val y.val k = 0
  palindromic : ∀ (x y : FlatObject M) k, x<y → flatRank M y-flatRank M x≤5 →
    k≤flatRank M y-flatRank M x →
    publishedZ M Q x y k = publishedZ M Q x y (flatRank M y-flatRank M x-k)

private theorem valid_flat_pair (x y : FlatObject M) (hxy : x≤y) :
    ValidInterval (layer M) (· ⊆ ·) (flatRank M x) (flatRank M y-flatRank M x) x.val y.val := by
  have ranks := (rank_strict_on_flats M).monotone hxy
  change flatRank M x ≤ flatRank M y at ranks
  apply (valid_iff ..).2
  rw [Nat.add_sub_of_le ranks]
  exact ⟨⟨x.property,(ENat.natCast_toNat (M.isRkFinite_of_finite x.val.toFinite).eRk_lt_top.ne).symm⟩,
    ⟨y.property,(ENat.natCast_toNat (M.isRkFinite_of_finite y.val.toFinite).eRk_lt_top.ne).symm⟩,
    hxy⟩

theorem published_of_interval_conditions (Q : IntervalFamily (Set P))
    (H : IsInverseOnIntervals (layer M) (· ⊆ ·) Q) : PublishedConditions M Q := by
  have diag (x : FlatObject M) k : Q (flatRank M x) 0 x.val x.val k = if k=0 then 1 else 0 :=
    H.rankZero _ _ _ k (by simpa using valid_flat_pair M x x le_rfl)
  refine ⟨diag,?_,?_⟩
  · intro x y k hxy hr hk
    have h := rank_strict_on_flats M hxy
    change flatRank M x < flatRank M y at h
    exact H.degree _ _ _ _ _ (valid_flat_pair M x y hxy.le) (by omega) hr hk
  · intro x y k hxy hr hk
    have h := rank_strict_on_flats M hxy
    change flatRank M x < flatRank M y at h
    rw [publishedZ_eq_intervalZ M Q diag x y hxy _ hr, publishedZ_eq_intervalZ M Q diag x y hxy _ hr]
    exact H.palindromic _ _ _ _ _ (valid_flat_pair M x y hxy.le) (by omega) hr hk

theorem interval_conditions_of_published (Q : IntervalFamily (Set P))
    (H : PublishedConditions M Q) : IsInverseOnIntervals (layer M) (· ⊆ ·) Q := by
  have unpack (b r : Nat) (a c : Set P) (v : ValidInterval (layer M) (· ⊆ ·) b r a c) :
      ∃ x y : FlatObject M, x.val=a ∧ y.val=c ∧ x≤y ∧ flatRank M x=b ∧ flatRank M y=b+r := by
    obtain ⟨⟨ha, h₁⟩, ⟨hc,h₂⟩, h⟩ := (valid_iff ..).1 v
    exact ⟨⟨a,ha⟩,⟨c,hc⟩,rfl,rfl,h,by simp only [flatRank,h₁,ENat.toNat_natCast],by simp only [flatRank,h₂,ENat.toNat_natCast]⟩
  constructor
  · intro b a c k v
    obtain ⟨x,y,rfl,rfl,h,hl,hu⟩ := unpack _ _ _ _ v
    have eq : x=y := by
      by_contra ne
      have l := rank_strict_on_flats M (lt_of_le_of_ne h ne)
      change flatRank M x < flatRank M y at l
      omega
    subst y; subst b
    exact H.diagonal x k
  · intro b r a c k v pos hr hk
    obtain ⟨x,y,rfl,rfl,h,hl,hu⟩ := unpack _ _ _ _ v
    have gap : flatRank M y-flatRank M x=r := by omega
    have lt : x<y := lt_of_le_of_ne h (fun eq => by rw [eq] at hl; omega)
    simpa only [hl,hu,Nat.add_sub_cancel_left] using H.degree x y k lt (by omega) (by omega)
  · intro b r a c k v pos hr hk
    obtain ⟨x,y,rfl,rfl,h,hl,hu⟩ := unpack _ _ _ _ v
    have gap : flatRank M y-flatRank M x=r := by omega
    have lt : x<y := lt_of_le_of_ne h (fun eq => by rw [eq] at hl; omega)
    have defEq (j : Nat) := publishedZ_eq_intervalZ M Q H.diagonal x y lt j (by omega)
    have sym := H.palindromic x y k lt (by omega) (by omega)
    rw [defEq,defEq] at sym
    simpa only [hl,hu,Nat.add_sub_cancel_left] using sym

/-- The computed inverse polynomial satisfies the literal published equations,
with Mathlib's interval, Mathlib's matroid rank, and Mathlib's Möbius function. -/
theorem inverseCoeff_published_conditions :
    PublishedConditions M (inverseKL (layer M) (zeta (· ⊆ ·))) :=
  published_of_interval_conditions M _ (inverseCoeff_conditions M)

/-- For a finite matroid of rank at most five, every solution to those
published equations gives the same full-interval coefficients used by the
counterexample. -/
theorem inverseCoeff_unique_published (Q : IntervalFamily (Set P))
    (H : PublishedConditions M Q) (hr : M.eRank.toNat≤5) (k : Nat) :
    Q 0 M.eRank.toNat (M.closure ∅) M.E k = inverseCoeff M k :=
  inverseCoeff_unique M Q (interval_conditions_of_published M Q H) hr k

#print axioms publishedZ_eq_intervalZ
#print axioms inverseCoeff_published_conditions
#print axioms inverseCoeff_unique_published
end
end BadalovMatroid

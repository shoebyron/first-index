import IntervalKL

namespace BadalovIncidence
open BadalovKL

/-- Both endpoints are actual elements of the specified layers, and are comparable. -/
def ValidInterval (layer : Nat → List α) (le : α → α → Prop)
    (b r : Nat) (x y : α) : Prop := x ∈ layer b ∧ y ∈ layer (b+r) ∧ le x y

private theorem flag_outside (layer : Nat → List α) (le : α → α → Prop)
    (trans : ∀ x y z, le x y → le y z → le x z) (x y : α) (s : List Nat)
    (outside : ¬le x y) : flag layer (zeta le) x y s = 0 := by
  classical
  induction s generalizing y with
  | nil => simp [flag,zeta,outside]
  | cons t s ih =>
    unfold flag
    calc
      _ = sumValues (layer t) (fun _ => 0) := by
        apply sum_congr; intro z _
        by_cases hy : le z y
        · have hn : ¬le x z := fun hx => outside (trans x z y hx hy)
          simp [ih z hn]
        · simp [zeta,hy]
      _ = _ := sum_zero _

/-- Every rank-word incidence function vanishes off the order relation. -/
theorem eval_outside (layer : Nat → List α) (le : α → α → Prop)
    (trans : ∀ x y z, le x y → le y z → le x z) (b r : Nat) (x y : α)
    (outside : ¬le x y) (weight : List Nat → Int) :
    eval layer (zeta le) b r x y weight = 0 := by
  unfold eval
  calc
    _ = sumValues (compositions r) (fun _ => 0) := by
      apply sum_congr; intro w _
      simp [wordVal,flag_outside layer le trans x y _ outside]
    _ = 0 := sum_zero _

/-- The proper part of the published inverse-Z sum, evaluated using candidate
coefficients only on flats between the actual endpoints. The top-flat term is
added in `intervalZ`. -/
noncomputable def intervalProper (layer : Nat → List α) (le : α → α → Prop)
    (Q : IntervalFamily α) (b r : Nat) (x y : α) (k : Nat) : Int := by
  classical exact properY layer (zeta le) b r x y k (fun t z j =>
    if le x z ∧ le z y then Q b t x z j else 0)

noncomputable def intervalZ (layer : Nat → List α) (le : α → α → Prop)
    (Q : IntervalFamily α) (b r : Nat) (x y : α) (k : Nat) : Int :=
  Q b r x y k + intervalProper layer le Q b r x y k

private theorem intervalZ_inverse (layer : Nat → List α) (le : α → α → Prop)
    (trans : ∀ x y z, le x y → le y z → le x z) (b r : Nat) (x y : α) (k : Nat) (hr : r≤5) :
    intervalZ layer le (inverseKL layer (zeta le)) b r x y k =
      inverseZ layer (zeta le) (inverseKL layer (zeta le)) b r x y k := by
  classical
  unfold intervalZ inverseZ intervalProper properY
  congr 2
  apply sum_congr; intro t ht
  have lower : t<r := List.mem_range.mp (List.mem_of_mem_drop ht)
  apply sum_congr; intro z _
  by_cases hy : le z y
  · by_cases hx : le x z
    · simp [hx,hy]
    · have v : inverseKL layer (zeta le) b t x z (k-(r-t)) = 0 := by
        rw [inverseKL_as_coeff _ _ _ _ _ _ _ (by omega), ←qFlags_as_coeff]
        exact eval_outside layer le trans b t x z hx _
      simp [hx,v]
  · have v : signedMu layer (zeta le) (b+t) (r-t) z y = 0 :=
      eval_outside layer le trans (b+t) (r-t) z y hy _
    simp [v]

/-- The exact coefficient conditions, tested only on genuine comparable intervals.
The candidate can have arbitrary values for nonexistent intervals. -/
structure IsInverseOnIntervals (layer : Nat → List α) (le : α → α → Prop)
    (Q : IntervalFamily α) : Prop where
  rankZero : ∀ b x y k, ValidInterval layer le b 0 x y →
    Q b 0 x y k = if k=0 then 1 else 0
  degree : ∀ b r x y k, ValidInterval layer le b r x y → 0<r → r≤5 → r≤2*k → Q b r x y k = 0
  palindromic : ∀ b r x y k, ValidInterval layer le b r x y → 0<r → r≤5 → k≤r →
    intervalZ layer le Q b r x y k = intervalZ layer le Q b r x y (r-k)

theorem inverseKL_onIntervals (layer : Nat → List α) (le : α → α → Prop)
    (trans : ∀ x y z, le x y → le y z → le x z) :
    IsInverseOnIntervals layer le (inverseKL layer (zeta le)) := by
  classical
  have H := inverseKL_characterization layer (zeta le)
  constructor
  · intro b x y k valid; rw [H.rankZero]; simp [zeta,valid.2.2]
  · intro b r x y k _ hp hr hk; exact H.degree _ _ _ _ _ hp hr hk
  · intro b r x y k _ hp hr hk
    rw [intervalZ_inverse _ _ trans _ _ _ _ _ hr,intervalZ_inverse _ _ trans _ _ _ _ _ hr]
    exact H.palindromic _ _ _ _ _ hp hr hk

/-- Uniqueness on real intervals through rank five. The hypothesis requires
no facts about endpoints at the wrong rank or about incomparable endpoints. -/
theorem inverseKL_unique_onIntervals (layer : Nat → List α) (le : α → α → Prop)
    (trans : ∀ x y z, le x y → le y z → le x z) (Q : IntervalFamily α)
    (H : IsInverseOnIntervals layer le Q) (r : Nat) (hr : r≤5) (b : Nat) (x y : α)
    (valid : ValidInterval layer le b r x y) (k : Nat) :
    Q b r x y k = inverseKL layer (zeta le) b r x y k := by
  classical
  have A := inverseKL_onIntervals layer le trans
  induction r using Nat.strongRecOn generalizing b x y k with
  | ind r ih =>
    by_cases zero : r=0
    · subst r; rw [H.rankZero _ _ _ _ valid,A.rankZero _ _ _ _ valid]
    · have pos : 0<r := by omega
      by_cases high : r≤2*k
      · rw [H.degree _ _ _ _ _ valid pos hr high,A.degree _ _ _ _ _ valid pos hr high]
      · have congrP (e) : intervalProper layer le Q b r x y e =
            intervalProper layer le (inverseKL layer (zeta le)) b r x y e := by
          unfold intervalProper properY
          congr 1
          apply sum_congr; intro t ht
          have lower : t<r := List.mem_range.mp (List.mem_of_mem_drop ht)
          apply sum_congr; intro z hz
          by_cases includeZ : le x z ∧ le z y
          · have vz : ValidInterval layer le b t x z := ⟨valid.1,hz,includeZ.1⟩
            simp only [includeZ,ih t lower (by omega) b x z vz]
          · simp only [includeZ, ↓reduceIte]
        have HP := H.palindromic b r x y k valid pos hr (by omega)
        have AP := A.palindromic b r x y k valid pos hr (by omega)
        unfold intervalZ at HP AP
        rw [congrP,congrP,H.degree b r x y (r-k) valid pos hr (by omega)] at HP
        rw [A.degree b r x y (r-k) valid pos hr (by omega)] at AP
        omega

/-- The inverse-Z coefficient vanishes above the interval rank. Together with
palindromicity in degrees 0 through r, this gives the entire polynomial
symmetry, including its support bound. -/
theorem intervalZ_above_rank (layer : Nat → List α) (le : α → α → Prop)
    (Q : IntervalFamily α) (H : IsInverseOnIntervals layer le Q)
    (b r : Nat) (x y : α) (valid : ValidInterval layer le b r x y)
    (hp : 0<r) (hr : r≤5) (k : Nat) (hk : r<k) : intervalZ layer le Q b r x y k = 0 := by
  classical
  unfold intervalZ intervalProper properY
  have ne : k≠r := by omega
  simp only [H.degree b r x y k valid hp hr (by omega),ne,↓reduceIte,Int.zero_add]
  calc
    _ = sumValues ((List.range r).drop 1) (fun _ => 0) := by
      apply sum_congr; intro t ht
      have lower : t<r := List.mem_range.mp (List.mem_of_mem_drop ht)
      have positive : 0<t := by
        change t ∈ (List.range r).drop 1 at ht
        cases r with
        | zero => omega
        | succ r => simp [List.range_succ_eq_map] at ht; omega
      calc
        _ = sumValues (layer (b+t)) (fun _ => 0) := by
          apply sum_congr; intro z hz
          by_cases includeZ : le x z ∧ le z y
          · have vz : ValidInterval layer le b t x z := ⟨valid.1,hz,includeZ.1⟩
            have v := H.degree b t x z (k-(r-t)) vz positive (by omega) (by omega)
            simp [includeZ,v]
          · simp [includeZ]
        _ = _ := sum_zero _
    _ = _ := sum_zero _

#print axioms intervalZ_above_rank
#print axioms inverseKL_onIntervals
#print axioms inverseKL_unique_onIntervals
end BadalovIncidence

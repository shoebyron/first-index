import MatroidRatio
import MatroidPublishedZ
import QuadraticConsequence
import RankedIntervals

/-! The question of Section 8 of arXiv:2609.13417, stated using Mathlib's
polynomial degree and coefficient operations. The inverse KL recurrence and
its identification with the published characterization are in the imported project. -/
namespace FirstIndex
open BadalovMatroid Polynomial
noncomputable section

/-- The integer polynomial obtained by assembling the coefficients of the
ordinary inverse KL recurrence on the actual flats of M. -/
def ordinaryInverseKL {P : Type} [Finite P] (M : Matroid P) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (M.eRank.toNat + 1), Polynomial.monomial k (inverseCoeff M k)

theorem coeff_eq {P : Type} [Finite P] (M : Matroid P) (k : ℕ) (hk : k ≤ M.eRank.toNat) :
    (ordinaryInverseKL M).coeff k = inverseCoeff M k := by
  classical
  simp [ordinaryInverseKL, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hk]

/-- Ranks below five cannot supply a polynomial of degree two. -/
theorem small_rank {P : Type} [Finite P] (M : Matroid P) (hr : M.eRank.toNat ≤ 4) :
    (ordinaryInverseKL M).natDegree ≤ 1 := by
  classical
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  by_cases h : k ≤ M.eRank.toNat
  · rw [coeff_eq M k h]
    exact (BadalovIncidence.inverseKL_characterization _ _).degree
      0 M.eRank.toNat (M.closure ∅) M.E k (by omega) (by omega) (by omega)
  · simp [ordinaryInverseKL, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, h]

/-- The proposed inequality on all finite loopless matroids with degree at least two. -/
def UniversalFirstIndex : Prop :=
  ∀ (P : Type) [Finite P] (M : Matroid P), M.Loopless →
    2 ≤ (ordinaryInverseKL M).natDegree →
    (ordinaryInverseKL M).coeff 1 ^ 2 ≥
      (ordinaryInverseKL M).coeff 0 * (ordinaryInverseKL M).coeff 2

theorem counterexample :
    ∃ (P : Type) (_ : Finite P) (M : Matroid P),
      M.Loopless ∧ M.eRank = 5 ∧ (ordinaryInverseKL M).natDegree = 2 ∧
      0 < (ordinaryInverseKL M).coeff 2 ∧
      (ordinaryInverseKL M).coeff 1 ^ 2 <
        (ordinaryInverseKL M).coeff 0 * (ordinaryInverseKL M).coeff 2 := by
  obtain ⟨F,K,iF,iK,sF,sK,alg,M,_,hS,hr,_,_,_,_,h0,h1,h2,hc,hd⟩ := BadalovMatroid.q17
  refine ⟨_,inferInstance,M,?_,hr,?_,?_,?_⟩
  · apply Matroid.loopless_iff_forall_isNonloop.mpr
    intro e _
    apply Matroid.indep_singleton.mp
    simpa using hS {e} (by simp)
  · have hc2 : (ordinaryInverseKL M).coeff 2 ≠ 0 := by
      rw [coeff_eq _ _ (by simp [hr]), h2]; decide
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero _ hc2
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    by_cases small : k ≤ M.eRank.toNat
    · rw [coeff_eq M k small]
      unfold inverseCoeff
      rw [hr, ENat.toNat_ofNat]
      exact (BadalovIncidence.inverseKL_characterization _ _).degree 0 5 _ _ k (by decide) (by decide) (by omega)
    · classical
      simp [ordinaryInverseKL, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, small]
  · simpa only [coeff_eq M _ (show 2 ≤ M.eRank.toNat by simp [hr])] using hc
  · simpa only [coeff_eq M _ (show 1 ≤ M.eRank.toNat by simp [hr]),
      coeff_eq M _ (show 0 ≤ M.eRank.toNat by omega),
      coeff_eq M _ (show 2 ≤ M.eRank.toNat by simp [hr])] using hd

theorem universalFirstIndex_false : ¬ UniversalFirstIndex := by
  intro H
  obtain ⟨P,fin,M,hL,_,hdeg,_,hlt⟩ := counterexample
  exact (not_le_of_gt hlt) (H P M hL hdeg.ge)

/-- On this same matroid, *every* family satisfying the published equations
on genuine intervals of flats gives a positive quadratic coefficient and the
strict first-index failure. Existence of such a family is included. -/
theorem failure_for_every_published_solution :
    ∃ (P : Type) (_ : Finite P) (M : Matroid P),
      M.Loopless ∧ M.eRank = 5 ∧
      (∃ Q, PublishedConditions M Q) ∧
      ∀ Q, PublishedConditions M Q →
        let c := Q 0 M.eRank.toNat (M.closure ∅) M.E
        0 < c 2 ∧ c 1 ^ 2 < c 0 * c 2 := by
  obtain ⟨P,fin,M,hL,hr,_,hc,hd⟩ := counterexample
  refine ⟨P,fin,M,hL,hr,⟨_,inverseCoeff_published_conditions M⟩,?_⟩
  intro Q hQ
  dsimp only
  have unique := inverseCoeff_unique_published M Q hQ (by simp [hr])
  simpa only [unique, ← coeff_eq M 0 (by simp [hr]), ← coeff_eq M 1 (by simp [hr]),
    ← coeff_eq M 2 (by simp [hr])] using (show
    0 < (ordinaryInverseKL M).coeff 2 ∧ (ordinaryInverseKL M).coeff 1 ^ 2 <
      (ordinaryInverseKL M).coeff 0 * (ordinaryInverseKL M).coeff 2 from ⟨hc,hd⟩)

/-- The degree-two binomial normalization has no real zero. -/
theorem normalized_counterexample :
    ∃ (P : Type) (_ : Finite P) (M : Matroid P),
      M.Loopless ∧ M.eRank = 5 ∧ (ordinaryInverseKL M).natDegree = 2 ∧
      ∀ t : ℝ, 0 < ((ordinaryInverseKL M).coeff 0 : ℝ) +
        2 * ((ordinaryInverseKL M).coeff 1 : ℝ) * t +
        ((ordinaryInverseKL M).coeff 2 : ℝ) * t^2 := by
  obtain ⟨P,fin,M,hL,hr,hdeg,hc,hd⟩ := counterexample
  refine ⟨P,fin,M,hL,hr,hdeg,?_⟩
  exact BadalovQuadratic.normalized_positive _ _ _ (by exact_mod_cast hc) (by exact_mod_cast hd)

end
end FirstIndex

#print axioms FirstIndex.counterexample
#print axioms FirstIndex.universalFirstIndex_false

#print axioms FirstIndex.normalized_counterexample

#print axioms FirstIndex.small_rank

#print axioms FirstIndex.failure_for_every_published_solution

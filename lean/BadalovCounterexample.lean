import MatroidIntervalUniqueness
import WitnessCoefficients
import WitnessFamily
import MatroidMobius
import Mathlib.Data.Nat.Prime.Infinite

namespace BadalovMatroid
open CaioloFerroniHoster BadalovWitness
noncomputable section

/-- One actual finite simple rank-five matroid has this inverse KL quadratic.
Its positive leading coefficient gives nondegeneracy, and its coefficients
violate log-concavity at the first internal index. -/
theorem q17 :
    ∃ (F K : Type) (_ : Field F) (_ : Field K) (_ : Fintype F) (_ : Fintype K)
      (_ : Algebra F K) (M : Matroid (Point F (K × K) K)),
      M.E = Set.univ ∧ IsSimple M ∧ M.eRank = 5 ∧ Round M ∧ ThreeConnected M ∧
      Fintype.card F = 17 ∧ Module.finrank F K = 4 ∧
      inverseCoeff M 0 = 1367432169863264385040621589 ∧
      inverseCoeff M 1 = 236827334118626401257039561 ∧
      inverseCoeff M 2 = 43971319705548460332837139 ∧
      0 < inverseCoeff M 2 ∧
      inverseCoeff M 1 ^ 2 < inverseCoeff M 0 * inverseCoeff M 2 := by
  obtain ⟨F,K,iF,iK,sF,sK,alg,M,hu,hs,hr,hround,hF,hK,h0,h1,h2⟩ := q17_coefficients
  refine ⟨F,K,iF,iK,sF,sK,alg,M,hu,hs,hr,hround,threeConnected_of_round M hs hr hround,hF,hK,?_⟩
  have he (k : ℕ) : inverseCoeff M k = BadalovKL.coeff 5 k (flagAsc M) := inverseCoeff_eq M hr k
  simp only [he, h0, h1, h2]
  decide

/-- The same argument applies to each prime power q at least 16. -/
theorem family (q : ℕ) (hp : IsPrimePow q) (hq : 16 ≤ q) :
    ∃ (F K : Type) (_ : Field F) (_ : Field K) (_ : Fintype F) (_ : Fintype K)
      (_ : Algebra F K) (M : Matroid (Point F (K × K) K)),
      M.E = Set.univ ∧ IsSimple M ∧ M.eRank = 5 ∧ Round M ∧ ThreeConnected M ∧
      Fintype.card F = q ∧ Module.finrank F K = 4 ∧
      0 < inverseCoeff M 2 ∧
      inverseCoeff M 1 ^ 2 < inverseCoeff M 0 * inverseCoeff M 2 ∧
      (q : ℤ) * inverseCoeff M 1 ^ 2 < 18 * (inverseCoeff M 0 * inverseCoeff M 2) := by
  obtain ⟨F,K,iF,iK,sF,sK,alg,M,hu,hs,hr,hround,hF,hK,rest⟩ := family_counterexample q hp hq
  refine ⟨F,K,iF,iK,sF,sK,alg,M,hu,hs,hr,hround,threeConnected_of_round M hs hr hround,hF,hK,?_⟩
  have he (k : ℕ) : inverseCoeff M k = BadalovKL.coeff 5 k (flagAsc M) := inverseCoeff_eq M hr k
  simpa only [he] using rest

/-- The factor by which first-index log-concavity fails is unbounded even
among simple rank-five matroids whose inverse KL polynomial is quadratic. -/
theorem unbounded (T : ℕ) :
    ∃ (F K : Type) (_ : Field F) (_ : Field K) (_ : Fintype F) (_ : Fintype K)
      (_ : Algebra F K) (M : Matroid (Point F (K × K) K)),
      M.E = Set.univ ∧ IsSimple M ∧ M.eRank = 5 ∧ Round M ∧ ThreeConnected M ∧
      0 < inverseCoeff M 2 ∧
      (T : ℤ) * inverseCoeff M 1 ^ 2 < inverseCoeff M 0 * inverseCoeff M 2 := by
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (18*T+16)
  obtain ⟨F,K,iF,iK,sF,sK,alg,M,hu,hs,hr,hround,hconn,_hF,_hK,hpos,_,hb⟩ :=
    family q hp.isPrimePow (by omega)
  refine ⟨F,K,iF,iK,sF,sK,alg,M,hu,hs,hr,hround,hconn,hpos,?_⟩
  have hl : (18 : ℤ)*T ≤ q := by exact_mod_cast (show 18*T ≤ q by omega)
  have hm := mul_le_mul_of_nonneg_right hl (sq_nonneg (inverseCoeff M 1))
  linarith

end
end BadalovMatroid

#print axioms BadalovMatroid.q17
#print axioms BadalovMatroid.family
#print axioms BadalovMatroid.unbounded

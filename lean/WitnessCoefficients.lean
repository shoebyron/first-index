import WitnessFlags
import BadalovKL

namespace BadalovWitness
open CaioloFerroniHoster BadalovKL BadalovMatroid

noncomputable section
/-- Exact rank-five coefficients for the actual matroid. The coefficient
operator uses the defining recurrence in BadalovKL. -/
theorem q17_coefficients :
    ∃ (F K : Type) (_ : Field F) (_ : Field K) (_ : Fintype F) (_ : Fintype K)
      (_ : Algebra F K) (M : Matroid (Point F (K × K) K)),
      M.E = Set.univ ∧ IsSimple M ∧ M.eRank = 5 ∧ Round M ∧
      Fintype.card F = 17 ∧ Module.finrank F K = 4 ∧
      coeff 5 0 (flagAsc M) = 1367432169863264385040621589 ∧
      coeff 5 1 (flagAsc M) = 236827334118626401257039561 ∧
      coeff 5 2 (flagAsc M) = 43971319705548460332837139 := by
  obtain ⟨F,K,iF,iK,sF,sK,alg,M,hu,hsim,hr,hround,hF,hK,count⟩ := exists_rank_five_realization
  refine ⟨F,K,iF,iK,sF,sK,alg,M,hu,hsim,hr,hround,hF,hK,?_,?_,?_⟩
  · rw [coeff_zero_rankFive]
    simp (disch := decide) only [count]
    decide
  · rw [coeff_one_rankFive]
    simp (disch := decide) only [count]
    decide
  · rw [coeff_two_rankFive]
    simp (disch := decide) only [count]
    decide

theorem q17_counterexample :
    ∃ (F K : Type) (_ : Field F) (_ : Field K) (_ : Fintype F) (_ : Fintype K)
      (_ : Algebra F K) (M : Matroid (Point F (K × K) K)),
      M.E = Set.univ ∧ IsSimple M ∧ M.eRank = 5 ∧ Round M ∧
      Fintype.card F = 17 ∧ Module.finrank F K = 4 ∧
      0 < coeff 5 2 (flagAsc M) ∧
      coeff 5 1 (flagAsc M) ^ 2 < coeff 5 0 (flagAsc M) * coeff 5 2 (flagAsc M) := by
  obtain ⟨F,K,iF,iK,sF,sK,alg,M,hu,hsim,hr,hround,hF,hK,h0,h1,h2⟩ := q17_coefficients
  refine ⟨F,K,iF,iK,sF,sK,alg,M,hu,hsim,hr,hround,hF,hK,?_⟩
  rw [h0,h1,h2]
  decide

end
end BadalovWitness

#print axioms BadalovWitness.q17_counterexample

import WitnessFlags
import BadalovKL
import FamilyInequality

namespace BadalovWitness
open CaioloFerroniHoster BadalovFamily BadalovKL BadalovMatroid

noncomputable section

private theorem flagAsc_real {F V X : Type} [Field F] [AddCommGroup V] [Module F V]
    (M : Matroid (Point F V X)) (s : List ℕ) :
    (flagAsc M s : ℝ) = matroidFlag M s.reverse := by
  simp [flagAsc, matroidFlag]

theorem family_counterexample (q : ℕ) (hp : IsPrimePow q) (hq : 16 ≤ q) :
    ∃ (F K : Type) (_ : Field F) (_ : Field K) (_ : Fintype F) (_ : Fintype K)
      (_ : Algebra F K) (M : Matroid (Point F (K × K) K)),
      M.E = Set.univ ∧ IsSimple M ∧ M.eRank = 5 ∧ Round M ∧
      Fintype.card F = q ∧ Module.finrank F K = 4 ∧
      0 < coeff 5 2 (flagAsc M) ∧
      coeff 5 1 (flagAsc M) ^ 2 < coeff 5 0 (flagAsc M) * coeff 5 2 (flagAsc M) ∧
      (q : ℤ) * coeff 5 1 (flagAsc M) ^ 2 <
        18 * (coeff 5 0 (flagAsc M) * coeff 5 2 (flagAsc M)) := by
  obtain ⟨F,K,iF,iK,sF,sK,alg,M,hu,hsim,hr,hround,hF,hK,count⟩ := family_realization q hp hq
  refine ⟨F,K,iF,iK,sF,sK,alg,M,hu,hsim,hr,hround,hF,hK,?_⟩
  let f := coalescedFlag (q : ℝ)
  have h0 : ((coeff 5 0 (flagAsc M) : ℤ) : ℝ) = constant f := by
    rw [coeff_zero_rankFive]
    push_cast
    simp (disch := decide) [f, constant, flagAsc_real, count]
    ring
  have h1 : ((coeff 5 1 (flagAsc M) : ℤ) : ℝ) = linear f := by
    rw [coeff_one_rankFive]
    push_cast
    simp (disch := decide) [f, linear, flagAsc_real, count]
    ring
  have h2 : ((coeff 5 2 (flagAsc M) : ℤ) : ℝ) = quadratic f := by
    rw [coeff_two_rankFive]
    push_cast
    simp (disch := decide) [f, quadratic, flagAsc_real, count]
    ring
  have hq' : (16 : ℝ) ≤ q := by exact_mod_cast hq
  have hp := BadalovFamily.quadratic_pos (q : ℝ) hq'
  have hd := BadalovFamily.negative_defect (q : ℝ) hq'
  have hb := BadalovFamily.scaled_bound (q : ℝ) hq'
  change 0 < quadratic f at hp
  change (linear f)^2 < constant f * quadratic f at hd
  change (q : ℝ) * (linear f)^2 < 18 * (constant f * quadratic f) at hb
  rw [← h2] at hp
  rw [← h0, ← h1, ← h2] at hd hb
  exact ⟨by exact_mod_cast hp, by exact_mod_cast hd, by exact_mod_cast hb⟩

end
end BadalovWitness

#print axioms BadalovWitness.family_counterexample

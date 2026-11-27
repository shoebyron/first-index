import BadalovCounterexample
import SharpEstimate

namespace BadalovMatroid
open CaioloFerroniHoster BadalovWitness BadalovFamily BadalovKL
open private flagAsc_real from WitnessFamily
noncomputable section

/-- Whenever an actual rank-five matroid realizes the Davis flag table, the three
inverse KL coefficients equal the three explicit linear forms on those flags. -/
theorem coefficients_of_flags {F V X : Type} [Field F] [AddCommGroup V] [Module F V]
    [Finite V] [Finite X] (M : Matroid (Point F V X)) (hr : M.eRank = 5) (q : ℕ)
    (count : ∀ s : List ℕ, s ∈ ranks → matroidFlag M s = coalescedFlag (q : ℝ) s) :
    (inverseCoeff M 0 : ℝ) = constant (coalescedFlag q) ∧
    (inverseCoeff M 1 : ℝ) = linear (coalescedFlag q) ∧
    (inverseCoeff M 2 : ℝ) = quadratic (coalescedFlag q) := by
  have he (k : ℕ) : inverseCoeff M k = coeff 5 k (flagAsc M) := inverseCoeff_eq M hr k
  refine ⟨?_, ?_, ?_⟩
  · rw [he, coeff_zero_rankFive]
    push_cast
    simp (disch := decide) [constant, flagAsc_real, count]
    ring
  · rw [he, coeff_one_rankFive]
    push_cast
    simp (disch := decide) [linear, flagAsc_real, count]
    ring
  · rw [he, coeff_two_rankFive]
    push_cast
    simp (disch := decide) [quadratic, flagAsc_real, count]
    ring

private theorem divide_bounds (q n d : ℝ) (hq : 0 < q) (hd : 0 < d)
    (lower : (18*q-39) * d < q^2 * n) (upper : q*n < 18*d) :
    18/q - 39/q^2 < n/d ∧ n/d < 18/q ∧ |q*(n/d)-18| < 39/q := by
  have hq2 : 0 < q^2 := sq_pos_of_pos hq
  have hl : 18/q - 39/q^2 < n/d := by
    rw [show (18/q - 39/q^2) = (18*q-39)/q^2 by field_simp]
    exact (div_lt_div_iff₀ hq2 hd).2 (by linarith [lower])
  have hu : n/d < 18/q := (div_lt_div_iff₀ hd hq).2 (by linarith [upper])
  refine ⟨hl,hu,?_⟩
  have hsign : q*(n/d) ≤ 18 := by
    simpa only [mul_comm q (n/d)] using ((lt_div_iff₀ hq).mp hu).le
  rw [abs_of_nonpos (sub_nonpos.mpr hsign)]
  have h := mul_lt_mul_of_pos_left hl hq
  have h' : q * (18 / q - 39 / q ^ 2) = 18 - 39/q := by field_simp
  rw [h'] at h
  linarith


/-- The first-index log-concavity ratio of the ordinary inverse KL polynomial. -/
def firstIndexRatio {P : Type} [Finite P] (M : Matroid P) : ℝ :=
  (inverseCoeff M 1 : ℝ)^2 / ((inverseCoeff M 0 : ℝ) * (inverseCoeff M 2 : ℝ))

/-- The same round, 3-connected counterexamples obey an explicit error bound
for the leading term 18/q throughout the entire prime-power family. -/
theorem family_ratio (q : ℕ) (hp : IsPrimePow q) (hq : 16 ≤ q) :
    ∃ (F K : Type) (_ : Field F) (_ : Field K) (_ : Fintype F) (_ : Fintype K)
      (_ : Algebra F K) (M : Matroid (Point F (K × K) K)),
      M.E = Set.univ ∧ IsSimple M ∧ M.eRank = 5 ∧ Round M ∧ ThreeConnected M ∧
      Fintype.card F = q ∧ Module.finrank F K = 4 ∧
      0 < inverseCoeff M 2 ∧
      inverseCoeff M 1 ^ 2 < inverseCoeff M 0 * inverseCoeff M 2 ∧
      18/(q : ℝ) - 39/(q : ℝ)^2 < firstIndexRatio M ∧
      firstIndexRatio M < 18/(q : ℝ) ∧
      |(q : ℝ) * firstIndexRatio M - 18| < 39/(q : ℝ) := by
  obtain ⟨F,K,iF,iK,sF,sK,alg,M,hu,hs,hr,hround,hF,hK,count⟩ := family_realization q hp hq
  refine ⟨F,K,iF,iK,sF,sK,alg,M,hu,hs,hr,hround,threeConnected_of_round M hs hr hround,hF,hK,?_⟩
  obtain ⟨h0,h1,h2⟩ := coefficients_of_flags M hr q count
  have hq' : (16 : ℝ) ≤ q := by exact_mod_cast hq
  have sharp_lower := BadalovFamily.sharp_lower (q : ℝ) hq'
  have hpos := quadratic_pos (q : ℝ) hq'
  have hd := negative_defect (q : ℝ) hq'
  have hupper := scaled_bound (q : ℝ) hq'
  rw [← h2] at hpos
  rw [← h0, ← h1, ← h2] at hd sharp_lower hupper
  refine ⟨by exact_mod_cast hpos, by exact_mod_cast hd,?_⟩
  exact divide_bounds _ _ _ (by linarith) (lt_of_le_of_lt (sq_nonneg _) hd) sharp_lower hupper

end
end BadalovMatroid

#print axioms BadalovMatroid.family_ratio

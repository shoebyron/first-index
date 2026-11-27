import Conjectures.CaioloFerroniHoster
import ThreeConnectivity
import Batteries.Tactic.OpenPrivate

/-! The rank-five construction is the unmodified module at 9ac4f94. Import
the existing private results for its rank and its individual flat counts. -/

open private matchingFlags witness_rank from Conjectures.CaioloFerroniHoster

namespace BadalovWitness
open CaioloFerroniHoster BadalovMatroid Finset
open scoped Classical BigOperators
noncomputable section

/-- Counts chains of actual flats of M. Its argument lists ranks in ascending order. -/
def flagAsc {F V X : Type} [Field F] [AddCommGroup V] [Module F V]
    (M : Matroid (Point F V X)) (s : List ℕ) : ℤ :=
  Int.ofNat (Nat.card (FlatFlag M M.E s.reverse))

/-- Sixteen exact values. Inputs here are in the source construction's
descending order. Values at other signatures are unused. -/
def data17 : List ℕ → ℕ
  | [] => 1
  | [1] => 436068361
  | [2] => 657602934109060
  | [3] => 56455285823866470580
  | [4] => 2209919003925472134455562
  | [2, 1] => 11254174771425480
  | [3, 1] => 1927440249853239700060
  | [4, 1] => 44060725488451164890382121
  | [3, 2] => 1927440249853239700060
  | [4, 2] => 88033916168367082759132320
  | [4, 3] => 48392982739949910524377070
  | [3, 2, 1] => 19678901730912078195960
  | [4, 2, 1] => 289256275975304964299768640
  | [4, 3, 1] => 371062065473244806909232170
  | [4, 3, 2] => 371062065473244806909232170
  | [4, 3, 2, 1] => 2220550751858136735183436980
  | _ => 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem data17_correct (s : List ℕ) (hs : s ∈ ranks) :
    coalescedFlag (17 : ℝ) s = (data17 s : ℝ) := by
  simp [ranks, signedSublists] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  all_goals norm_num [data17, flagPolynomialEmpty, flagPolynomial1, flagPolynomial21,
    flagPolynomial321, flagPolynomial4321, flagPolynomial421, flagPolynomial31,
    flagPolynomial431, flagPolynomial41, flagPolynomial2, flagPolynomial32,
    flagPolynomial432, flagPolynomial42, flagPolynomial3, flagPolynomial43, flagPolynomial4]

/-- The same unaltered Mathlib construction realizes the complete rank-five
flag table at every prime power in the indicated range. -/
theorem family_realization (q : ℕ) (hp : IsPrimePow q) (hq : 16 ≤ q) :
    ∃ (F K : Type) (_ : Field F) (_ : Field K) (_ : Fintype F) (_ : Fintype K)
      (_ : Algebra F K) (M : Matroid (Point F (K × K) K)),
      M.E = Set.univ ∧ IsSimple M ∧ M.eRank = 5 ∧ Round M ∧
      Fintype.card F = q ∧ Module.finrank F K = 4 ∧
        ∀ s : List ℕ, s ∈ ranks → matroidFlag M s = coalescedFlag (q : ℝ) s := by
  obtain ⟨p,n,hp,hn,hpn⟩ := hp
  let : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
  let F := GaloisField p n
  let K := FiniteField.Extension F p 4
  let : Fintype F := Fintype.ofFinite F
  let : Fintype K := Fintype.ofFinite K
  have hF : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn.ne', hpn]
  have hK : Module.finrank F K = 4 := FiniteField.finrank_extension F p 4
  have hQ : 5 ≤ q^4 := (by decide : 5 ≤ 16^4).trans (Nat.pow_le_pow_left hq _)
  have hsize : 5 ≤ Fintype.card K := by
    rw [Module.card_eq_pow_finrank (K := F), hK, hF]
    exact hQ
  refine ⟨F,K,inferInstance,inferInstance,‹Fintype F›,‹Fintype K›,inferInstance,
    witness hK,coalescedMatroid_ground _,witness_simple hK,witness_rank hK hsize,DavisWitness.witness_round hK,hF,hK,?_⟩
  intro s hs
  have hq' : 4 ≤ Fintype.card F ^ 4 := by rw [hF]; omega
  simpa only [hF] using matchingFlags hK hq' s hs

/-- The concrete matroid realizes all sixteen internal flag cardinalities,
with no flag cardinality assumptions on the conclusion. -/
theorem exists_rank_five_realization :
    ∃ (F K : Type) (_ : Field F) (_ : Field K) (_ : Fintype F) (_ : Fintype K)
      (_ : Algebra F K) (M : Matroid (Point F (K × K) K)),
      M.E = Set.univ ∧ IsSimple M ∧ M.eRank = 5 ∧ Round M ∧
      Fintype.card F = 17 ∧ Module.finrank F K = 4 ∧
        ∀ s : List ℕ, s.reverse ∈ ranks → flagAsc M s = (data17 s.reverse : ℤ) := by
  obtain ⟨F,K,iF,iK,sF,sK,alg,M,hu,hsim,hr,hround,hF,hK,hflags⟩ :=
    family_realization 17 (by exact (by decide : Nat.Prime 17).isPrimePow) (by decide)
  refine ⟨F,K,iF,iK,sF,sK,alg,M,hu,hsim,hr,hround,hF,hK,?_⟩
  intro s hs
  have h := hflags s.reverse hs
  change matroidFlag M s.reverse = coalescedFlag (17 : ℝ) s.reverse at h
  rw [data17_correct _ hs] at h
  change (Nat.card (FlatFlag M M.E s.reverse) : ℝ) = _ at h
  have hn : Nat.card (FlatFlag M M.E s.reverse) = data17 s.reverse := by exact_mod_cast h
  exact congrArg Int.ofNat hn

end
end BadalovWitness

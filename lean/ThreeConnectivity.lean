import BadalovRound

namespace BadalovMatroid
open CaioloFerroniHoster

/-- No two nonspanning subsets cover the ground set. -/
def Round {P : Type} (M : Matroid P) : Prop :=
  ∀ A B : Set P, A ∪ B = M.E → M.Spanning A ∨ M.Spanning B

/-- The ground set has at least four elements and has no 1- or 2-separation.
For a partition A,B, the last inequality is lambda(A) ≥ k, written without
subtraction. -/
def ThreeConnected {P : Type} (M : Matroid P) : Prop :=
  4 ≤ M.E.encard ∧ ∀ A B : Set P, A ∪ B = M.E → Disjoint A B →
    ∀ k : ℕ, 1 ≤ k → k ≤ 2 → k ≤ A.ncard → k ≤ B.ncard →
      M.eRank + k ≤ M.eRk A + M.eRk B

theorem threeConnected_of_round {P : Type} [Finite P] (M : Matroid P)
    (hs : IsSimple M) (hr : M.eRank = 5) (round : Round M) : ThreeConnected M := by
  classical
  have rankLower (A : Set P) (k : ℕ) (h2 : k ≤ 2) (hk : k ≤ A.ncard) :
      (k : ℕ∞) ≤ M.eRk A := by
    obtain ⟨C,hC,hcard⟩ := Finset.exists_subset_card_eq
      (s := (Set.toFinite A).toFinset) ((A.ncard_eq_toFinset_card ▸ hk) : k ≤ _)
    have contained : (C : Set P) ⊆ A := by
      intro x hx
      exact (Set.toFinite A).mem_toFinset.mp (hC hx)
    have bound := (hs C (hcard ▸ h2)).encard_le_eRk_of_subset contained
    simpa only [Set.encard_coe_eq_coe_finsetCard, hcard] using bound
  refine ⟨(show (4 : ℕ∞) ≤ M.eRank by rw [hr]; decide).trans M.eRank_le_encard_ground, ?_⟩
  intro A B hu _ k _ hk ha hb
  rcases round A B hu with span | span
  · rw [span.eRk_eq]
    exact add_le_add_right (rankLower B k hk hb) _
  · rw [span.eRk_eq, add_comm (M.eRk A)]
    exact add_le_add_right (rankLower A k hk ha) _

end BadalovMatroid

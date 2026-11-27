import Conjectures.CaioloFerroniHoster
import Batteries.Tactic.OpenPrivate

namespace DavisWitness
open CaioloFerroniHoster Submodule
open scoped Classical
open private geometryBlocks witness_rank from Conjectures.CaioloFerroniHoster

noncomputable section
variable {F K : Type} [Field F] [Field K] [Fintype F] [Fintype K] [Algebra F K]

private theorem nonspanning_in_frame (hK : Module.finrank F K = 4)
    (S : Set (Point F (K × K) K)) (hS : ¬(witness hK).Spanning S) :
    ∃ A : Frame F (K × K) K, Module.finrank F A.1 ≤ 4 ∧ S ⊆ carrier A := by
  classical
  let M := witness hK
  have hE : M.E = Set.univ := rfl
  have hsub : S ⊆ M.E := by rw [hE]; exact Set.subset_univ S
  have hk : 5 ≤ Fintype.card K := by
    rw [Module.card_eq_pow_finrank (K := F), hK]
    exact (by decide : 5 ≤ 2 ^ 4).trans (Nat.pow_le_pow_left Fintype.one_lt_card 4)
  have hrank : M.eRank = 5 := witness_rank hK hk
  have hr : M.eRk S < 5 := by
    rw [← hrank]
    exact lt_of_not_ge (fun h => hS ((Matroid.spanning_iff_eRk_le hsub).2 h))
  let r := (M.eRk S).toNat
  have hrval : (r : ℕ∞) = M.eRk S := ENat.natCast_toNat (ne_top_of_lt hr)
  have hr4 : r ≤ 4 := by
    have h : r < 5 := ENat.natCast_lt_natCast.mp (show (r : ℕ∞) < (5 : ℕ) by rw [hrval]; exact hr)
    omega
  let T : RankedFlat (coalescedMatroid (geometryBlocks hK)) r :=
    ⟨M.closure S, M.isFlat_closure S, (M.eRk_closure_eq S).trans hrval.symm⟩
  have hST : S ⊆ T.val := M.subset_closure S hsub
  rcases rankedFlat_description (geometryBlocks hK) hr4 T with
    ⟨A, hA, _, hT⟩ | ⟨_, b, hT⟩
  · refine ⟨A, ?_, hST.trans hT.subset⟩
    unfold frameRank at hA
    omega
  · refine ⟨(geometryBlocks hK).frame b, ?_, hST.trans hT.subset⟩
    exact (graphSpace_finrank hK b).le

/-- For every cover of the ground set by two subsets, one member spans the Davis matroid. -/
theorem witness_round (hK : Module.finrank F K = 4)
    (S T : Set (Point F (K × K) K)) (hcover : S ∪ T = (witness hK).E) :
    (witness hK).Spanning S ∨ (witness hK).Spanning T := by
  classical
  by_contra! hn
  obtain ⟨A, hA, hSA⟩ := nonspanning_in_frame hK S hn.1
  obtain ⟨B, hB, hTB⟩ := nonspanning_in_frame hK T hn.2
  have hgeom : ((⊤ : Submodule F (K × K)) : Set (K × K)) ⊆
      (A.1 : Set (K × K)) ∪ (B.1 : Set (K × K)) := by
    intro v _
    by_cases hz : v = 0
    · exact Or.inl (hz ▸ A.1.zero_mem)
    let p : Point F (K × K) K := Sum.inl ⟨F ∙ v, finrank_span_singleton hz⟩
    have hp : p ∈ S ∪ T := by rw [hcover]; exact Set.mem_univ _
    rcases hp with hs | ht
    · exact Or.inl ((span_singleton_le_iff_mem v A.1).mp (hSA hs).1)
    · exact Or.inr ((span_singleton_le_iff_mem v B.1).mp (hTB ht).1)
  have hd : Module.finrank F (⊤ : Submodule F (K × K)) = 8 := by
    rw [finrank_top, Module.finrank_prod, hK]
  rcases AddSubgroupClass.subset_union.mp hgeom with h | h
  · have hle := Submodule.finrank_mono h
    omega
  · have hle := Submodule.finrank_mono h
    omega

end
end DavisWitness

#print axioms DavisWitness.witness_round

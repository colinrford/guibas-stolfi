module

public import GuibasStolfi.Subdivision.Basic
public import Mathlib.Combinatorics.Graph.Basic

@[expose] public section

namespace GuibasStolfi

namespace Subdivision

variable {M : Type*} [TopologicalSpace M]

/-- The graph of a subdivision, allowing loops and parallel edges. -/
def graph (S : Subdivision M) [T2Space M] :
    _root_.Graph (Set M) (Set M) where
  vertexSet := S.vertices
  edgeSet := S.edges
  IsLink e u v := e ∈ S.edges ∧ S.endpoints e = {u, v}
  isLink_symm := by
    intro e he
    exact ⟨fun u v h => ⟨h.1, h.2.trans (Set.pair_comm u v)⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e u v x y huv hxy
    have hu : u ∈ S.endpoints e := by
      rw [huv.2]
      exact Or.inl rfl
    rw [hxy.2] at hu
    exact hu
  edge_mem_iff_exists_isLink := by
    intro e
    constructor
    · intro he
      obtain ⟨u, v, huv⟩ := S.endpoints_card he
      exact ⟨u, v, he, huv⟩
    · rintro ⟨u, v, h⟩
      exact h.1
  left_mem_of_isLink := by
    intro e u v h
    have hu : u ∈ S.endpoints e := by
      rw [h.2]
      exact Or.inl rfl
    exact hu.1

end Subdivision

end GuibasStolfi

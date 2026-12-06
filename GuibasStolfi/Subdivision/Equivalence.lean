module

public import GuibasStolfi.Subdivision.Basic

@[expose] public section

namespace GuibasStolfi

namespace Subdivision

variable {M N : Type*}
variable [TopologicalSpace M] [TopologicalSpace N]

/-- A subdivision isomorphism is a homeomorphism that maps
each source element onto a target element. -/
structure Iso (S : Subdivision M) (T : Subdivision N) where
  homeomorph : M ≃ₜ N
  mapsTo_elements :
    Set.MapsTo (fun A => homeomorph '' A) S.elements T.elements

/-- Two subdivisions are equivalent when an isomorphism
between them exists. -/
def Equivalent (S : Subdivision M) (T : Subdivision N) : Prop :=
  Nonempty (Iso S T)

namespace Iso

variable {S : Subdivision M} {T : Subdivision N}

/-- The inverse homeomorphism is also a subdivision isomorphism. -/
def symm (h : Iso S T) : Iso T S where
  homeomorph := h.homeomorph.symm
  mapsTo_elements := by
    intro B hB
    have hne : B.Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun hempty =>
        T.isPartition.1 (hempty ▸ hB)
    obtain ⟨y, hy⟩ := hne
    obtain ⟨A, ⟨hA, hxA⟩, _⟩ :=
      S.isPartition.2 (h.homeomorph.symm y)
    have hyimage : y ∈ h.homeomorph '' A :=
      ⟨h.homeomorph.symm y, hxA,
        h.homeomorph.apply_symm_apply y⟩
    have heq : h.homeomorph '' A = B :=
      Setoid.eq_of_mem_eqv_class T.isPartition.2
        (h.mapsTo_elements hA) hyimage hB hy
    change h.homeomorph.symm '' B ∈ S.elements
    rw [← heq, Set.image_image]
    simpa [elements] using hA

/-- The identity is a subdivision isomorphism. -/
def refl (S : Subdivision M) : Iso S S where
  homeomorph := Homeomorph.refl M
  mapsTo_elements := by
    intro A hA
    simpa using hA

/-- Subdivision isomorphisms compose. -/
def trans
    {P : Type*} [TopologicalSpace P]
    {U : Subdivision P}
    (h : Iso S T) (g : Iso T U) : Iso S U where
  homeomorph := h.homeomorph.trans g.homeomorph
  mapsTo_elements := by
    intro A hA
    have himage := g.mapsTo_elements (h.mapsTo_elements hA)
    change g.homeomorph '' (h.homeomorph '' A) ∈ U.elements at himage
    change (fun x => (h.homeomorph.trans g.homeomorph) x) '' A ∈ U.elements
    simpa only [Set.image_image, Homeomorph.trans_apply] using himage

end Iso

namespace Equivalent

variable {S : Subdivision M} {T : Subdivision N}

/-- Every subdivision is equivalent to itself. -/
theorem refl (S : Subdivision M) : Equivalent S S :=
  ⟨Iso.refl S⟩

/-- Subdivision equivalence is symmetric. -/
theorem symm (h : Equivalent S T) : Equivalent T S := by
  obtain ⟨h⟩ := h
  exact ⟨h.symm⟩

/-- Subdivision equivalence is transitive. -/
theorem trans
    {P : Type*} [TopologicalSpace P]
    {U : Subdivision P}
    (h : Equivalent S T) (g : Equivalent T U) :
    Equivalent S U := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  exact ⟨h.trans g⟩

end Equivalent

namespace Iso

variable {S : Subdivision M} {T : Subdivision N}

/-- An isomorphism maps vertices to vertices. -/
lemma mapsTo_vertices (h : Iso S T) :
    Set.MapsTo (fun A => h.homeomorph '' A) S.vertices T.vertices := by
  intro A hA
  have hp : IsPoint (h.homeomorph '' A) := by
    obtain ⟨a, rfl⟩ := S.isPoint_of_mem A hA
    exact ⟨h.homeomorph a, Set.image_singleton⟩
  rcases h.mapsTo_elements (Or.inl (Or.inl hA)) with (hv | he) | hf
  · exact hv
  · exfalso
    exact (shapes_not_homeomorphic.1 _ _ hp
      (T.isLine_of_mem _ he)).false (Homeomorph.refl _)
  · exfalso
    exact (shapes_not_homeomorphic.2.1 _ _ hp
      (T.isDisk_of_mem _ hf)).false (Homeomorph.refl _)

/-- An isomorphism maps edges to edges. -/
lemma mapsTo_edges (h : Iso S T) :
    Set.MapsTo (fun A => h.homeomorph '' A) S.edges T.edges := by
  intro A hA
  have hl : IsLine (h.homeomorph '' A) := by
    obtain ⟨e⟩ := S.isLine_of_mem A hA
    exact ⟨(h.homeomorph.image A).symm.trans e⟩
  rcases h.mapsTo_elements (Or.inl (Or.inr hA)) with (hv | he) | hf
  · exfalso
    exact (shapes_not_homeomorphic.1 _ _
      (T.isPoint_of_mem _ hv) hl).false (Homeomorph.refl _)
  · exact he
  · exfalso
    exact (shapes_not_homeomorphic.2.2 _ _ hl
      (T.isDisk_of_mem _ hf)).false (Homeomorph.refl _)

/-- An isomorphism maps faces to faces. -/
lemma mapsTo_faces (h : Iso S T) :
    Set.MapsTo (fun A => h.homeomorph '' A) S.faces T.faces := by
  intro A hA
  have hd : IsDisk (h.homeomorph '' A) := by
    obtain ⟨e⟩ := S.isDisk_of_mem A hA
    exact ⟨(h.homeomorph.image A).symm.trans e⟩
  rcases h.mapsTo_elements (Or.inr hA) with (hv | he) | hf
  · exfalso
    exact (shapes_not_homeomorphic.2.1 _ _
      (T.isPoint_of_mem _ hv) hd).false (Homeomorph.refl _)
  · exfalso
    exact (shapes_not_homeomorphic.2.2 _ _
      (T.isLine_of_mem _ he) hd).false (Homeomorph.refl _)
  · exact hf

/-- An isomorphism preserves separability of subsets. -/
lemma separable_iff (h : Iso S T) (A B : Set M) :
    Separable A B ↔
      Separable (h.homeomorph '' A) (h.homeomorph '' B) := by
  constructor
  · rintro ⟨U, hU, V, hV, hUV⟩
    refine ⟨h.homeomorph.symm ⁻¹' U, ?_,
      h.homeomorph.symm ⁻¹' V, ?_, hUV.preimage _⟩
    · simpa only [Homeomorph.preimage_symm] using
        h.homeomorph.symm.continuous.preimage_mem_nhdsSet hU
    · simpa only [Homeomorph.preimage_symm] using
        h.homeomorph.symm.continuous.preimage_mem_nhdsSet hV
  · rintro ⟨U, hU, V, hV, hUV⟩
    refine ⟨h.homeomorph ⁻¹' U, ?_,
      h.homeomorph ⁻¹' V, ?_, hUV.preimage _⟩
    · simpa only [Homeomorph.preimage_image] using
        h.homeomorph.continuous.preimage_mem_nhdsSet hU
    · simpa only [Homeomorph.preimage_image] using
        h.homeomorph.continuous.preimage_mem_nhdsSet hV

/-- An isomorphism preserves incidence of subsets. -/
lemma incident_iff (h : Iso S T) (A B : Set M) :
    Incident A B ↔
      Incident (h.homeomorph '' A) (h.homeomorph '' B) :=
  not_congr (h.separable_iff A B)

end Iso

universe u

/-- A property of subdivisions is topological if it is invariant
under subdivision equivalence. -/
def TopologicalProperty
    (P : ∀ (M : Type u) [TopologicalSpace M], Subdivision M → Prop) : Prop :=
  ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : Subdivision M) (T : Subdivision N),
    Equivalent S T → (P M S ↔ P N T)

end Subdivision

end GuibasStolfi

module

public import GuibasStolfi.Subdivision.Prelim
public import Mathlib.Order.Setoid.Partition
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.List.Cycle
public import Mathlib.Topology.Compactification.OnePoint.Basic

@[expose] public section

open Set Filter Topology Metric

namespace GuibasStolfi

/-! ## boundary circle -/
section BoundaryPaths

/-- the circle S¹ -/
abbrev UnitCircle := Metric.sphere (0 : Plane) 1

/-- The one-point compactification of (0, 1) is a circle. -/
noncomputable def onePointIooHomeomorph :
    OnePoint (Set.Ioo (0 : ℝ) 1) ≃ₜ UnitCircle :=
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let φ := AddCircle.openPartialHomeomorphCoe (1 : ℝ) 0
  let g : Set.Ioo (0 : ℝ) 1 ≃ₜ φ.target :=
    (Homeomorph.setCongr (by simp [φ])).trans
      φ.toHomeomorphSourceTarget
  (OnePoint.equivOfIsEmbeddingOfRangeEq
    ((0 : ℝ) : AddCircle (1 : ℝ))
    (Subtype.val ∘ g)
    (IsEmbedding.subtypeVal.comp g.isEmbedding)
    (by
      rw [Set.range_comp, g.surjective.range_eq,
        Set.image_univ, Subtype.range_coe]
      rfl)).trans
    ((AddCircle.homeomorphCircle one_ne_zero).trans
      (Homeomorph.refl UnitCircle : UnitCircle ≃ₜ Circle).symm)

/-- data for finite decomposition of S¹ -/
structure SimplePath where
  m : ℕ
  elem : Fin (m + 1) → Set UnitCircle
  injective : Function.Injective elem
  isPartition : Setoid.IsPartition (Set.range elem)
  isPoint_or_arc :
    ∀ i, IsPoint (elem i) ∨ (IsOpen (elem i) ∧ IsLine (elem i))
  adjacent : ∀ i, IsConnected (elem i ∪ elem (i + 1))

namespace SimplePath

variable (π : SimplePath)

/-- pieces with distinct indices are disjoint -/
lemma disjoint_elem {j k : Fin (π.m + 1)} (h : j ≠ k) :
    Disjoint (π.elem j) (π.elem k) := by
  have hpieces : π.elem j ≠ π.elem k :=
    π.injective.ne h
  exact π.isPartition.pairwiseDisjoint
    (Set.mem_range_self j) (Set.mem_range_self k) hpieces

/-- every piece of boundary partition is nonempty -/
lemma elem_nonempty (j : Fin (π.m + 1)) :
    (π.elem j).Nonempty := by
  apply Set.nonempty_iff_ne_empty.mpr
  intro hempty
  have hmem : π.elem j ∈ Set.range π.elem :=
    Set.mem_range_self j
  rw [hempty] at hmem
  exact π.isPartition.1 hmem

/-- every point of the circle belongs to a boundary piece -/
lemma exists_mem_elem (x : UnitCircle) :
    ∃ j, x ∈ π.elem j := by
  obtain ⟨P, hP, _⟩ := π.isPartition.2 x
  obtain ⟨hPrange, hxP⟩ := hP
  obtain ⟨j, hj⟩ := hPrange
  use j
  rw [hj]
  exact hxP

/-- a distinct piece connected to an open arc is a point in its closure -/
lemma exists_eq_singleton_mem_closure
    {i k : Fin (π.m + 1)}
    (hi : IsOpen (π.elem i))
    (hki : k ≠ i)
    (hc : IsPreconnected (π.elem k ∪ π.elem i)) :
    ∃ a, π.elem k = {a} ∧ a ∈ closure (π.elem i) := by
  obtain ⟨z, hz⟩ := π.elem_nonempty i
  rcases π.isPoint_or_arc k with hpoint | ⟨hk, hline⟩
  · obtain ⟨a, ha⟩ := hpoint
    refine ⟨a, ha, ?_⟩
    by_contra hac
    obtain ⟨y, _, hyOutside, hyArc⟩ :=
      hc _ _ isClosed_closure.isOpen_compl hi
        (fun y hy => (ha ▸ hy).elim
          (fun hy => Or.inl (Set.mem_singleton_iff.1 hy ▸ hac))
          Or.inr)
        ⟨a, Or.inl (ha ▸ rfl), hac⟩
        ⟨z, Or.inr hz, hz⟩
    exact hyOutside (subset_closure hyArc)
  · exfalso
    obtain ⟨w, hw⟩ := π.elem_nonempty k
    obtain ⟨y, _, hyK, hyI⟩ :=
      hc _ _ hk hi
        (fun _ => id)
        ⟨w, Or.inl hw, hw⟩
        ⟨z, Or.inr hz, hz⟩
    exact (π.disjoint_elem hki).notMem_of_mem_left hyK hyI

/-- piece following an arc is a point, provided its index is distinct -/
lemma next_isPoint (i : Fin (π.m + 1))
    (hi : IsOpen (π.elem i) ∧ IsLine (π.elem i))
    (hne : i + 1 ≠ i) :
    IsPoint (π.elem (i + 1)) := by
  have hc : IsPreconnected (π.elem (i + 1) ∪ π.elem i) := by
    simpa [Set.union_comm] using (π.adjacent i).isPreconnected
  obtain ⟨a, ha, _⟩ :=
    π.exists_eq_singleton_mem_closure hi.1 hne hc
  exact ⟨a, ha⟩

/-- piece preceding arc is a point, provided its index is distinct -/
lemma prev_isPoint (i : Fin (π.m + 1))
    (hi : IsOpen (π.elem i) ∧ IsLine (π.elem i))
    (hne : i - 1 ≠ i) :
    IsPoint (π.elem (i - 1)) := by
  have hc : IsPreconnected (π.elem (i - 1) ∪ π.elem i) := by
    simpa [Set.union_comm] using (π.adjacent (i - 1)).isPreconnected
  obtain ⟨a, ha, _⟩ :=
    π.exists_eq_singleton_mem_closure hi.1 hne hc
  exact ⟨a, ha⟩

/-- an arc and its neighbors lie in the arc's closure -/
lemma neighbors_subset_closure (i : Fin (π.m + 1))
    (hi : IsOpen (π.elem i) ∧ IsLine (π.elem i)) :
    π.elem (i - 1) ∪ π.elem i ∪ π.elem (i + 1) ⊆
      closure (π.elem i) := by
  refine Set.union_subset
    (Set.union_subset ?_ subset_closure) ?_
  · by_cases h : i - 1 = i
    · rw [h]
      exact subset_closure
    · obtain ⟨a, ha, hac⟩ :=
        π.exists_eq_singleton_mem_closure hi.1 h
          (by simpa using (π.adjacent (i - 1)).isPreconnected)
      rw [ha]
      exact Set.singleton_subset_iff.mpr hac
  · by_cases h : i + 1 = i
    · rw [h]
      exact subset_closure
    · obtain ⟨a, ha, hac⟩ :=
        π.exists_eq_singleton_mem_closure hi.1 h
          (by simpa [Set.union_comm] using
            (π.adjacent i).isPreconnected)
      rw [ha]
      exact Set.singleton_subset_iff.mpr hac

/-- every arc piece is preconnected -/
lemma isPreconnected_elem (i : Fin (π.m + 1))
    (hi : IsLine (π.elem i)) :
    IsPreconnected (π.elem i) := by
  obtain ⟨e⟩ := hi
  have : PreconnectedSpace (Set.Ioo (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hrange :
      Set.range (Subtype.val ∘ e.symm) = π.elem i := by
    rw [Set.range_comp, e.symm.surjective.range_eq,
      Set.image_univ, Subtype.range_coe]
  rw [← hrange]
  exact isPreconnected_range
    (continuous_subtype_val.comp e.symm.continuous)

end SimplePath

/-- preconnected subset of circle gains at most two closure points -/
lemma closure_subset_of_isPreconnected
    {s : Set UnitCircle} (hs : IsPreconnected s) :
    ∃ u v : UnitCircle, closure s ⊆ s ∪ {u, v} := by
  by_cases houtside : ∃ a : UnitCircle, a ∉ s
  · obtain ⟨a, ha⟩ := houtside
    rcases s.eq_empty_or_nonempty with hempty | hnonempty
    · subst s
      exact ⟨a, a, by simp⟩
    · have : Fact (0 < 2 * Real.pi) :=
        ⟨mul_pos (by norm_num) Real.pi_pos⟩
      let e : UnitCircle ≃ₜ AddCircle (2 * Real.pi) :=
        (Homeomorph.refl UnitCircle : UnitCircle ≃ₜ Circle).trans
          AddCircle.homeomorphCircle'.symm
      obtain ⟨t₀, ht₀⟩ :
          ∃ t : ℝ, (t : AddCircle (2 * Real.pi)) = e a :=
        QuotientAddGroup.mk_surjective (e a)
      let φ := AddCircle.openPartialHomeomorphCoe (2 * Real.pi) t₀
      have hsT : e '' s ⊆ φ.target := by
        intro y hy
        change y ≠ (t₀ : AddCircle (2 * Real.pi))
        intro hycut
        obtain ⟨x, hxs, hxy⟩ := hy
        have hxa : x = a :=
          e.injective (hxy.trans (hycut.trans ht₀))
        exact ha (hxa ▸ hxs)
      let P : Set ℝ := φ.symm '' (e '' s)
      have hPI : P ⊆ Set.Ioo t₀ (t₀ + 2 * Real.pi) := by
        rintro _ ⟨y, hy, rfl⟩
        exact φ.map_target (hsT hy)
      have hP : IsConnected P := by
        refine ⟨(hnonempty.image e).image φ.symm, ?_⟩
        exact (hs.image e e.continuous.continuousOn).image
          φ.symm (φ.continuousOn_symm.mono hsT)
      have hbelow : BddBelow P :=
        ⟨t₀, fun _ hx => (hPI hx).1.le⟩
      have habove : BddAbove P :=
        ⟨t₀ + 2 * Real.pi, fun _ hx => (hPI hx).2.le⟩
      have hPs :
          ((↑) : ℝ → AddCircle (2 * Real.pi)) '' P = e '' s := by
        dsimp only [P]
        rw [Set.image_image]
        exact (Set.image_congr fun x hx =>
          φ.right_inv (hsT hx)).trans (Set.image_id _)
      have hcl :
          closure (e '' s) ⊆
            ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
              Set.Icc (sInf P) (sSup P) := by
        rw [← hPs]
        exact closure_minimal
          (Set.image_mono
            (subset_Icc_csInf_csSup hbelow habove))
          ((isCompact_Icc.image
            (AddCircle.continuous_mk' (2 * Real.pi))).isClosed)
      have hboundary :
          closure (e '' s) ⊆
            e '' s ∪
              {((sInf P : ℝ) : AddCircle (2 * Real.pi)),
               ((sSup P : ℝ) : AddCircle (2 * Real.pi))} := by
        intro y hy
        obtain ⟨t, ⟨hlo, hhi⟩, rfl⟩ := hcl hy
        rcases hlo.eq_or_lt with rfl | hlo
        · exact Or.inr (Or.inl rfl)
        rcases hhi.eq_or_lt with rfl | hhi
        · exact Or.inr (Or.inr rfl)
        exact Or.inl (hPs ▸ Set.mem_image_of_mem _
          (hP.Ioo_csInf_csSup_subset hbelow habove ⟨hlo, hhi⟩))
      refine ⟨e.symm (sInf P : ℝ), e.symm (sSup P : ℝ), ?_⟩
      intro x hx
      have hex : e x ∈ closure (e '' s) :=
        e.image_closure s ▸ Set.mem_image_of_mem e hx
      rcases hboundary hex with himage | hendpoints
      · obtain ⟨y, hy, hyx⟩ := himage
        exact Or.inl (e.injective hyx ▸ hy)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hendpoints
        rcases hendpoints with heq | heq
        · exact Or.inr (Or.inl
            ((e.symm_apply_apply x).symm.trans
              (congrArg e.symm heq)))
        · exact Or.inr (Or.inr
            ((e.symm_apply_apply x).symm.trans
              (congrArg e.symm heq)))
  · push Not at houtside
    let u : UnitCircle := ⟨1, by norm_num [Metric.mem_sphere]⟩
    exact ⟨u, u, fun x _ => Or.inl (houtside x)⟩

/-- If the preceding and following indices coincide, there is no third index distinct from both. -/
private lemma Fin.false_of_sub_one_eq_add_one
    {n : ℕ} {i j : Fin (n + 1)}
    (h : i - 1 = i + 1)
    (hji : j ≠ i)
    (hji' : j ≠ i - 1) : False := by
  rcases n with _ | _ | n
  · exact hji (Fin.ext (by
      have := i.2
      have := j.2
      omega))
  · revert i j
    decide
  · open Fin.CommRing in
    have h2 : (2 : Fin (n + 3)) = 0 := by
      linear_combination (-1 : Fin (n + 3)) * h
    rw [Fin.ext_iff] at h2
    simp at h2
    rw [Nat.mod_eq_of_lt (by omega)] at h2
    omega

namespace SimplePath

variable (π : SimplePath)

/-- closure of an arc consists of the arc and its neighboring pieces. -/
lemma alternate (i : Fin (π.m + 1))
    (hi : IsOpen (π.elem i) ∧ IsLine (π.elem i)) :
    closure (π.elem i) =
      π.elem (i - 1) ∪ π.elem i ∪ π.elem (i + 1) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨j, hxj⟩ := π.exists_mem_elem x
    by_cases hji : j = i
    · exact Or.inl (Or.inr (hji ▸ hxj))
    · have hxi : x ∉ π.elem i :=
        (π.disjoint_elem hji).notMem_of_mem_left hxj
      obtain ⟨p, hp⟩ : ∃ p, π.elem j = {p} := by
        refine (π.isPoint_or_arc j).resolve_right ?_
        intro hj
        obtain ⟨y, hyj, hyi⟩ :=
          mem_closure_iff.mp hx _ hj.1 hxj
        exact (π.disjoint_elem hji).notMem_of_mem_left hyj hyi
      obtain rfl : x = p := by
        simpa [hp] using hxj
      have hm : π.m ≠ 0 := by
        intro hm
        apply hji
        apply Fin.ext
        have := j.2
        have := i.2
        omega
      have hprev : i - 1 ≠ i := by
        simpa [sub_eq_self] using hm
      have hnext : i + 1 ≠ i := by
        simpa using hm
      obtain ⟨a, ha, hac⟩ :=
        π.exists_eq_singleton_mem_closure hi.1 hprev
          (by simpa using (π.adjacent (i - 1)).isPreconnected)
      obtain ⟨b, hb, hbc⟩ :=
        π.exists_eq_singleton_mem_closure hi.1 hnext
          (by simpa [Set.union_comm] using
            (π.adjacent i).isPreconnected)
      obtain ⟨u, v, huv⟩ :=
        closure_subset_of_isPreconnected (π.isPreconnected_elem i hi.2)
      have hxuv := (huv hx).resolve_left hxi
      have hauv := (huv hac).resolve_left
        ((π.disjoint_elem hprev).notMem_of_mem_left
          (ha ▸ Set.mem_singleton a))
      have hbuv := (huv hbc).resolve_left
        ((π.disjoint_elem hnext).notMem_of_mem_left
          (hb ▸ Set.mem_singleton b))
      by_cases hxa : x = a
      · exact Or.inl (Or.inl (ha ▸ hxa))
      by_cases hxb : x = b
      · exact Or.inr (hb ▸ hxb)
      have hab : a = b := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          at hxuv hauv hbuv
        grind
      refine (Fin.false_of_sub_one_eq_add_one
        (π.injective (ha.trans (hab ▸ hb.symm))) hji
        (fun h => hxa ?_)).elim
      rw [h, ha] at hp
      exact (Set.singleton_eq_singleton_iff.mp hp).symm
  · exact π.neighbors_subset_closure i hi

end SimplePath

end BoundaryPaths

/-! homoemorphisms on subsets -/
section HomeomorphOn

variable {X Y : Type*}
variable [TopologicalSpace X] [TopologicalSpace Y]

/-- helper -/
def HomeomorphOn (f : X → Y) (s : Set X) (t : Set Y) : Prop :=
  ∃ h : s ≃ₜ t, ∀ x : s, (h x : Y) = f x

/-- homeomorphism on subsets maps its source onto its target -/
lemma HomeomorphOn.image_eq
    {f : X → Y} {s : Set X} {t : Set Y}
    (hf : HomeomorphOn f s t) :
    f '' s = t := by
  obtain ⟨h, hh⟩ := hf
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [hh] using (h ⟨x, hx⟩).property
  · intro hy
    refine ⟨h.symm ⟨y, hy⟩, (h.symm ⟨y, hy⟩).property, ?_⟩
    rw [← hh]
    exact congrArg Subtype.val (h.apply_symm_apply ⟨y, hy⟩)

end HomeomorphOn

/-! ## Definition 1.1 Subdivision -/
section Subdivisions

structure Subdivision (M : Type*) [TopologicalSpace M] where
  vertices : Set (Set M)
  edges : Set (Set M)
  faces : Set (Set M)
  finite_vertices : vertices.Finite
  finite_edges : edges.Finite
  finite_faces : faces.Finite
  isTwoManifold : IsTwoManifold M
  isPartition : Setoid.IsPartition (vertices ∪ edges ∪ faces)
  /-- S1 -/
  isPoint_of_mem : ∀ v ∈ vertices, IsPoint v
  /-- S2 -/
  isLine_of_mem : ∀ e ∈ edges, IsLine e
  /-- S3 -/
  isDisk_of_mem : ∀ F ∈ faces, IsDisk F
  /-- S4 -/
  boundary : ∀ F ∈ faces, ∃ (π : SimplePath) (ϕ : Plane → M),
    ContinuousOn ϕ (Metric.closedBall 0 1) ∧
    ϕ '' Metric.closedBall 0 1 = closure F ∧
    HomeomorphOn ϕ (Metric.ball 0 1) F ∧
    (∀ i, IsLine (π.elem i) →
      ∃ e ∈ edges,
        HomeomorphOn ϕ (Subtype.val '' π.elem i) e) ∧
    (∀ i, IsPoint (π.elem i) →
      ϕ '' (Subtype.val '' π.elem i) ∈ vertices)

end Subdivisions

namespace Subdivision

variable {M : Type*} [TopologicalSpace M]

/-- all the vertices, edges and faces of a subdivision -/
def elements (S : Subdivision M) : Set (Set M) :=
  S.vertices ∪ S.edges ∪ S.faces

variable {S : Subdivision M} {F : Set M}

/-- the boundary path supplied by S4 for a face -/
noncomputable def path (hF : F ∈ S.faces) : SimplePath :=
  (S.boundary F hF).choose

/-- characteristic map supplied by S4 for a face -/
noncomputable def charMap (hF : F ∈ S.faces) : Plane → M :=
  (S.boundary F hF).choose_spec.choose

/-- the selected path and map satisfy the conditions of S4 -/
lemma charMap_spec (hF : F ∈ S.faces) :
    ContinuousOn (S.charMap hF) (Metric.closedBall 0 1) ∧
    S.charMap hF '' Metric.closedBall 0 1 = closure F ∧
    HomeomorphOn (S.charMap hF) (Metric.ball 0 1) F ∧
    (∀ i, IsLine ((S.path hF).elem i) →
      ∃ e ∈ S.edges,
        HomeomorphOn (S.charMap hF)
          (Subtype.val '' (S.path hF).elem i) e) ∧
    (∀ i, IsPoint ((S.path hF).elem i) →
      S.charMap hF '' (Subtype.val '' (S.path hF).elem i)
        ∈ S.vertices) :=
  (S.boundary F hF).choose_spec.choose_spec

/-- 
an arc between consecutive points on a simple path maps onto
an edge incident to the images of those points
-/
lemma image_arc (hF : F ∈ S.faces)
    {i j : Fin ((S.path hF).m + 1)}
    (hi : IsLine ((S.path hF).elem i))
    {a : UnitCircle}
    (ha : (S.path hF).elem j = {a})
    (haα : a ∈ closure ((S.path hF).elem i)) :
    S.charMap hF '' (Subtype.val '' (S.path hF).elem i) ∈ S.edges ∧
    {S.charMap hF a} ∈ S.vertices ∧
    Incident {S.charMap hF a}
      (S.charMap hF '' (Subtype.val '' (S.path hF).elem i)) := by
  obtain ⟨hc, _, _, hii, hiii⟩ := S.charMap_spec hF
  obtain ⟨e, he, hφ⟩ := hii i hi
  have hv := hiii j ⟨a, ha⟩
  rw [ha, Set.image_singleton, Set.image_singleton] at hv
  refine ⟨hφ.image_eq ▸ he, hv,
    incident_of_mem_closure ⟨_, rfl, ?_⟩⟩
  have hsub :
      closure (Subtype.val '' (S.path hF).elem i) ⊆
        Metric.closedBall (0 : Plane) 1 :=
    closure_minimal
      (by 
        rintro _ ⟨x, _, rfl⟩
        exact Metric.sphere_subset_closedBall x.property)
      Metric.isClosed_closedBall
  exact (hc.mono hsub).image_closure
    ⟨a, closure_subtype.mp haα, rfl⟩

/-- partition elements sharing a point are equal -/
private lemma eq_of_mem
    {A B : Set M}
    (hA : A ∈ S.elements)
    (hB : B ∈ S.elements)
    {x : M} (hxA : x ∈ A) (hxB : x ∈ B) :
    A = B :=
  Setoid.eq_of_mem_eqv_class S.isPartition.2 hA hxA hB hxB

/-- a vertex or edge cannot equal a face -/
private lemma elem_ne_face
    {A : Set M}
    (hA : A ∈ S.vertices ∪ S.edges)
    (hF : F ∈ S.faces) :
    A ≠ F := by
  rintro rfl
  rcases hA with hv | he
  · exact
      (shapes_not_homeomorphic.2.1 _ _
        (S.isPoint_of_mem _ hv)
        (S.isDisk_of_mem _ hF)).false
        (Homeomorph.refl _)
  · exact
      (shapes_not_homeomorphic.2.2 _ _
        (S.isLine_of_mem _ he)
        (S.isDisk_of_mem _ hF)).false
        (Homeomorph.refl _)

/-- every point of the boundary circle maps into a vertex or edge -/
private lemma charMap_mem_elem
    (hF : F ∈ S.faces) (x : UnitCircle) :
    ∃ A ∈ S.vertices ∪ S.edges, S.charMap hF x ∈ A := by
  obtain ⟨_, _, _, hii, hiii⟩ := S.charMap_spec hF
  obtain ⟨j, hxj⟩ := (S.path hF).exists_mem_elem x
  rcases (S.path hF).isPoint_or_arc j with hp | ⟨_, hl⟩
  · exact ⟨_, Or.inl (hiii j hp),
      ⟨x, ⟨x, hxj, rfl⟩, rfl⟩⟩
  · obtain ⟨e, he, hφ⟩ := hii j hl
    exact ⟨e, Or.inr he,
      hφ.image_eq ▸ ⟨x, ⟨x, hxj, rfl⟩, rfl⟩⟩

/-- the characteristic map sends the circle onto the face boundary -/
lemma charMap_image_sphere (hF : F ∈ S.faces) :
    S.charMap hF '' Metric.sphere 0 1 = closure F \ F := by
  obtain ⟨_, himg, hi, _, _⟩ := S.charMap_spec hF
  rw [← himg, ← Metric.ball_union_sphere, Set.image_union,
    hi.image_eq, Set.union_sdiff_left]
  refine (sdiff_eq_left.mpr (Set.disjoint_left.mpr ?_)).symm
  rintro _ ⟨x, hx, rfl⟩ hxF
  obtain ⟨A, hA, hxA⟩ :=
    S.charMap_mem_elem hF ⟨x, hx⟩
  apply S.elem_ne_face hA hF
  apply S.eq_of_mem ?_ (Or.inr hF) hxA hxF
  rcases hA with hv | he
  · exact Or.inl (Or.inl hv)
  · exact Or.inl (Or.inr he)

/-- cyclic sequence of images of boundary pieces of a face -/
noncomputable def boundingPath (hF : F ∈ S.faces) : Cycle (Set M) :=
  (List.ofFn fun i =>
    S.charMap hF '' (Subtype.val '' (S.path hF).elem i) :
      Cycle (Set M))

/-- union of bounding-path pieces is face boundary -/
lemma frontier_face (hF : F ∈ S.faces) :
    closure F \ F = ⋃₀ { s | s ∈ S.boundingPath hF} := by
  rw [← S.charMap_image_sphere hF]
  ext y
  simp only [boundingPath, Set.mem_sUnion, mem_ofPred_eq,
    Cycle.mem_coe_iff, List.mem_ofFn]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨j, hxj⟩ :=
      (S.path hF).exists_mem_elem ⟨x, hx⟩
    exact ⟨_, ⟨j, rfl⟩,
      ⟨x, ⟨⟨x, hx⟩, hxj, rfl⟩, rfl⟩⟩
  · rintro ⟨t, ⟨i, rfl⟩, hy⟩
    obtain ⟨_, ⟨z, _, rfl⟩, rfl⟩ := hy
    exact ⟨z, z.property, rfl⟩

/-- the face boundary is connected -/
lemma isConnected_frontier_face (hF : F ∈ S.faces) :
    IsConnected (closure F \ F) := by
  have hrank : 1 < Module.rank ℝ Plane := by
    rw [Complex.rank_real_complex]
    norm_num
  rw [← S.charMap_image_sphere hF]
  exact (isConnected_sphere hrank 0 zero_le_one).image _
    ((S.charMap_spec hF).1.mono Metric.sphere_subset_closedBall)

/-- Every point of the manifold belongs to the closure of some face. -/
lemma iUnion_closure_faces [T2Space M] :
    ⋃ F ∈ S.faces, closure F = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_contra hx
  have hW : IsOpen (⋃ F ∈ S.faces, closure F)ᶜ :=
    (S.finite_faces.isClosed_biUnion
      fun F _ => isClosed_closure).isOpen_compl
  obtain ⟨D, hDW, _, _, hD⟩ :=
    S.isTwoManifold.exists_disk_subset hW hx
  refine not_disk_subset_finite_union hD
    (S.finite_vertices.union S.finite_edges) ?_ ?_
  · rintro s (hs | hs)
    · exact Or.inl (S.isPoint_of_mem s hs)
    · exact Or.inr (S.isLine_of_mem s hs)
  · intro y hy
    obtain ⟨A, ⟨hA, hyA⟩, _⟩ := S.isPartition.2 y
    rcases hA with hA | hA
    · exact ⟨A, hA, hyA⟩
    · exact
        (hDW hy (Set.mem_biUnion hA (subset_closure hyA))).elim

/-- Every subdivision element is incident to some face. -/
lemma exists_face_incident [T2Space M]
    {A : Set M} (hA : A ∈ S.elements) :
    ∃ F ∈ S.faces, Incident A F := by
  have hne : A.Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro hempty
    exact S.isPartition.1 (hempty ▸ hA)
  obtain ⟨x, hxA⟩ := hne
  have hxcover : x ∈ ⋃ F ∈ S.faces, closure F := by
    rw [iUnion_closure_faces (S := S)]
    trivial
  obtain ⟨F, hFx⟩ := Set.mem_iUnion.mp hxcover
  obtain ⟨hF, hxF⟩ := Set.mem_iUnion.mp hFx
  exact ⟨F, hF, incident_of_mem_closure ⟨x, hxA, hxF⟩⟩

/-- Every edge lies entirely in the boundary of some face. -/
lemma edge_subset_frontier [T2Space M]
    {e : Set M} (he : e ∈ S.edges) :
    ∃ F ∈ S.faces, e ⊆ closure F \ F := by
  have hne : e.Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro hempty
    exact S.isPartition.1
      (hempty ▸ Or.inl (Or.inr he))
  obtain ⟨x, hx⟩ := hne
  have hxcover : x ∈ ⋃ F ∈ S.faces, closure F := by
    rw [iUnion_closure_faces (S := S)]
    trivial
  obtain ⟨F, hFx⟩ := Set.mem_iUnion.mp hxcover
  obtain ⟨hF, hxF⟩ := Set.mem_iUnion.mp hFx
  have hxF' : x ∉ F := by
    intro hxface
    exact S.elem_ne_face (Or.inr he) hF
      (S.eq_of_mem (Or.inl (Or.inr he))
        (Or.inr hF) hx hxface)
  refine ⟨F, hF, ?_⟩
  rw [← S.charMap_image_sphere hF]
  obtain ⟨y, hy, rfl⟩ :
      x ∈ S.charMap hF '' Metric.sphere 0 1 :=
    S.charMap_image_sphere hF ▸ ⟨hxF, hxF'⟩
  obtain ⟨_, _, _, hii, hiii⟩ := S.charMap_spec hF
  obtain ⟨j, hyj⟩ :=
    (S.path hF).exists_mem_elem ⟨y, hy⟩
  rcases (S.path hF).isPoint_or_arc j with hp | ⟨_, hl⟩
  · exfalso
    have hv := hiii j hp
    have hve := S.eq_of_mem
      (Or.inl (Or.inl hv))
      (Or.inl (Or.inr he))
      ⟨y, ⟨⟨y, hy⟩, hyj, rfl⟩, rfl⟩ hx
    have hpoint : IsPoint e :=
      hve ▸ S.isPoint_of_mem _ hv
    exact
      (shapes_not_homeomorphic.1 e e hpoint
        (S.isLine_of_mem e he)).false (Homeomorph.refl e)
  · obtain ⟨e', he', hφ⟩ := hii j hl
    obtain rfl : e' = e := S.eq_of_mem
      (Or.inl (Or.inr he'))
      (Or.inl (Or.inr he))
      (hφ.image_eq ▸ ⟨y, ⟨⟨y, hy⟩, hyj, rfl⟩, rfl⟩) hx
    rw [← hφ.image_eq]
    rintro _ ⟨_, ⟨z, _, rfl⟩, rfl⟩
    exact ⟨z, z.property, rfl⟩

/-- the endpoints of an edge are its incident vertices -/
def endpoints (S : Subdivision M) (e : Set M) : Set (Set M) :=
  {v ∈ S.vertices | Incident v e}

/-- a loop is an edge with exactly one endpoint vertex -/
def IsLoop (S : Subdivision M) (e : Set M) : Prop :=
  ∃ v, S.endpoints e = {v}

/-- An edge's closure adds two vertex points, possibly equal. -/
lemma closure_edge [T2Space M] {e : Set M} (he : e ∈ S.edges) :
    ∃ p q, {p} ∈ S.vertices ∧ {q} ∈ S.vertices ∧
      closure e = e ∪ {p, q} := by
  obtain ⟨F, hF, heF⟩ := S.edge_subset_frontier he
  obtain ⟨x, hx⟩ :=
    Set.nonempty_iff_ne_empty.mpr fun h0 =>
      S.isPartition.1 (h0 ▸ Or.inl (Or.inr he))
  obtain ⟨hc, _, _, hii, hiii⟩ := S.charMap_spec hF
  rw [← S.charMap_image_sphere hF] at heF
  obtain ⟨y, hy, rfl⟩ := heF hx
  let π := S.path hF
  obtain ⟨j, hyj⟩ := π.exists_mem_elem ⟨y, hy⟩
  have hyφ : ∀ k, (⟨y, hy⟩ : UnitCircle) ∈ π.elem k →
      S.charMap hF y ∈
        S.charMap hF '' (Subtype.val '' π.elem k) :=
    fun k hk => ⟨y, ⟨⟨y, hy⟩, hk, rfl⟩, rfl⟩
  rcases π.isPoint_or_arc j with hp | ⟨hjo, hjl⟩
  · exfalso
    have hv := hiii j hp
    have hve := S.eq_of_mem
      (Or.inl (Or.inl hv)) (Or.inl (Or.inr he))
      (hyφ j hyj) hx
    have hpoint : IsPoint e :=
      hve ▸ S.isPoint_of_mem _ hv
    exact
      (shapes_not_homeomorphic.1 e e hpoint
        (S.isLine_of_mem e he)).false (Homeomorph.refl e)
  · obtain ⟨e', he', hφ⟩ := hii j hjl
    obtain rfl : e' = e := S.eq_of_mem
      (Or.inl (Or.inr he')) (Or.inl (Or.inr he))
      (hφ.image_eq ▸ hyφ j hyj) hx
    have hm : π.m ≠ 0 := by
      intro hm
      apply hjl.not_isCompact
      convert (isCompact_univ : IsCompact (Set.univ : Set UnitCircle))
      apply Set.eq_univ_of_forall
      intro z
      obtain ⟨k, hk⟩ := π.exists_mem_elem z
      obtain rfl : k = j := Fin.ext (by
        have := k.isLt
        have := j.isLt
        omega)
      exact hk
    have hprev : j - 1 ≠ j := by
      simpa [sub_eq_self] using hm
    have hnext : j + 1 ≠ j := by
      simpa using hm
    obtain ⟨a, ha, _⟩ :=
      π.exists_eq_singleton_mem_closure hjo hprev
        (by simpa using (π.adjacent (j - 1)).isPreconnected)
    obtain ⟨b, hb, _⟩ :=
      π.exists_eq_singleton_mem_closure hjo hnext
        (by simpa [Set.union_comm] using
          (π.adjacent j).isPreconnected)
    have hv : ∀ k c, π.elem k = {c} →
        {S.charMap hF c} ∈ S.vertices := by
      intro k c hk
      have hvertex := hiii k ⟨c, hk⟩
      rwa [hk, Set.image_singleton, Set.image_singleton] at hvertex
    refine ⟨S.charMap hF a, S.charMap hF b,
      hv _ _ ha, hv _ _ hb, ?_⟩
    let T := Subtype.val '' π.elem j
    have hsub : closure T ⊆ Metric.closedBall (0 : Plane) 1 :=
      closure_minimal
        (by
          rintro _ ⟨z, _, rfl⟩
          exact Metric.sphere_subset_closedBall z.property)
        Metric.isClosed_closedBall
    have hcl :
        closure (S.charMap hF '' T) =
          S.charMap hF '' closure T := by
      apply Set.Subset.antisymm
      · apply closure_minimal (Set.image_mono subset_closure)
        exact
          (((isCompact_closedBall 0 1).of_isClosed_subset
            isClosed_closure hsub).image_of_continuousOn
              (hc.mono hsub)).isClosed
      · exact (hc.mono hsub).image_closure
    rw [← hφ.image_eq, hcl,
      isClosed_sphere.isClosedEmbedding_subtypeVal.closure_image_eq,
      π.alternate j ⟨hjo, hjl⟩, ha, hb]
    ext z
    simp only [Set.image_union, Set.image_singleton, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

/-- A Hausdorff subdivided manifold is compact. -/
lemma compactSpace (S : Subdivision M) [T2Space M] :
    CompactSpace M := by
  refine ⟨?_⟩
  rw [← iUnion_closure_faces (S := S)]
  refine S.finite_faces.isCompact_biUnion fun F hF => ?_
  rw [← (S.charMap_spec hF).2.1]
  exact (isCompact_closedBall 0 1).image_of_continuousOn
    (S.charMap_spec hF).1

/-- Every edge has two endpoint vertices, possibly equal. -/
lemma endpoints_card [T2Space M]
    {e : Set M} (he : e ∈ S.edges) :
    ∃ u v, S.endpoints e = {u, v} := by
  obtain ⟨p, q, hp, hq, hcl⟩ := S.closure_edge he
  have : CompactSpace M := S.compactSpace
  refine ⟨{p}, {q}, Set.ext fun v => ⟨?_, ?_⟩⟩
  · rintro ⟨hv, hinc⟩
    obtain ⟨r, rfl⟩ := S.isPoint_of_mem v hv
    have hr : r ∈ closure e := by
      by_contra hr
      apply hinc
      apply Filter.disjoint_iff.mp
      rw [nhdsSet_singleton]
      exact (disjoint_nhdsSet_nhds.mpr hr).symm
    have hre : r ∉ e := by
      intro h
      have heq : ({r} : Set M) = e :=
        S.eq_of_mem (Or.inl (Or.inl hv))
          (Or.inl (Or.inr he)) rfl h
      have hpoint : IsPoint e :=
        heq ▸ S.isPoint_of_mem _ hv
      exact
        (shapes_not_homeomorphic.1 e e hpoint
          (S.isLine_of_mem e he)).false (Homeomorph.refl e)
    rcases (hcl ▸ hr : r ∈ e ∪ {p, q}) with h | rfl | rfl
    · exact (hre h).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨hp, incident_of_mem_closure
        ⟨p, rfl, hcl ▸ Or.inr (Or.inl rfl)⟩⟩
    · exact ⟨hq, incident_of_mem_closure
        ⟨q, rfl, hcl ▸ Or.inr (Or.inr rfl)⟩⟩

/-- The closure of a loop is homeomorphic to the circle. -/
lemma closure_loop_homeomorph_circle [T2Space M]
    {e : Set M} (he : e ∈ S.edges) (hl : S.IsLoop e) :
    Nonempty (closure e ≃ₜ UnitCircle) := by
  obtain ⟨p, q, hp, hq, hcl⟩ := S.closure_edge he
  obtain ⟨v, hv⟩ := hl
  have hend : ∀ r, {r} ∈ S.vertices →
      r ∈ closure e → ({r} : Set M) = v := by
    intro r hr hrc
    exact Set.mem_singleton_iff.mp
      (hv ▸ ⟨hr, incident_of_mem_closure ⟨r, rfl, hrc⟩⟩)
  obtain rfl : q = p := Set.singleton_eq_singleton_iff.mp
    ((hend q hq (hcl ▸ Or.inr (Or.inr rfl))).trans
      (hend p hp (hcl ▸ Or.inr (Or.inl rfl))).symm)
  rw [Set.pair_eq_singleton] at hcl
  have hqe : q ∉ e := by
    intro h
    have heq : ({q} : Set M) = e :=
      S.eq_of_mem (Or.inl (Or.inl hp))
        (Or.inl (Or.inr he)) rfl h
    have hpoint : IsPoint e :=
      heq ▸ S.isPoint_of_mem _ hp
    exact
      (shapes_not_homeomorphic.1 e e hpoint
        (S.isLine_of_mem e he)).false (Homeomorph.refl e)
  have : CompactSpace M := S.compactSpace
  have : CompactSpace (closure e) :=
    isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have hrange :
      Set.range (Set.inclusion (subset_closure : e ⊆ closure e)) =
        {⟨q, hcl ▸ Or.inr rfl⟩}ᶜ := by
    rw [Set.range_inclusion]
    ext ⟨z, hz⟩
    simp only [mem_ofPred_eq, Set.mem_compl_iff,
      Set.mem_singleton_iff, Subtype.mk.injEq]
    constructor
    · intro hze hzq
      exact hqe (hzq ▸ hze)
    · intro hzq
      rw [hcl] at hz
      exact hz.resolve_right hzq
  obtain ⟨g⟩ := S.isLine_of_mem e he
  exact ⟨(OnePoint.equivOfIsEmbeddingOfRangeEq _ _
    (IsEmbedding.inclusion subset_closure) hrange).symm.trans
      (g.onePointCongr.trans onePointIooHomeomorph)⟩

end Subdivision

end GuibasStolfi

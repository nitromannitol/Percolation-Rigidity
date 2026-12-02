import Mathlib.Topology.Connected.Basic

/-!
# Components on one side of a cut

A connected side of a separating set is a component of the cut domain when the
remaining part of the original boundary lies on the other side.
-/

open Set

set_option autoImplicit false

/-- Localize one side of `K` inside `U` and identify it as a component of `U \ γ`. -/
theorem component_of_cut_side {X : Type*} [TopologicalSpace X]
    {J K γ U V B E : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hUVJ : U ∪ V = Jᶜ)
    (hB : IsOpen B) (hE : IsOpen E) (hBc : IsPreconnected B)
    (hBE : Disjoint B E) (hBEK : B ∪ E = Kᶜ)
    (hfrontier : frontier B = K) (hJE : J \ K ⊆ E)
    (hKJγ : K ⊆ J ∪ γ) (hγK : γ ⊆ K)
    (hKU : (K ∩ U).Nonempty) :
    B ⊆ U \ γ ∧ ∀ z ∈ B, connectedComponentIn (U \ γ) z = B := by
  classical
  have hBK : B ⊆ Kᶜ := by
    intro x hx
    rw [← hBEK]
    exact Or.inl hx
  have hUJ : U ⊆ Jᶜ := by
    intro x hx
    rw [← hUVJ]
    exact Or.inl hx
  have hBJ : B ⊆ Jᶜ := by
    intro x hx hxJ
    by_cases hxK : x ∈ K
    · exact hBK hx hxK
    · exact (Set.disjoint_left.mp hBE hx) (hJE ⟨hxJ, hxK⟩)
  have hBUne : (B ∩ U).Nonempty := by
    obtain ⟨p, hpK, hpU⟩ := hKU
    have hpfrontier : p ∈ frontier B := by
      rw [hfrontier]
      exact hpK
    obtain ⟨x, hxU, hxB⟩ :=
      _root_.mem_closure_iff.mp (frontier_subset_closure hpfrontier) U hU hpU
    exact ⟨x, hxB, hxU⟩
  have hBU : B ⊆ U := by
    apply hBc.subset_left_of_subset_union hU hV hUV ?_ hBUne
    rw [hUVJ]
    exact hBJ
  have hBcut : B ⊆ U \ γ := by
    intro x hx
    exact ⟨hBU hx, fun hxγ => hBK hx (hγK hxγ)⟩
  have hcutK : U \ γ ⊆ Kᶜ := by
    intro x hx hxK
    rcases hKJγ hxK with hxJ | hxγ
    · exact hUJ hx.1 hxJ
    · exact hx.2 hxγ
  refine ⟨hBcut, ?_⟩
  intro z hz
  refine subset_antisymm ?_ (hBc.subset_connectedComponentIn hz hBcut)
  apply isPreconnected_connectedComponentIn.subset_left_of_subset_union hB hE hBE ?_
    ⟨z, mem_connectedComponentIn (hBcut hz), hz⟩
  rw [hBEK]
  exact (connectedComponentIn_subset _ _).trans hcutK

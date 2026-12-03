import Rigidity.Proofs.Topology.TwoArcCircle

/-!
# A circle formed by a crosscut and a boundary arc

A simple crosscut and a simple boundary arc with the same endpoints form an embedded circle.
-/

open Set Function
open Rigidity.Proofs.Topology.Polyomino
open Rigidity.Proofs.Section5.JordanLoop

namespace Rigidity.Proofs.Topology

/-- A crosscut of an open set and a boundary arc with the same endpoints meet exactly at
those endpoints, and their union is the image of an embedded circle. -/
theorem crosscut_boundary_circle {U : Set E2} (hU : IsOpen U) {a b : E2}
    (p q : Path a b) (hp : Injective p) (hq : Injective q)
    (hpU : ∀ t : unitInterval, (0 : ℝ) < t → (t : ℝ) < 1 → p t ∈ U)
    (hqU : range q ⊆ frontier U) :
    range p ∩ range q = {a, b} ∧
      ∃ f : Circle → E2, Continuous f ∧ Injective f ∧ range f = range p ∪ range q := by
  have hinter : range p ∩ range q ⊆ {a, b} := by
    rintro x ⟨⟨t, rfl⟩, hxq⟩
    by_cases ht0 : t = 0
    · subst t
      simp only [Path.source, mem_insert_iff, mem_singleton_iff, true_or]
    by_cases ht1 : t = 1
    · subst t
      simp only [Path.target, mem_insert_iff, mem_singleton_iff, or_true]
    have htpos : (0 : ℝ) < t := lt_of_le_of_ne t.property.1
      (Ne.symm (unitInterval.coe_ne_zero.mpr ht0))
    have htlt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2
      (unitInterval.coe_ne_one.mpr ht1)
    have hf := hqU hxq
    exact False.elim ((disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hU)) hf
      (hpU t htpos htlt))
  refine ⟨subset_antisymm hinter ?_, two_arc_circle p q hp hq hinter⟩
  intro x hx
  simp only [mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact ⟨p.source_mem_range, q.source_mem_range⟩
  · exact ⟨p.target_mem_range, q.target_mem_range⟩

end Rigidity.Proofs.Topology

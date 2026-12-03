import Rigidity.Proofs.S2.JordanCurves
import Rigidity.Proofs.Topology.Polyomino.Jordan

/-!
# A circle formed by two arcs

Two simple paths with the same endpoints and no other common points form a circle.
-/

open Set Function
open Rigidity.Proofs.Section5.JordanLoop
open Rigidity.Proofs.Topology.Polyomino

namespace Rigidity.Proofs.Topology

/-- The union of two simple arcs meeting only at their endpoints is the image of an
embedded circle. The circle is obtained by following the first arc and reversing the second. -/
theorem two_arc_circle {a b : E2} (p q : Path a b)
    (hp : Injective p) (hq : Injective q)
    (hinter : range p ∩ range q ⊆ {a, b}) :
    ∃ f : Circle → E2, Continuous f ∧ Injective f ∧ range f = range p ∪ range q := by
  let β : Path a a := p.trans q.symm
  have hi : InjOn β (Ico 0 1) := by
    apply Rigidity.Proofs.S2.injOn_trans_Ico p q.symm hp
      (Rigidity.Proofs.S2.injective_symm hq)
    simpa only [Path.symm_range] using hinter
  refine ⟨pathCircle β, continuous_pathCircle β, injective_pathCircle β hi, ?_⟩
  rw [range_pathCircle, Path.trans_range, Path.symm_range]

end Rigidity.Proofs.Topology

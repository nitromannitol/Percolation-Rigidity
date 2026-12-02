import Rigidity.External.RiemannMap.BoundedDomain
import Rigidity.Proofs.Topology.SimpleBoundaryComplex

/-! The Jordan boundary of a bounded simply connected domain with simple boundary points. -/

open Set
open Rigidity.Proofs.Section5 Rigidity.Section2

namespace Rigidity.Assembly

/-- Lemma 2.13 of the corrected paper (Rudin, Remark 14.20). A bounded simply
connected planar domain with simple boundary has boundary homeomorphic to a circle. -/
theorem simpleBoundaryJordan {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω)
    (hcompl : IsConnected (toSphere '' Ω)ᶜ)
    (hs : ∀ x ∈ frontier Ω, IsSimpleBoundaryPoint Ω x) :
    Nonempty (frontier Ω ≃ₜ Circle) := by
  obtain ⟨f, g, hf, hg, hgf, hfg, hfd, hgd⟩ :=
    External.RiemannMap.exists_conformalEquiv_ball_of_spherical_compl hΩ hb hc hcompl
  exact nonempty_frontier_homeomorph_circle_of_conformal hΩ hb hs hf hg hgf hfg hfd hgd

end Rigidity.Assembly

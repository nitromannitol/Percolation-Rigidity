import Rigidity.Proofs.Topology.JordanShortBoundaryArc

/-!
# Short injective boundary paths
-/

namespace MatedCRTHarmonic.Planar.Jordan.Arcs

open Metric Set Function Real

private theorem exists_interval_path
    (e : sphere (0 : Plane) 1 → Plane) (he : Topology.IsEmbedding e)
    {a b : ℝ} (hab : a < b)
    (hinj : InjOn (fun θ => e (param θ)) (Icc a b)) :
    ∃ p : Path (e (param a)) (e (param b)),
      Injective p ∧ range p ⊆ (fun θ => e (param θ)) '' Icc a b := by
  let h := (iccHomeoI a b hab).symm
  have hzero : (h 0 : ℝ) = a := by
    simp [h, iccHomeoI_symm_apply_coe]
  have hone : (h 1 : ℝ) = b := by
    simp [h, iccHomeoI_symm_apply_coe]
  let p : Path (e (param a)) (e (param b)) := {
    toFun := fun t => e (param (h t : ℝ))
    continuous_toFun := he.continuous.comp (continuous_param.comp
      (continuous_subtype_val.comp h.continuous))
    source' := by rw [hzero]
    target' := by rw [hone] }
  refine ⟨p, ?_, ?_⟩
  · intro s t hst
    apply h.injective
    apply Subtype.ext
    exact hinj (h s).property (h t).property hst
  · rintro z ⟨t, rfl⟩
    exact ⟨h t, (h t).property, rfl⟩

/-- Nearby distinct points of an embedded circle are joined by an injective
boundary path contained in the prescribed ball. -/
theorem exists_short_boundary_path
    (e : sphere (0 : Plane) 1 → Plane) (he : Topology.IsEmbedding e)
    (α ε : ℝ) (hε : 0 < ε) :
    ∃ δr : ℝ, 0 < δr ∧ δr ≤ ε ∧
      ∀ x ∈ range e, ∀ y ∈ range e,
        x ∈ ball (e (param α)) δr → y ∈ ball (e (param α)) δr → x ≠ y →
        ∃ p : Path x y, Injective p ∧
          range p ⊆ ball (e (param α)) ε ∧ range p ⊆ range e := by
  obtain ⟨δr, hδr, hδε, hshort⟩ := exists_short_boundary_arc e he α ε hε
  refine ⟨δr, hδr, hδε, ?_⟩
  intro x hx y hy hxball hyball hxy
  obtain ⟨a, b, hab, _, hend, hball, hinj⟩ := hshort x hx y hy hxball hyball hxy
  obtain ⟨p, hp, hrange⟩ := exists_interval_path e he hab hinj
  have hboundary : range p ⊆ range e := by
    rintro z hz
    obtain ⟨θ, _, rfl⟩ := hrange hz
    exact ⟨param θ, rfl⟩
  rcases hend with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · subst x
    subst y
    exact ⟨p, hp, hrange.trans hball, hboundary⟩
  · subst x
    subst y
    refine ⟨p.symm, ?_, ?_, ?_⟩
    · exact hp.comp unitInterval.symm_bijective.injective
    · simpa only [Path.symm_range] using hrange.trans hball
    · simpa only [Path.symm_range] using hboundary

end MatedCRTHarmonic.Planar.Jordan.Arcs

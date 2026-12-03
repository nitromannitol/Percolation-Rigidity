import Rigidity.Proofs.Topology.JordanParameterNeighborhood

/-!
# Short boundary arcs near a point of an embedded circle
-/

namespace MatedCRTHarmonic.Planar.Jordan.Arcs

open Metric Set Function Real

/-- Nearby distinct points of an embedded circle are endpoints, in either order, of
one short angular interval whose image lies in the prescribed ball. -/
theorem exists_short_boundary_arc
    (e : sphere (0 : Plane) 1 → Plane) (he : Topology.IsEmbedding e)
    (α ε : ℝ) (hε : 0 < ε) :
    ∃ δr : ℝ, 0 < δr ∧ δr ≤ ε ∧
      ∀ x ∈ range e, ∀ y ∈ range e,
        x ∈ ball (e (param α)) δr → y ∈ ball (e (param α)) δr → x ≠ y →
        ∃ a b : ℝ, a < b ∧ b - a < 2 * π ∧
          ((e (param a) = x ∧ e (param b) = y) ∨
           (e (param a) = y ∧ e (param b) = x)) ∧
          (fun θ => e (param θ)) '' Icc a b ⊆ ball (e (param α)) ε ∧
          InjOn (fun θ => e (param θ)) (Icc a b) := by
  obtain ⟨δ, hδ, hδπ, hsmall, ρ, hρ, hnear⟩ :=
    exists_small_parameter_interval e he α ε hε
  refine ⟨min ρ ε, lt_min hρ hε, min_le_right _ _, ?_⟩
  intro x hx y hy hxball hyball hxy
  obtain ⟨s, hs, hsx⟩ := hnear x hx (ball_subset_ball (min_le_left _ _) hxball)
  obtain ⟨t, ht, hty⟩ := hnear y hy (ball_subset_ball (min_le_left _ _) hyball)
  have hst : s ≠ t := by
    intro h
    apply hxy
    rw [← hsx, ← hty, h]
  have hab : min s t < max s t := by
    rcases lt_or_gt_of_ne hst with h | h
    · simpa only [min_eq_left h.le, max_eq_right h.le] using h
    · simpa only [min_eq_right h.le, max_eq_left h.le] using h
  have hleft : α - δ < min s t := lt_min hs.1 ht.1
  have hright : max s t < α + δ := max_lt hs.2 ht.2
  have hlen : max s t - min s t < 2 * π := by linarith
  refine ⟨min s t, max s t, hab, hlen, ?_, ?_, ?_⟩
  · rcases le_total s t with h | h
    · left
      simpa only [min_eq_left h, max_eq_right h] using And.intro hsx hty
    · right
      simpa only [min_eq_right h, max_eq_left h] using And.intro hty hsx
  · rintro z ⟨θ, hθ, rfl⟩
    apply hsmall θ
    apply abs_le.mpr
    constructor <;> linarith [hθ.1, hθ.2]
  · intro u hu v hv huv
    exact param_injOn hlen hu hv (he.injective huv)

end MatedCRTHarmonic.Planar.Jordan.Arcs

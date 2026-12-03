import Rigidity.Proofs.Topology.SimpleBoundaryComplex

/-! # Transfer of complex paths to the Euclidean plane -/

open Set

namespace Rigidity.Section2

/-- The inverse plane chart transfers an injective complex path, its boundary endpoints,
interior points, and ball containment to the Euclidean plane. -/
theorem plane_crosscut_of_complex
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)} {ε : ℝ}
    {a b : ℂ} (γ : Path a b)
    (hγ : Function.Injective γ)
    (ha : a ∈ frontier (planeToComplex '' Ω))
    (hb : b ∈ frontier (planeToComplex '' Ω))
    (hinterior : ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 →
      γ t ∈ planeToComplex '' Ω)
    (hball : range γ ⊆ Metric.ball (planeToComplex x) ε) :
    let p := γ.map planeToComplex.symm.continuous
    Function.Injective p ∧
      planeToComplex.symm a ∈ frontier Ω ∧
      planeToComplex.symm b ∈ frontier Ω ∧
      (∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 → p t ∈ Ω) ∧
      range p ⊆ Metric.ball x ε := by
  have hfrontier : ∀ {z : ℂ}, z ∈ frontier (planeToComplex '' Ω) →
      planeToComplex.symm z ∈ frontier Ω := by
    intro z hz
    have heq := planeToComplex.toHomeomorph.image_frontier Ω
    change planeToComplex '' frontier Ω = frontier (planeToComplex '' Ω) at heq
    rw [← heq] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hy
  refine ⟨?_, hfrontier ha, hfrontier hb, ?_, ?_⟩
  · exact planeToComplex.symm.injective.comp hγ
  · intro t ht0 ht1
    obtain ⟨y, hy, heq⟩ := hinterior t ht0 ht1
    change planeToComplex.symm (γ t) ∈ Ω
    rw [← heq, LinearIsometryEquiv.symm_apply_apply]
    exact hy
  · rintro _ ⟨t, rfl⟩
    change planeToComplex.symm (γ t) ∈ Metric.ball x ε
    have ht := hball ⟨t, rfl⟩
    simpa only [Metric.mem_ball, ← planeToComplex.dist_map,
      LinearIsometryEquiv.apply_symm_apply] using ht

end Rigidity.Section2

import Rigidity.Proofs.Topology.SimpleBoundary
import Rigidity.Proofs.Topology.ConformalBoundaryUniqueness
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Simple boundaries in complex coordinates -/

open Set Filter Topology

namespace Rigidity.Section2

noncomputable section

/-- Identify the Euclidean plane with the complex numbers using the real and imaginary axes. -/
def planeToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

private theorem plane_frontier_of_complex {Ω : Set (EuclideanSpace ℝ (Fin 2))} {z : ℂ}
    (hz : z ∈ frontier (planeToComplex '' Ω)) : planeToComplex.symm z ∈ frontier Ω := by
  have h : z ∈ planeToComplex '' frontier Ω := by
    have heq := planeToComplex.toHomeomorph.image_frontier Ω
    change planeToComplex '' frontier Ω = frontier (planeToComplex '' Ω) at heq
    rw [heq]
    exact hz
  obtain ⟨x, hx, he⟩ := h
  simpa only [← he, LinearIsometryEquiv.symm_apply_apply] using hx

/-- Local path connectivity at the complex image of a simple boundary point. -/
theorem simpleBoundary_complex_joinedIn_ball
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    (hs : ∀ x ∈ frontier Ω, IsSimpleBoundaryPoint Ω x)
    {z : ℂ} (hz : z ∈ frontier (planeToComplex '' Ω)) :
    ∀ r > 0, ∃ δ > 0, ∀ a ∈ (planeToComplex '' Ω) ∩ Metric.ball z δ,
      ∀ b ∈ (planeToComplex '' Ω) ∩ Metric.ball z δ,
        JoinedIn ((planeToComplex '' Ω) ∩ Metric.ball z r) a b := by
  intro r hr
  have hx := plane_frontier_of_complex hz
  obtain ⟨δ, hδ, hj⟩ := (hs _ hx).exists_joinedIn_ball hΩ hx hr
  refine ⟨δ, hδ, ?_⟩
  intro a ha b hb
  have ha' : planeToComplex.symm a ∈ Ω ∩ Metric.ball (planeToComplex.symm z) δ := by
    constructor
    · obtain ⟨x, hx, rfl⟩ := ha.1
      simpa using hx
    · simpa only [Metric.mem_ball, planeToComplex.symm.dist_map] using ha.2
  have hb' : planeToComplex.symm b ∈ Ω ∩ Metric.ball (planeToComplex.symm z) δ := by
    constructor
    · obtain ⟨x, hx, rfl⟩ := hb.1
      simpa using hx
    · simpa only [Metric.mem_ball, planeToComplex.symm.dist_map] using hb.2
  have h := (hj _ ha' _ hb').map planeToComplex.continuous
  have hsub : planeToComplex '' (Ω ∩ Metric.ball (planeToComplex.symm z) r) ⊆
      (planeToComplex '' Ω) ∩ Metric.ball z r := by
    rintro _ ⟨x, ⟨hxΩ, hxball⟩, rfl⟩
    refine ⟨⟨x, hxΩ, rfl⟩, ?_⟩
    simpa only [Metric.mem_ball, ← planeToComplex.dist_map, LinearIsometryEquiv.apply_symm_apply]
      using hxball
  simpa only [LinearIsometryEquiv.apply_symm_apply] using h.mono hsub

/-- Every complex image of a simple boundary point is accessible from within the domain. -/
theorem simpleBoundary_complex_access
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hs : ∀ x ∈ frontier Ω, IsSimpleBoundaryPoint Ω x)
    {z : ℂ} (hz : z ∈ frontier (planeToComplex '' Ω)) :
    ∃ γ : ℝ → ℂ, ContinuousOn γ (Ico 0 1) ∧
      MapsTo γ (Ico 0 1) (planeToComplex '' Ω) ∧ Tendsto γ (𝓝[<] 1) (𝓝 z) := by
  have hx := plane_frontier_of_complex hz
  obtain ⟨u, hu, hulim⟩ := mem_closure_iff_seq_limit.mp (frontier_subset_closure hx)
  obtain ⟨γ, hγc, hγΩ, hγx, _⟩ := hs _ hx u hu hulim
  refine ⟨planeToComplex ∘ γ, planeToComplex.continuous.comp_continuousOn hγc, ?_, ?_⟩
  · intro t ht
    exact ⟨γ t, hγΩ ht, rfl⟩
  · simpa only [LinearIsometryEquiv.apply_symm_apply] using
      (planeToComplex.continuous.continuousAt.tendsto.comp hγx)

/-- The frontier of a bounded plane domain with simple boundary is a circle when its
    complex image is conformally equivalent to the disk. -/
theorem nonempty_frontier_homeomorph_circle_of_conformal
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hs : ∀ x ∈ frontier Ω, IsSimpleBoundaryPoint Ω x) {f g : ℂ → ℂ}
    (hf : MapsTo f (planeToComplex '' Ω) (Metric.ball 0 1))
    (hg : MapsTo g (Metric.ball 0 1) (planeToComplex '' Ω))
    (hgf : LeftInvOn g f (planeToComplex '' Ω)) (hfg : LeftInvOn f g (Metric.ball 0 1))
    (hfd : DifferentiableOn ℂ f (planeToComplex '' Ω))
    (hgd : DifferentiableOn ℂ g (Metric.ball 0 1)) : Nonempty (frontier Ω ≃ₜ Circle) := by
  have hU : IsOpen (planeToComplex '' Ω) := planeToComplex.toHomeomorph.isOpenMap _ hΩ
  have hUb : Bornology.IsBounded (planeToComplex '' Ω) :=
    planeToComplex.isometry.lipschitz.isBounded_image hb
  obtain ⟨h⟩ := nonempty_frontier_homeomorph_sphere_of_conformal hU hUb hf hg hgf hfg hfd hgd
    (fun _ hz => simpleBoundary_complex_joinedIn_ball hΩ hs hz)
    (fun _ hz => simpleBoundary_complex_access hs hz)
  let e := planeToComplex.toHomeomorph
  have htransport : frontier Ω ≃ₜ frontier (planeToComplex '' Ω) :=
    (e.image (frontier Ω)).trans (Homeomorph.setCongr (e.image_frontier Ω))
  exact ⟨htransport.trans h⟩

end
end Rigidity.Section2

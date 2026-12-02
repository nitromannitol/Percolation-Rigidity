import Rigidity.Proofs.Section5.Separation.Sphere

/-! Connectedness of planar complements from the sphere compactification. -/

open Set Topology Function Rigidity.External

namespace Rigidity.Proofs.Section5

/-- The exterior of a ball of the plane is preconnected. -/
theorem isPreconnected_norm_gt {R : ℝ} (hR : 0 ≤ R) :
    IsPreconnected {x : Plane | R < ‖x‖} := by
  have hrank : 1 < Module.rank ℝ Plane := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have heq : {x : Plane | R < ‖x‖} =
      (fun p : ℝ × Plane => p.1 • p.2) '' (Ioi R ×ˢ Metric.sphere (0 : Plane) 1) := by
    ext x
    constructor
    · intro hx
      have hx0 : ‖x‖ ≠ 0 := (hR.trans_lt hx).ne'
      refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨hx, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0]
      · simp only [smul_smul, mul_inv_cancel₀ hx0, one_smul]
    · rintro ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hv
      show R < ‖t • v‖
      rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos (hR.trans_lt ht)]
      exact ht
  rw [heq]
  exact (isPreconnected_Ioi.prod (isPreconnected_sphere hrank 0 1)).image _
    (continuous_fst.smul continuous_snd).continuousOn

private theorem isPreconnected_preimage_toSphere_of_cobounded {U : Set S2}
    (hUc : IsPreconnected U)
    (hU : sphereInfty ∈ U → toSphere ⁻¹' U ∈ Bornology.cobounded Plane) :
    IsPreconnected (toSphere ⁻¹' U) := by
  by_cases hN : sphereInfty ∈ U
  swap
  · have hUr : U ⊆ range toSphere := by
      rw [range_toSphere]
      intro w hw hw'
      rw [mem_singleton_iff] at hw'
      exact hN (hw' ▸ hw)
    rw [← isOpenEmbedding_toSphere.isInducing.isPreconnected_image,
      image_preimage_eq_of_subset hUr]
    exact hUc
  set O := toSphere ⁻¹' U with hOdef
  have hcob : O ∈ Bornology.cobounded Plane := hU hN
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Plane)).1
    (Bornology.isBounded_def.2 (by rwa [compl_compl]))
  set R' := max R 0 with hR'
  set E := {x : Plane | R' < ‖x‖} with hEdef
  have hEc : IsPreconnected E := isPreconnected_norm_gt (le_max_right _ _)
  have hEo : IsOpen E := isOpen_lt continuous_const continuous_norm
  have hEO : E ⊆ O := fun x hx => by
    by_contra hxO
    have := hR hxO
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact absurd (lt_of_le_of_lt (le_max_left R 0) hx) (not_lt.2 this)
  -- a neighbourhood of `∞` in `S²` whose points other than `∞` come from `E`
  set N := (toSphere '' Metric.closedBall (0 : Plane) R')ᶜ with hNdef
  have hNo : IsOpen N :=
    ((isCompact_closedBall _ _).image continuous_toSphere).isClosed.isOpen_compl
  have hNi : sphereInfty ∈ N := fun ⟨x, _, hx⟩ => toSphere_ne_infty x hx
  have hNE : ∀ x, toSphere x ∈ N → x ∈ E := fun x hx => by
    by_contra hxE
    exact hx ⟨x, by simpa [hEdef] using hxE, rfl⟩
  have key : ∀ u v : Set Plane, IsOpen u → IsOpen v → O ⊆ u ∪ v → (O ∩ v).Nonempty →
      O ∩ (u ∩ v) = ∅ → E ⊆ u → False := by
    intro u v hu hv hsub hOv huv hEu
    have ho₁ : IsOpen (toSphere '' u ∪ N) :=
      (isOpenEmbedding_toSphere.isOpenMap _ hu).union hNo
    have ho₂ : IsOpen (toSphere '' v) := isOpenEmbedding_toSphere.isOpenMap _ hv
    have hcov : U ⊆ (toSphere '' u ∪ N) ∪ toSphere '' v := by
      intro p hp
      by_cases hpN : p = sphereInfty
      · exact Or.inl (Or.inr (hpN ▸ hNi))
      · have : p ∈ range toSphere := by rw [range_toSphere]; exact hpN
        obtain ⟨x, rfl⟩ := this
        rcases hsub (show x ∈ O from hp) with hxu | hxv
        · exact Or.inl (Or.inl ⟨x, hxu, rfl⟩)
        · exact Or.inr ⟨x, hxv, rfl⟩
    obtain ⟨x, hxO, hxv⟩ := hOv
    obtain ⟨p, hyO, hp₁, ⟨y, hyv, rfl⟩⟩ := hUc _ _ ho₁ ho₂ hcov ⟨sphereInfty, hN, Or.inr hNi⟩
      ⟨toSphere x, hxO, ⟨x, hxv, rfl⟩⟩
    have hyu : y ∈ u := by
      rcases hp₁ with ⟨y', hy'u, e⟩ | hpN
      · exact toSphere_injective e ▸ hy'u
      · exact hEu (hNE y hpN)
    exact (Set.eq_empty_iff_forall_notMem.1 huv) y ⟨hyO, hyu, hyv⟩
  intro u v hu hv hsub hOu hOv
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hd : Disjoint (u ∩ E) (v ∩ E) := Set.disjoint_left.2 fun x hx hx' =>
    (Set.eq_empty_iff_forall_notMem.1 hne) x ⟨hEO hx.2, hx.1, hx'.1⟩
  rcases hEc.subset_or_subset (hu.inter hEo) (hv.inter hEo) hd
      (fun x hx => (hsub (hEO hx)).imp (fun h => ⟨h, hx⟩) (fun h => ⟨h, hx⟩)) with h | h
  · exact key u v hu hv hsub hOv hne fun x hx => (h hx).1
  · refine key v u hv hu (by rwa [union_comm]) hOu (by rwa [inter_comm u v] at hne)
      fun x hx => (h hx).1

/-- A preconnected open subset of `S²` is preconnected in the plane, also through `∞`. -/
theorem isPreconnected_preimage_toSphere {U : Set S2} (hU : IsOpen U) (hUc : IsPreconnected U) :
    IsPreconnected (toSphere ⁻¹' U) :=
  isPreconnected_preimage_toSphere_of_cobounded hUc fun hN =>
    tendsto_toSphere_cobounded (hU.mem_nhds hN)

/-- The complement of a bounded planar set is preconnected if its spherical complement is. -/
theorem isPreconnected_compl_of_isBounded_of_spherical_compl {Ω : Set Plane}
    (hΩ : Bornology.IsBounded Ω) (hc : IsPreconnected (toSphere '' Ω)ᶜ) :
    IsPreconnected Ωᶜ := by
  have heq : toSphere ⁻¹' (toSphere '' Ω)ᶜ = Ωᶜ := by
    rw [preimage_compl, preimage_image_eq _ toSphere_injective]
  rw [← heq]
  apply isPreconnected_preimage_toSphere_of_cobounded hc
  intro _
  rw [heq]
  exact Bornology.isBounded_def.1 hΩ

end Rigidity.Proofs.Section5

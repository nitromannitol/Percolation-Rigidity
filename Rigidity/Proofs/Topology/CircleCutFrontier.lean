import Rigidity.Proofs.Topology.CircleCutAngles

/-! Frontier points of continuously extended circular cuts. -/

open Set Filter Metric
open scoped Topology

namespace Rigidity.Section2

/-- A limit of an inverse image curve lies on the frontier when its original limit
lies outside the source and the inverse is continuous at interior points. -/
theorem mem_frontier_of_inverse_curve_limit {α X Y : Type*}
    [TopologicalSpace α] [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    {s : Set α} {D : Set X} {U : Set Y} {c : α → X} {F : α → Y}
    {f : Y → X} {g : X → Y} {a : α}
    (ha : a ∈ closure s) (hU : IsOpen U)
    (hc : ContinuousWithinAt c s a) (hF : ContinuousWithinAt F s a)
    (hcD : MapsTo c s D) (hgU : MapsTo g D U)
    (hinv : ∀ x ∈ D, f (g x) = x) (hF_eq : EqOn F (g ∘ c) s)
    (hf : ∀ y ∈ U, ContinuousAt f y) (hfD : MapsTo f U D) (haD : c a ∉ D) :
    F a ∈ frontier U := by
  have hclosure : F a ∈ closure U := hF.mem_closure ha (by
    intro t ht
    rw [hF_eq ht]
    exact hgU (hcD ht))
  have hnot : F a ∉ U := by
    intro hmem
    haveI : NeBot (𝓝[s] a) := mem_closure_iff_nhdsWithin_neBot.mp ha
    have hlim : Tendsto (f ∘ F) (𝓝[s] a) (𝓝 (f (F a))) :=
      (hf (F a) hmem).tendsto.comp hF
    have heq : (f ∘ F) =ᶠ[𝓝[s] a] c := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      change f (F t) = c t
      rw [hF_eq ht]
      exact hinv (c t) (hcD ht)
    have hident : f (F a) = c a := tendsto_nhds_unique_of_eventuallyEq hlim hc heq
    exact haD (hident ▸ hfD hmem)
  rw [frontier, hU.interior_eq]
  exact ⟨hclosure, hnot⟩

/-- The endpoints of the central arc are on the unit circle. -/
theorem circleCut_endpoint_mem_sphere {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    circleMap (-1 : ℂ) r (-Real.arccos (r / 2)) ∈ sphere (0 : ℂ) 1 ∧
    circleMap (-1 : ℂ) r (Real.arccos (r / 2)) ∈ sphere (0 : ℂ) 1 := by
  let α := Real.arccos (r / 2)
  have hα : 0 < α := Real.arccos_pos.mpr (by linarith)
  have hαπ : α < Real.pi := Real.arccos_lt_pi.mpr (by linarith)
  have hab : -α < α := by linarith
  have hclosure : closure (Ioo (-α) α) = Icc (-α) α := closure_Ioo hab.ne
  have hball : MapsTo (circleMap (-1 : ℂ) r) (Ioo (-α) α) (ball 0 1) := by
    intro t ht
    apply (circleMap_neg_one_mem_ball_iff hr hr1 ?_).2 ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hend (t : ℝ) (ht : t = -α ∨ t = α) : circleMap (-1 : ℂ) r t ∈ sphere 0 1 := by
    have htcl : t ∈ closure (Ioo (-α) α) := by
      rw [hclosure]
      rcases ht with rfl | rfl
      · exact ⟨le_rfl, hab.le⟩
      · exact ⟨hab.le, le_rfl⟩
    have hclosed : circleMap (-1 : ℂ) r t ∈ closure (ball 0 1) :=
      (continuous_circleMap (-1) r).continuousAt.continuousWithinAt.mem_closure htcl hball
    have hnot : circleMap (-1 : ℂ) r t ∉ ball 0 1 := by
      intro hm
      have htπ : t ∈ Ioo (-Real.pi) Real.pi := by rcases ht with rfl | rfl <;> constructor <;> linarith
      have htarc := (circleMap_neg_one_mem_ball_iff hr hr1 htπ).1 hm
      change t ∈ Ioo (-α) α at htarc
      rcases ht with rfl | rfl
      · exact (lt_irrefl _ htarc.1)
      · exact (lt_irrefl _ htarc.2)
    apply frontier_ball_subset_sphere
    rw [frontier, isOpen_ball.interior_eq]
    exact ⟨hclosed, hnot⟩
  exact ⟨hend _ (Or.inl rfl), hend _ (Or.inr rfl)⟩

/-- Both endpoints of a continuously extended circular cut lie on the actual frontier. -/
theorem circleCut_endpoints_mem_frontier {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hfD : MapsTo f U (ball 0 1))
    (hgU : MapsTo g (ball 0 1) U)
    (hinv : ∀ z ∈ ball (0 : ℂ) 1, f (g z) = z)
    {F : ℝ → ℂ} (hF : ContinuousOn F
      (Icc (-Real.arccos (r / 2)) (Real.arccos (r / 2))))
    (hFeq : EqOn F (g ∘ circleMap (-1) r)
      (Ioo (-Real.arccos (r / 2)) (Real.arccos (r / 2)))) :
    F (-Real.arccos (r / 2)) ∈ frontier U ∧
      F (Real.arccos (r / 2)) ∈ frontier U := by
  let α := Real.arccos (r / 2)
  have hα : 0 < α := Real.arccos_pos.mpr (by linarith)
  have hαπ : α < Real.pi := Real.arccos_lt_pi.mpr (by linarith)
  have hab : -α < α := by linarith
  have hcl : closure (Ioo (-α) α) = Icc (-α) α := closure_Ioo hab.ne
  have hball : MapsTo (circleMap (-1 : ℂ) r) (Ioo (-α) α) (ball 0 1) := by
    intro t ht
    apply (circleMap_neg_one_mem_ball_iff hr hr1 ?_).2 ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcont (t : ℝ) (ht : t ∈ Icc (-α) α) : ContinuousWithinAt F (Ioo (-α) α) t :=
    (hF t ht).mono Ioo_subset_Icc_self
  have hends := circleCut_endpoint_mem_sphere hr hr1
  have hres (t : ℝ) (ht : t = -α ∨ t = α) : F t ∈ frontier U := by
    have htcl : t ∈ closure (Ioo (-α) α) := by
      rw [hcl]
      rcases ht with rfl | rfl
      · exact ⟨le_rfl, hab.le⟩
      · exact ⟨hab.le, le_rfl⟩
    have htsphere : circleMap (-1 : ℂ) r t ∈ sphere 0 1 := by
      rcases ht with rfl | rfl
      · exact hends.1
      · exact hends.2
    refine mem_frontier_of_inverse_curve_limit htcl hU
      (continuous_circleMap (-1) r).continuousAt.continuousWithinAt
      (hcont t (hcl ▸ htcl)) hball hgU hinv hFeq ?_ hfD ?_
    · intro y hy
      exact (hf.differentiableAt (hU.mem_nhds hy)).continuousAt
    · exact sphere_disjoint_ball.notMem_of_mem_left htsphere
  exact ⟨hres _ (Or.inl rfl), hres _ (Or.inr rfl)⟩

end Rigidity.Section2

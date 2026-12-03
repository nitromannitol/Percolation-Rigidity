import Rigidity.Proofs.Topology.CircleCutFrontier

/-! Paths obtained by extending circular cuts to their endpoints. -/

open Set Function Metric

namespace Rigidity.Section2

/-- An interval curve with distinct exterior endpoints and an injective interior gives a
literal injective path with interior in the prescribed set. -/
theorem exists_injective_path_of_interval_extension {X : Type*} [TopologicalSpace X]
    {a b : ℝ} (hab : a < b) {F : ℝ → X} {U : Set X}
    (hF : ContinuousOn F (Icc a b)) (hU : MapsTo F (Ioo a b) U)
    (ha : F a ∉ U) (hb : F b ∉ U) (habF : F a ≠ F b)
    (hinj : InjOn F (Ioo a b)) :
    ∃ p : Path (F a) (F b), Injective p ∧
      (∀ t : unitInterval, t ≠ 0 → t ≠ 1 → p t ∈ U) ∧
      range p ⊆ F '' Icc a b := by
  have hend {x : ℝ} (hx : x ∈ Icc a b) (hxi : x ∉ Ioo a b) : x = a ∨ x = b := by
    rcases hx with ⟨hx₁, hx₂⟩
    by_cases hxa : x = a
    · exact Or.inl hxa
    · right
      have : ¬ (a < x ∧ x < b) := hxi
      have : ¬ x < b := by intro h; exact this ⟨lt_of_le_of_ne hx₁ (Ne.symm hxa), h⟩
      exact le_antisymm hx₂ (le_of_not_gt this)
  have hclosed : InjOn F (Icc a b) := by
    intro x hx y hy hxy
    by_cases hxi : x ∈ Ioo a b
    · by_cases hyi : y ∈ Ioo a b
      · exact hinj hxi hyi hxy
      · rcases hend hy hyi with rfl | rfl
        · exact False.elim (ha (hxy ▸ hU hxi))
        · exact False.elim (hb (hxy ▸ hU hxi))
    · by_cases hyi : y ∈ Ioo a b
      · rcases hend hx hxi with rfl | rfl
        · exact False.elim (ha (hxy.symm ▸ hU hyi))
        · exact False.elim (hb (hxy.symm ▸ hU hyi))
      · rcases hend hx hxi with rfl | rfl <;> rcases hend hy hyi with rfl | rfl
        · rfl
        · exact False.elim (habF hxy)
        · exact False.elim (habF hxy.symm)
        · rfl
  let h := (iccHomeoI a b hab).symm
  have hzero : (h 0 : ℝ) = a := by simp [h]
  have hone : (h 1 : ℝ) = b := by simp [h]
  let p : Path (F a) (F b) := {
    toFun := fun t => F (h t : ℝ)
    continuous_toFun := hF.restrict.comp h.continuous
    source' := by rw [hzero]
    target' := by rw [hone] }
  refine ⟨p, ?_, ?_, ?_⟩
  · intro s t hst
    apply h.injective
    apply Subtype.ext
    exact hclosed (h s).property (h t).property hst
  · intro t ht0 ht1
    apply hU
    have ht := (h t).property
    constructor
    · refine lt_of_le_of_ne ht.1 ?_
      intro heq
      apply ht0
      apply h.injective
      apply Subtype.ext
      simpa only [hzero] using heq.symm
    · refine lt_of_le_of_ne ht.2 ?_
      intro heq
      apply ht1
      apply h.injective
      apply Subtype.ext
      simpa only [hone] using heq
  · rintro z ⟨t, rfl⟩
    exact ⟨h t, (h t).property, rfl⟩

/-- A continuously extended conformal circular cut with distinct endpoint values is an
injective path through the domain, with endpoints on its frontier. -/
theorem exists_circleCut_path {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hfD : MapsTo f U (ball 0 1))
    (hgU : MapsTo g (ball 0 1) U)
    (hinv : ∀ z ∈ ball (0 : ℂ) 1, f (g z) = z)
    {F : ℝ → ℂ} (hF : ContinuousOn F
      (Icc (-Real.arccos (r / 2)) (Real.arccos (r / 2))))
    (hFeq : EqOn F (g ∘ circleMap (-1) r)
      (Ioo (-Real.arccos (r / 2)) (Real.arccos (r / 2))))
    (hne : F (-Real.arccos (r / 2)) ≠ F (Real.arccos (r / 2))) :
    F (-Real.arccos (r / 2)) ∈ frontier U ∧
    F (Real.arccos (r / 2)) ∈ frontier U ∧
    ∃ p : Path (F (-Real.arccos (r / 2))) (F (Real.arccos (r / 2))),
      Injective p ∧ (∀ t : unitInterval, t ≠ 0 → t ≠ 1 → p t ∈ U) ∧
      range p ⊆ F '' Icc (-Real.arccos (r / 2)) (Real.arccos (r / 2)) := by
  let α := Real.arccos (r / 2)
  have hα : 0 < α := Real.arccos_pos.mpr (by linarith)
  have hαπ : α < Real.pi := Real.arccos_lt_pi.mpr (by linarith)
  have hab : -α < α := by linarith
  have hball : MapsTo (circleMap (-1 : ℂ) r) (Ioo (-α) α) (ball 0 1) := by
    intro t ht
    apply (circleMap_neg_one_mem_ball_iff hr hr1 ?_).2 ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmap : MapsTo F (Ioo (-α) α) U := by
    intro t ht
    rw [hFeq ht]
    exact hgU (hball ht)
  have hinj : InjOn F (Ioo (-α) α) := by
    intro x hx y hy hxy
    rw [hFeq hx, hFeq hy] at hxy
    have hc : circleMap (-1 : ℂ) r x = circleMap (-1 : ℂ) r y := by
      calc
        _ = f (g (circleMap (-1 : ℂ) r x)) := (hinv _ (hball hx)).symm
        _ = f (g (circleMap (-1 : ℂ) r y)) := congrArg f hxy
        _ = _ := hinv _ (hball hy)
    apply eq_of_circleMap_eq hr.ne'
    · rw [abs_lt]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    · exact hc
  have hend := circleCut_endpoints_mem_frontier hr hr1 hU hf hfD hgU hinv hF hFeq
  refine ⟨hend.1, hend.2, ?_⟩
  apply exists_injective_path_of_interval_extension hab hF hmap ?_ ?_ hne hinj
  · exact (hU.frontier_eq ▸ hend.1).2
  · exact (hU.frontier_eq ▸ hend.2).2

end Rigidity.Section2

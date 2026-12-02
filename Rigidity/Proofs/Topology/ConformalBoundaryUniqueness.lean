import Rigidity.Proofs.Topology.ConformalBoundary

/-! The frontier correspondence for conformal maps from domains with simple boundary. -/

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace Rigidity.Section2

/-- Every sufficiently small sphere centered at the limit meets a late part of the curve. -/
theorem exists_small_spheres_meet_curve {X : Type*} [MetricSpace X]
    (γ : ℝ → X) (a : X) (P : X → Prop)
    (hcont : ContinuousOn γ (Ico 0 1))
    (havoid : ∀ t ∈ Ico 0 1, γ t ≠ a)
    (hlim : Tendsto γ (𝓝[<] 1) (𝓝 a))
    (hP : ∀ᶠ t in 𝓝[<] 1, P (γ t)) :
    ∃ R > 0, ∀ r ∈ Ioo 0 R, ∃ t ∈ Ico 0 1, dist (γ t) a = r ∧ P (γ t) := by
  obtain ⟨u, hu, hPu⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hP
  obtain ⟨t₀, ht₀lo, ht₀hi⟩ := exists_between (max_lt hu (show (0 : ℝ) < 1 by norm_num))
  have ht₀u : u < t₀ := lt_of_le_of_lt (le_max_left _ _) ht₀lo
  have ht₀zero : 0 ≤ t₀ := (lt_of_le_of_lt (le_max_right _ _) ht₀lo).le
  have ht₀ : t₀ ∈ Ico (0 : ℝ) 1 := ⟨ht₀zero, ht₀hi⟩
  refine ⟨dist (γ t₀) a, dist_pos.mpr (havoid t₀ ht₀), ?_⟩
  intro r hr
  have hevent : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo t₀ 1 ∧ dist (γ t) a < r := by
    filter_upwards [Ioo_mem_nhdsLT ht₀hi, Metric.tendsto_nhds.mp hlim r hr.1] with t ht hd
    exact ⟨ht, hd⟩
  obtain ⟨t₁, ⟨ht₁lo, ht₁hi⟩, ht₁dist⟩ := hevent.exists
  have hsub : Icc t₀ t₁ ⊆ Ico (0 : ℝ) 1 := fun _ ht =>
    ⟨le_trans ht₀zero ht.1, lt_of_le_of_lt ht.2 ht₁hi⟩
  have hdcont : ContinuousOn (fun t => dist (γ t) a) (Icc t₀ t₁) :=
    continuous_dist.comp_continuousOn ((hcont.mono hsub).prodMk continuousOn_const)
  obtain ⟨t, ht, hdist⟩ :=
    intermediate_value_Icc' ht₁lo.le hdcont ⟨ht₁dist.le, hr.2.le⟩
  exact ⟨t, hsub ht, hdist, hPu ⟨lt_of_lt_of_le ht₀u ht.1,
    lt_of_le_of_lt ht.2 ht₁hi⟩⟩

/-- Two approach curves to the same disk boundary point have the same image limit. -/
theorem eq_of_tendsto_approach_curves {g : ℂ → ℂ} {a b₁ b₂ : ℂ}
    {γ₁ γ₂ : ℝ → ℂ} (ha : ‖a‖ = 1)
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hinj : InjOn g (ball 0 1))
    (hbounded : Bornology.IsBounded (g '' ball 0 1))
    (hc₁ : ContinuousOn γ₁ (Ico 0 1)) (hc₂ : ContinuousOn γ₂ (Ico 0 1))
    (hd₁ : MapsTo γ₁ (Ico 0 1) (ball 0 1))
    (hd₂ : MapsTo γ₂ (Ico 0 1) (ball 0 1))
    (ha₁ : Tendsto γ₁ (𝓝[<] 1) (𝓝 a)) (ha₂ : Tendsto γ₂ (𝓝[<] 1) (𝓝 a))
    (hb₁ : Tendsto (g ∘ γ₁) (𝓝[<] 1) (𝓝 b₁))
    (hb₂ : Tendsto (g ∘ γ₂) (𝓝[<] 1) (𝓝 b₂)) : b₁ = b₂ := by
  have hnotlt (γ γ' : ℝ → ℂ) (b b' : ℂ)
      (hc : ContinuousOn γ (Ico 0 1)) (hc' : ContinuousOn γ' (Ico 0 1))
      (hd : MapsTo γ (Ico 0 1) (ball 0 1))
      (hd' : MapsTo γ' (Ico 0 1) (ball 0 1))
      (hal : Tendsto γ (𝓝[<] 1) (𝓝 a)) (hal' : Tendsto γ' (𝓝[<] 1) (𝓝 a))
      (hbl : Tendsto (g ∘ γ) (𝓝[<] 1) (𝓝 b))
      (hbl' : Tendsto (g ∘ γ') (𝓝[<] 1) (𝓝 b'))
      (ℓ : ℂ →L[ℝ] ℝ) : ¬ ℓ b < ℓ b' := by
    intro hab
    let α : ℝ := (2 * ℓ b + ℓ b') / 3
    let β : ℝ := (ℓ b + 2 * ℓ b') / 3
    have haα : ℓ b < α := by dsimp [α]; linarith
    have hαβ : α < β := by dsimp [α, β]; linarith
    have hβb : β < ℓ b' := by dsimp [β]; linarith
    let C : ℝ := ‖ℓ‖
    have hC : 0 ≤ C := norm_nonneg _
    let ε := (β - α) / (C + 1)
    have hε : 0 < ε := div_pos (sub_pos.mpr hαβ) (by linarith)
    have hεC : C * ε < β - α := by
      have hmul : (C + 1) * ε = β - α := by
        dsimp [ε]
        field_simp
      nlinarith
    have hnotmem : a ∉ ball (0 : ℂ) 1 := by
      simp [mem_ball, dist_zero_right, ha]
    have havoid : ∀ t ∈ Ico 0 1, γ t ≠ a := by
      intro t ht heq
      exact hnotmem (heq ▸ hd ht)
    have havoid' : ∀ t ∈ Ico 0 1, γ' t ≠ a := by
      intro t ht heq
      exact hnotmem (heq ▸ hd' ht)
    have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), ℓ (g (γ t)) < α :=
      (ℓ.continuous.continuousAt.tendsto.comp hbl).eventually (Iio_mem_nhds haα)
    have hev' : ∀ᶠ t in 𝓝[<] (1 : ℝ), β < ℓ (g (γ' t)) :=
      (ℓ.continuous.continuousAt.tendsto.comp hbl').eventually (Ioi_mem_nhds hβb)
    obtain ⟨R, hR, hmeet⟩ := exists_small_spheres_meet_curve γ a (fun z => ℓ (g z) < α)
      hc havoid hal hev
    obtain ⟨R', hR', hmeet'⟩ := exists_small_spheres_meet_curve γ' a (fun z => β < ℓ (g z))
      hc' havoid' hal' hev'
    obtain ⟨r, hr, hlen⟩ := exists_lt_holomorphic_polar_length isOpen_ball hg hinj hbounded a
      (lt_min hR hR') hε
    obtain ⟨t, ht, hdist, hlt⟩ := hmeet r ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_left _ _)⟩
    obtain ⟨t', ht', hdist', hgt⟩ := hmeet' r ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_right _ _)⟩
    have hz : γ t ∈ ball (0 : ℂ) 1 ∩ sphere a r := ⟨hd ht, mem_sphere.mpr hdist⟩
    have hz' : γ' t' ∈ ball (0 : ℂ) 1 ∩ sphere a r := ⟨hd' ht', mem_sphere.mpr hdist'⟩
    have hcont : ContinuousOn (ℓ ∘ g) (ball (0 : ℂ) 1 ∩ sphere a r) :=
      ℓ.continuous.comp_continuousOn (hg.continuousOn.mono inter_subset_left)
    have hcover : Icc α β ⊆ (ℓ ∘ g) '' (ball (0 : ℂ) 1 ∩ sphere a r) := by
      intro y hy
      apply (isPreconnected_ball_inter_sphere ha hr.1).intermediate_value hz hz' hcont
      exact ⟨hlt.le.trans hy.1, hy.2.trans hgt.le⟩
    have hupper := volume_image_inter_sphere_le_polar_length (x := a) isOpen_ball hg hr.1 hC
      (fun _ _ => ℓ.differentiableAt) (fun _ _ => by simpa only [ContinuousLinearMap.fderiv] using le_refl ‖ℓ‖)
    have hLower := (measure_mono hcover : volume (Icc α β) ≤
      volume ((ℓ ∘ g) '' (ball (0 : ℂ) 1 ∩ sphere a r)))
    rw [Real.volume_Icc] at hLower
    have hcontra : ENNReal.ofReal (β - α) ≤ ENNReal.ofReal C * ENNReal.ofReal ε :=
      hLower.trans (hupper.trans (mul_le_mul_right hlen.le _))
    rw [← ENNReal.ofReal_mul hC] at hcontra
    exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hαβ)).2 hεC)) hcontra
  have heq (ℓ : ℂ →L[ℝ] ℝ) : ℓ b₁ = ℓ b₂ := by
    exact le_antisymm
      (le_of_not_gt (hnotlt γ₂ γ₁ b₂ b₁ hc₂ hc₁ hd₂ hd₁ ha₂ ha₁ hb₂ hb₁ ℓ))
      (le_of_not_gt (hnotlt γ₁ γ₂ b₁ b₂ hc₁ hc₂ hd₁ hd₂ ha₁ ha₂ hb₁ hb₂ ℓ))
  exact Complex.ext (heq Complex.reCLM) (heq Complex.imCLM)

/-- The continuous extension is a bijection from the frontier to the unit circle. -/
theorem continuousOn_extendFrom_and_bijOn_frontier {U : Set ℂ} {f g : ℂ → ℂ}
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hf : MapsTo f U (ball 0 1)) (hg : MapsTo g (ball 0 1) U)
    (hgf : LeftInvOn g f U) (hfg : LeftInvOn f g (ball 0 1))
    (hfd : DifferentiableOn ℂ f U) (hgd : DifferentiableOn ℂ g (ball 0 1))
    (hlocal : ∀ x ∈ frontier U, ∀ r > 0, ∃ δ > 0, ∀ z ∈ U ∩ ball x δ,
      ∀ w ∈ U ∩ ball x δ, JoinedIn (U ∩ ball x r) z w)
    (haccess : ∀ x ∈ frontier U, ∃ γ : ℝ → ℂ, ContinuousOn γ (Ico 0 1) ∧
      MapsTo γ (Ico 0 1) U ∧ Tendsto γ (𝓝[<] 1) (𝓝 x)) :
    ContinuousOn (extendFrom U f) (closure U) ∧
      BijOn (extendFrom U f) (frontier U) (sphere (0 : ℂ) 1) := by
  obtain ⟨hcont, hmap, hsurj⟩ := continuousOn_extendFrom_and_mapsTo_frontier hU hb
    hf hg hgf hfg hfd hgd.continuousOn hlocal
  let F := extendFrom U f
  have hF (x : ℂ) (hx : x ∈ frontier U) : Tendsto f (𝓝[U] x) (𝓝 (F x)) := by
    have hlim : Tendsto F (𝓝[closure U] x) (𝓝 (F x)) := hcont x (frontier_subset_closure hx)
    apply (hlim.mono_left (nhdsWithin_mono x subset_closure)).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact extendFrom_extends hfd.continuousOn z hz
  have htail : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ico 0 1 := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact ⟨ht.1.le, ht.2⟩
  have himage (x : ℂ) (hx : x ∈ frontier U) :
      ∃ η : ℝ → ℂ, ContinuousOn η (Ico 0 1) ∧ MapsTo η (Ico 0 1) (ball 0 1) ∧
        Tendsto η (𝓝[<] 1) (𝓝 (F x)) ∧ Tendsto (g ∘ η) (𝓝[<] 1) (𝓝 x) := by
    obtain ⟨γ, hγc, hγU, hγt⟩ := haccess x hx
    refine ⟨f ∘ γ, hfd.continuousOn.comp hγc hγU, hf.comp hγU, ?_, ?_⟩
    · apply (hF x hx).comp
      refine tendsto_nhdsWithin_iff.2 ⟨hγt, ?_⟩
      exact htail.mono fun t ht => hγU ht
    · apply hγt.congr'
      exact htail.mono fun t ht => (hgf (hγU ht)).symm
  have hInj : InjOn F (frontier U) := by
    intro x hx y hy hxy
    obtain ⟨η, ηc, ηD, ηF, ηx⟩ := himage x hx
    obtain ⟨η', ηc', ηD', ηF', ηy⟩ := himage y hy
    have ha : ‖F x‖ = 1 := by
      simpa only [mem_sphere, dist_zero_right] using hmap hx
    rw [← hxy] at ηF'
    exact eq_of_tendsto_approach_curves ha hgd hfg.injOn (hb.subset hg.image_subset)
      ηc ηc' ηD ηD' ηF ηF' ηx ηy
  exact ⟨hcont, hmap, hInj, hsurj⟩

/-- With both local interior joins and access curves, a bounded domain conformally equivalent
    to the disk has frontier homeomorphic to the unit circle. -/
theorem nonempty_frontier_homeomorph_sphere_of_conformal {U : Set ℂ} {f g : ℂ → ℂ}
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hf : MapsTo f U (ball 0 1)) (hg : MapsTo g (ball 0 1) U)
    (hgf : LeftInvOn g f U) (hfg : LeftInvOn f g (ball 0 1))
    (hfd : DifferentiableOn ℂ f U) (hgd : DifferentiableOn ℂ g (ball 0 1))
    (hlocal : ∀ x ∈ frontier U, ∀ r > 0, ∃ δ > 0, ∀ z ∈ U ∩ ball x δ,
      ∀ w ∈ U ∩ ball x δ, JoinedIn (U ∩ ball x r) z w)
    (haccess : ∀ x ∈ frontier U, ∃ γ : ℝ → ℂ, ContinuousOn γ (Ico 0 1) ∧
      MapsTo γ (Ico 0 1) U ∧ Tendsto γ (𝓝[<] 1) (𝓝 x)) :
    Nonempty (frontier U ≃ₜ sphere (0 : ℂ) 1) := by
  obtain ⟨hcont, hbij⟩ := continuousOn_extendFrom_and_bijOn_frontier hU hb
    hf hg hgf hfg hfd hgd hlocal haccess
  letI : CompactSpace (frontier U) := isCompact_iff_compactSpace.mp
    (hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  let e : frontier U ≃ sphere (0 : ℂ) 1 := Equiv.ofBijective _ hbij.bijective
  have he : Continuous e :=
    ((hcont.mono frontier_subset_closure).restrict).subtype_mk _
  exact ⟨he.homeoOfEquivCompactToT2⟩

/-- The continuous extension of a conformal inverse pair is a homeomorphism of the closure
    onto the closed unit disk, and agrees with the original map on the domain. -/
theorem exists_closure_homeomorph_closedBall_of_conformal {U : Set ℂ} {f g : ℂ → ℂ}
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hf : MapsTo f U (ball 0 1)) (hg : MapsTo g (ball 0 1) U)
    (hgf : LeftInvOn g f U) (hfg : LeftInvOn f g (ball 0 1))
    (hfd : DifferentiableOn ℂ f U) (hgd : DifferentiableOn ℂ g (ball 0 1))
    (hlocal : ∀ x ∈ frontier U, ∀ r > 0, ∃ δ > 0, ∀ z ∈ U ∩ ball x δ,
      ∀ w ∈ U ∩ ball x δ, JoinedIn (U ∩ ball x r) z w)
    (haccess : ∀ x ∈ frontier U, ∃ γ : ℝ → ℂ, ContinuousOn γ (Ico 0 1) ∧
      MapsTo γ (Ico 0 1) U ∧ Tendsto γ (𝓝[<] 1) (𝓝 x)) :
    ∃ e : closure U ≃ₜ closedBall (0 : ℂ) 1,
      ∀ z (hz : z ∈ U), (e ⟨z, subset_closure hz⟩ : ℂ) = f z := by
  obtain ⟨hcont, hfront⟩ := continuousOn_extendFrom_and_bijOn_frontier hU hb
    hf hg hgf hfg hfd hgd hlocal haccess
  let F := extendFrom U f
  have hF (z : ℂ) (hz : z ∈ U) : F z = f z :=
    extendFrom_extends hfd.continuousOn z hz
  have hfrontier (z : ℂ) (hz : z ∈ closure U) (hzU : z ∉ U) : z ∈ frontier U := by
    rw [hU.frontier_eq]
    exact ⟨hz, hzU⟩
  have hball (z : ℂ) (hz : z ∈ U) : F z ∈ ball (0 : ℂ) 1 := by
    rw [hF z hz]
    exact hf hz
  have hmap : MapsTo F (closure U) (closedBall (0 : ℂ) 1) := by
    intro z hz
    by_cases hzU : z ∈ U
    · exact ball_subset_closedBall (hball z hzU)
    · exact sphere_subset_closedBall (hfront.1 (hfrontier z hz hzU))
  have hinj : InjOn F (closure U) := by
    intro x hx y hy hxy
    by_cases hxU : x ∈ U
    · by_cases hyU : y ∈ U
      · apply hgf.injOn hxU hyU
        simpa only [hF x hxU, hF y hyU] using hxy
      · have hxball := hball x hxU
        have hysphere := hfront.1 (hfrontier y hy hyU)
        rw [hxy] at hxball
        exact False.elim ((not_lt_of_ge (mem_sphere.mp hysphere).ge) (mem_ball.mp hxball))
    · by_cases hyU : y ∈ U
      · have hxsphere := hfront.1 (hfrontier x hx hxU)
        have hyball := hball y hyU
        rw [← hxy] at hyball
        exact False.elim ((not_lt_of_ge (mem_sphere.mp hxsphere).ge) (mem_ball.mp hyball))
      · exact hfront.2.1 (hfrontier x hx hxU) (hfrontier y hy hyU) hxy
  have hsurj : SurjOn F (closure U) (closedBall (0 : ℂ) 1) := by
    intro w hw
    have hw' : w ∈ ball (0 : ℂ) 1 ∪ sphere (0 : ℂ) 1 := by
      rw [ball_union_sphere]
      exact hw
    rcases hw' with hw | hw
    · refine ⟨g w, subset_closure (hg hw), ?_⟩
      rw [hF _ (hg hw), hfg hw]
    · obtain ⟨z, hz, hzw⟩ := hfront.2.2 hw
      exact ⟨z, frontier_subset_closure hz, hzw⟩
  letI : CompactSpace (closure U) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  let e : closure U ≃ closedBall (0 : ℂ) 1 :=
    Equiv.ofBijective _ (BijOn.bijective ⟨hmap, hinj, hsurj⟩)
  have he : Continuous e := hcont.restrict.subtype_mk _
  refine ⟨he.homeoOfEquivCompactToT2, ?_⟩
  intro z hz
  change F z = f z
  exact hF z hz

end Rigidity.Section2

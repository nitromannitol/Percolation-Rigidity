import Rigidity.Proofs.Topology.ConformalCircleSlice
import Rigidity.Proofs.Topology.ConformalLengthArea
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.ExtendFrom

/-! Boundary limits of conformal maps from local interior paths. -/

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology unitInterval

namespace Rigidity.Section2

private theorem exists_pos_le_dist_inverse {U : Set ℂ} {g : ℂ → ℂ} {x : ℂ}
    (hx : x ∉ U) (hg : MapsTo g (ball 0 1) U) (hgc : ContinuousOn g (ball 0 1))
    {s : ℝ} (hs : s < 1) :
    ∃ R > 0, ∀ w ∈ closedBall 0 s, R ≤ dist (g w) x := by
  have hK : IsCompact (g '' closedBall 0 s) :=
    (isCompact_closedBall 0 s).image_of_continuousOn (hgc.mono (closedBall_subset_ball hs))
  have hxK : x ∈ (g '' closedBall 0 s)ᶜ := by
    rintro ⟨w, hw, h⟩
    have hwU := hg (closedBall_subset_ball hs hw)
    rw [h] at hwU
    exact hx hwU
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl x hxK
  exact ⟨R, hR, fun w hw => not_lt.1 fun h => hsub (mem_ball.2 h) ⟨w, hw, rfl⟩⟩

private theorem norm_gt_of_dist_inverse {U : Set ℂ} {f g : ℂ → ℂ} {x : ℂ} {s R : ℝ}
    (hgf : LeftInvOn g f U) (hR : ∀ w ∈ closedBall 0 s, R ≤ dist (g w) x)
    {z : ℂ} (hz : z ∈ U ∩ ball x R) : s < ‖f z‖ := by
  by_contra! hle
  have h := hR (f z) (by simpa only [mem_closedBall, dist_zero_right] using hle)
  rw [hgf hz.1] at h
  exact (not_lt_of_ge h) (mem_ball.1 hz.2)

private theorem norm_eq_one_of_mapClusterPt {U : Set ℂ} {f g : ℂ → ℂ} {x a : ℂ}
    (hx : x ∉ U) (hg : MapsTo g (ball 0 1) U) (hgc : ContinuousOn g (ball 0 1))
    (hgf : LeftInvOn g f U) (ha : a ∈ closedBall 0 1) (hac : MapClusterPt a (𝓝[U] x) f) :
    ‖a‖ = 1 := by
  have hle : ‖a‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using ha
  refine le_antisymm hle ?_
  by_contra! hlt
  set s := (‖a‖ + 1) / 2
  have has : ‖a‖ < s := by dsimp [s]; linarith
  have hs : s < 1 := by dsimp [s]; linarith
  obtain ⟨R, hR, hdist⟩ := exists_pos_le_dist_inverse hx hg hgc hs
  have hsmall : ∃ᶠ z in 𝓝[U] x, ‖f z‖ < s :=
    hac.frequently ((isOpen_lt continuous_norm continuous_const).mem_nhds has)
  have hnear : ∀ᶠ z in 𝓝[U] x, z ∈ U ∩ ball x R := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hR)]
      with z hz hzr
    exact ⟨hz, hzr⟩
  obtain ⟨z, hzs, hz⟩ := (hsmall.and_eventually hnear).exists
  exact (not_lt_of_gt (norm_gt_of_dist_inverse hgf hdist hz)) hzs

/-- A radial inverse image meets a circle separating the endpoints of the segment. -/
theorem exists_mem_sphere_radial_normalization_eq
    {U : Set ℂ} {f g : ℂ → ℂ} {x z : ℂ} {r : ℝ}
    (hf : MapsTo f U (ball 0 1)) (hg : MapsTo g (ball 0 1) U)
    (hgf : LeftInvOn g f U) (hfg : LeftInvOn f g (ball 0 1))
    (hcont : ContinuousOn g (ball 0 1))
    (hz : z ∈ U ∩ ball x r) (hzhalf : (1 / 2 : ℝ) < ‖f z‖)
    (hboundary : ∀ w ∈ closedBall 0 (1 / 2), r ≤ dist (g w) x) :
    ∃ y ∈ U ∩ sphere x r, radialNormalization (f y) = radialNormalization (f z) := by
  let ζ : ℂ := radialNormalization (f z)
  have hz0 : f z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hzlt : ‖f z‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hf hz.1
  have hζ : ‖ζ‖ = 1 := norm_radialNormalization hz0
  have hend : ‖f z‖ • ζ = f z := norm_smul_radialNormalization hz0
  have hsegment : MapsTo (fun s : ℝ => s • ζ) (Icc (1 / 2) ‖f z‖) (ball 0 1) := by
    intro s hs
    have hspos : 0 < s := by linarith [hs.1]
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hspos, hζ, mul_one]
    exact hs.2.trans_lt hzlt
  have hcontinuous : ContinuousOn (fun s : ℝ => dist (g (s • ζ)) x) (Icc (1 / 2) ‖f z‖) :=
    (continuous_id.dist continuous_const).comp_continuousOn
      (hcont.comp (continuous_id.smul continuous_const).continuousOn hsegment)
  have hstart : r ≤ dist (g ((1 / 2 : ℝ) • ζ)) x := by
    apply hboundary
    simp [mem_closedBall, dist_zero_right, hζ]
  have hfinish : dist (g (‖f z‖ • ζ)) x ≤ r := by
    rw [hend, hgf hz.1]
    exact (mem_ball.1 hz.2).le
  obtain ⟨s, hs, hcross⟩ := intermediate_value_Icc' (le_of_lt hzhalf) hcontinuous ⟨hfinish, hstart⟩
  have hspos : 0 < s := by linarith [hs.1]
  have hsD := hsegment hs
  refine ⟨g (s • ζ), ⟨hg hsD, mem_sphere.mpr hcross⟩, ?_⟩
  rw [hfg hsD, radialNormalization_smul_of_pos hspos]
  change radialNormalization ζ = ζ
  simp [radialNormalization, hζ]

private theorem not_lt_projected_boundary_cluster {U : Set ℂ} {f g : ℂ → ℂ} {x : ℂ}
    (hU : IsOpen U) (hx : x ∉ U)
    (hf : MapsTo f U (ball 0 1)) (hg : MapsTo g (ball 0 1) U)
    (hgf : LeftInvOn g f U) (hfg : LeftInvOn f g (ball 0 1))
    (hgc : ContinuousOn g (ball 0 1)) (hfd : DifferentiableOn ℂ f U) (hfi : InjOn f U)
    (hlocal : ∀ r > 0, ∃ δ > 0, ∀ z ∈ U ∩ ball x δ, ∀ w ∈ U ∩ ball x δ,
      JoinedIn (U ∩ ball x r) z w)
    {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hfa : MapClusterPt a (𝓝[U] x) f) (hfb : MapClusterPt b (𝓝[U] x) f)
    (ℓ : ℂ →L[ℝ] ℝ) : ¬ ℓ a < ℓ b := by
  intro hab
  obtain ⟨R, hR, hdist⟩ := exists_pos_le_dist_inverse hx hg hgc (by norm_num : (1 / 2 : ℝ) < 1)
  let q : ℂ → ℝ := ℓ ∘ radialNormalization
  let C : ℝ := ‖ℓ‖ * 4
  let α : ℝ := (2 * ℓ a + ℓ b) / 3
  let β : ℝ := (ℓ a + 2 * ℓ b) / 3
  have haα : ℓ a < α := by dsimp [α]; linarith
  have hαβ : α < β := by dsimp [α, β]; linarith
  have hβb : β < ℓ b := by dsimp [β]; linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let ε := (β - α) / (C + 1)
  have hε : 0 < ε := div_pos (sub_pos.mpr hαβ) (by linarith)
  have hεC : C * ε < β - α := by
    have hmul : (C + 1) * ε = β - α := by
      dsimp [ε]
      field_simp
    nlinarith
  have hqdiff (z : ℂ) (hz : (1 / 2 : ℝ) < ‖z‖) : DifferentiableAt ℝ q z :=
    ℓ.differentiableAt.comp z (differentiableAt_radialNormalization (norm_pos_iff.1 (by linarith)))
  have hqnorm (z : ℂ) (hz : (1 / 2 : ℝ) < ‖z‖) : ‖fderiv ℝ q z‖ ≤ C := by
    have hN := differentiableAt_radialNormalization (norm_pos_iff.1 (by linarith : 0 < ‖z‖))
    change ‖fderiv ℝ (ℓ ∘ radialNormalization) z‖ ≤ C
    rw [fderiv_comp z ℓ.differentiableAt hN, ContinuousLinearMap.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_fderiv_radialNormalization_le hz) (norm_nonneg _))
  have hfbdd : Bornology.IsBounded (f '' U) := isBounded_ball.subset hf.image_subset
  obtain ⟨r, hr, hlen⟩ := exists_lt_holomorphic_polar_length hU hfd hfi hfbdd x hR hε
  have hrFar : ∀ w ∈ closedBall 0 (1 / 2), r ≤ dist (g w) x :=
    fun w hw => hr.2.le.trans (hdist w hw)
  have hNorm (z : ℂ) (hz : z ∈ U ∩ ball x R) : (1 / 2 : ℝ) < ‖f z‖ :=
    norm_gt_of_dist_inverse hgf hdist hz
  have hpcont : ContinuousOn (q ∘ f) (U ∩ ball x r) := by
    intro z hz
    have hDiff := hfd.differentiableAt (hU.mem_nhds hz.1)
    have hzR : z ∈ U ∩ ball x R := ⟨hz.1, ball_subset_ball hr.2.le hz.2⟩
    exact (((hqdiff (f z) (hNorm _ hzR)).continuousAt).comp hDiff.continuousAt).continuousWithinAt
  have haEv : ∀ᶠ z in 𝓝 a, q z < α := by
    have hqa : q a = ℓ a := by simp [q, radialNormalization, ha]
    exact (hqdiff a (by rw [ha]; norm_num)).continuousAt.tendsto.eventually
      (Iio_mem_nhds (hqa.symm ▸ haα))
  have hbEv : ∀ᶠ z in 𝓝 b, β < q z := by
    have hqb : q b = ℓ b := by simp [q, radialNormalization, hb]
    exact (hqdiff b (by rw [hb]; norm_num)).continuousAt.tendsto.eventually
      (Ioi_mem_nhds (hqb.symm ▸ hβb))
  obtain ⟨δ, hδ, hjoin⟩ := hlocal r hr.1
  have hnear : ∀ᶠ z in 𝓝[U] x, z ∈ U ∩ ball x δ := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ)]
      with z hz hzr
    exact ⟨hz, hzr⟩
  obtain ⟨za, hza, hzaU⟩ := ((hfa.frequently haEv).and_eventually hnear).exists
  obtain ⟨zb, hzb, hzbU⟩ := ((hfb.frequently hbEv).and_eventually hnear).exists
  have hj := hjoin za hzaU zb hzbU
  have hpath : Continuous ((q ∘ f) ∘ hj.somePath) :=
    hpcont.comp_continuous hj.somePath.continuous hj.somePath_mem
  have hcover : Icc α β ⊆ (q ∘ f) '' (U ∩ sphere x r) := by
    intro y hy
    have hy' : y ∈ Icc (((q ∘ f) ∘ hj.somePath) 0) (((q ∘ f) ∘ hj.somePath) 1) := by
      simpa only [Function.comp_apply, Path.source, Path.target] using
        (show y ∈ Icc (q (f za)) (q (f zb)) from ⟨hza.le.trans hy.1, hy.2.trans hzb.le⟩)
    obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hpath hy'
    have htz := hj.somePath_mem t
    have htR : hj.somePath t ∈ U ∩ ball x R := ⟨htz.1, ball_subset_ball hr.2.le htz.2⟩
    obtain ⟨w, hw, hweq⟩ :=
      exists_mem_sphere_radial_normalization_eq hf hg hgf hfg hgc htz (hNorm _ htR) hrFar
    refine ⟨w, hw, ?_⟩
    exact (congrArg ℓ hweq).trans ht
  have hqdom (z : ℂ) (hz : z ∈ U ∩ sphere x r) : (1 / 2 : ℝ) < ‖f z‖ :=
    hNorm _ ⟨hz.1, mem_ball.2 ((mem_sphere.1 hz.2) ▸ hr.2)⟩
  have hupper := volume_image_inter_sphere_le_polar_length hU hfd hr.1 hC
    (fun z hz => hqdiff (f z) (hqdom z hz)) (fun z hz => hqnorm (f z) (hqdom z hz))
  have hLower := (measure_mono hcover : volume (Icc α β) ≤ volume ((q ∘ f) '' (U ∩ sphere x r)))
  rw [Real.volume_Icc] at hLower
  have hcontra : ENNReal.ofReal (β - α) ≤ ENNReal.ofReal C * ENNReal.ofReal ε :=
    hLower.trans (hupper.trans (mul_le_mul_right hlen.le _))
  rw [← ENNReal.ofReal_mul hC] at hcontra
  exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hαβ)).2 hεC)) hcontra

/-- A conformal bijection to the disk has a limit at every boundary point with arbitrarily
    small interior paths joining sufficiently near points. -/
theorem exists_tendsto_nhdsWithin_of_local_joinedIn {U : Set ℂ} {f g : ℂ → ℂ} {x : ℂ}
    (hU : IsOpen U) (hx : x ∈ frontier U)
    (hf : MapsTo f U (ball 0 1)) (hg : MapsTo g (ball 0 1) U)
    (hgf : LeftInvOn g f U) (hfg : LeftInvOn f g (ball 0 1))
    (hgc : ContinuousOn g (ball 0 1)) (hfd : DifferentiableOn ℂ f U) (hfi : InjOn f U)
    (hlocal : ∀ r > 0, ∃ δ > 0, ∀ z ∈ U ∩ ball x δ, ∀ w ∈ U ∩ ball x δ,
      JoinedIn (U ∩ ball x r) z w) :
    ∃ a ∈ sphere (0 : ℂ) 1, Tendsto f (𝓝[U] x) (𝓝 a) := by
  have hxU : x ∉ U := (hU.frontier_eq ▸ hx).2
  letI : (𝓝[U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (frontier_subset_closure hx)
  have hmem : ∀ᶠ z in 𝓝[U] x, f z ∈ closedBall (0 : ℂ) 1 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact ball_subset_closedBall (hf hz)
  obtain ⟨a, ha, hac⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_mapClusterPt_of_frequently
    hmem.frequently
  have hanorm := norm_eq_one_of_mapClusterPt hxU hg hgc hgf ha hac
  refine ⟨a, by simpa only [mem_sphere, dist_zero_right] using hanorm, ?_⟩
  refine (isCompact_closedBall _ _).tendsto_nhds_of_unique_mapClusterPt hmem fun b hb hbc => ?_
  have hbnorm := norm_eq_one_of_mapClusterPt hxU hg hgc hgf hb hbc
  have heq (ℓ : ℂ →L[ℝ] ℝ) : ℓ b = ℓ a := by
    exact le_antisymm
      (le_of_not_gt (not_lt_projected_boundary_cluster hU hxU hf hg hgf hfg hgc hfd hfi hlocal
        hanorm hbnorm hac hbc ℓ))
      (le_of_not_gt (not_lt_projected_boundary_cluster hU hxU hf hg hgf hfg hgc hfd hfi hlocal
        hbnorm hanorm hbc hac ℓ))
  exact Complex.ext (heq Complex.reCLM) (heq Complex.imCLM)

/-- The continuous extension of a conformal map from a bounded domain with local interior
    paths maps the domain's frontier onto the unit circle. -/
theorem continuousOn_extendFrom_and_mapsTo_frontier {U : Set ℂ} {f g : ℂ → ℂ}
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hf : MapsTo f U (ball 0 1)) (hg : MapsTo g (ball 0 1) U)
    (hgf : LeftInvOn g f U) (hfg : LeftInvOn f g (ball 0 1))
    (hfd : DifferentiableOn ℂ f U) (hgc : ContinuousOn g (ball 0 1))
    (hlocal : ∀ x ∈ frontier U, ∀ r > 0, ∃ δ > 0, ∀ z ∈ U ∩ ball x δ,
      ∀ w ∈ U ∩ ball x δ, JoinedIn (U ∩ ball x r) z w) :
    ContinuousOn (extendFrom U f) (closure U) ∧
      MapsTo (extendFrom U f) (frontier U) (sphere (0 : ℂ) 1) ∧
      SurjOn (extendFrom U f) (frontier U) (sphere (0 : ℂ) 1) := by
  have hfront (x : ℂ) (hx : x ∈ frontier U) :=
    exists_tendsto_nhdsWithin_of_local_joinedIn hU hx hf hg hgf hfg hgc hfd hgf.injOn (hlocal x hx)
  have hlim (x : ℂ) (hx : x ∈ closure U) : ∃ a, Tendsto f (𝓝[U] x) (𝓝 a) := by
    by_cases hxU : x ∈ U
    · exact ⟨f x, hfd.continuousOn x hxU⟩
    · have hxF : x ∈ frontier U := hU.frontier_eq.symm ▸ ⟨hx, hxU⟩
      obtain ⟨a, _, ha⟩ := hfront x hxF
      exact ⟨a, ha⟩
  have hcont := continuousOn_extendFrom (B := closure U) Subset.rfl hlim
  refine ⟨hcont, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, haS, ha⟩ := hfront x hx
    rwa [extendFrom_eq (frontier_subset_closure hx) ha]
  · have himg : IsClosed (extendFrom U f '' closure U) :=
      (hb.isCompact_closure.image_of_continuousOn hcont).isClosed
    have hD : ball (0 : ℂ) 1 ⊆ extendFrom U f '' closure U := by
      intro a ha
      refine ⟨g a, subset_closure (hg ha), ?_⟩
      rw [extendFrom_extends hfd.continuousOn _ (hg ha), hfg ha]
    intro a ha
    have haD : a ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]
      exact sphere_subset_closedBall ha
    obtain ⟨x, hx, hxa⟩ := closure_minimal hD himg haD
    refine ⟨x, ?_, hxa⟩
    rw [hU.frontier_eq]
    refine ⟨hx, fun hxU => ?_⟩
    have hfa := hf hxU
    rw [← extendFrom_extends hfd.continuousOn _ hxU, hxa] at hfa
    exact (not_lt_of_ge (mem_sphere.1 ha).ge) (mem_ball.1 hfa)

end Rigidity.Section2

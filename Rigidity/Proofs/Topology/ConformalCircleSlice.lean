import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.MeasureTheory.Function.Jacobian

/-! Real projections of holomorphic images of circular slices. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Rigidity.Section2

/-- Radial projection onto the unit circle, extended by zero at the origin. -/
noncomputable def radialNormalization (z : ℂ) : ℂ := ‖z‖⁻¹ • z

/-- Radial normalization is Lipschitz away from the origin. -/
theorem lipschitzOnWith_radialNormalization :
    LipschitzOnWith 4 radialNormalization {z : ℂ | (1 / 2 : ℝ) ≤ ‖z‖} := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro x hx y hy
  change (1 / 2 : ℝ) ≤ ‖x‖ at hx
  change (1 / 2 : ℝ) ≤ ‖y‖ at hy
  have hxp : 0 < ‖x‖ := by linarith
  have hyp : 0 < ‖y‖ := by linarith
  have hxi : ‖x‖⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hxp).2 (by linarith)
  have hcoeff : |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖ = |‖x‖ - ‖y‖| * ‖x‖⁻¹ := by
    rw [inv_sub_inv hxp.ne' hyp.ne', abs_div, abs_of_pos (mul_pos hxp hyp),
      abs_sub_comm]
    field_simp
  have hdiff : radialNormalization x - radialNormalization y =
      ‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y := by
    simp only [radialNormalization, smul_sub, sub_smul]
    abel
  have hnorm := abs_norm_sub_norm_le x y
  calc
    ‖radialNormalization x - radialNormalization y‖
        ≤ ‖‖x‖⁻¹ • (x - y)‖ + ‖(‖x‖⁻¹ - ‖y‖⁻¹) • y‖ := by
          rw [hdiff]; exact norm_add_le _ _
    _ = ‖x‖⁻¹ * ‖x - y‖ + |‖x‖ - ‖y‖| * ‖x‖⁻¹ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hxp), hcoeff]
    _ ≤ 4 * ‖x - y‖ := by
          have hd : 0 ≤ ‖x - y‖ := norm_nonneg _
          have hi : 0 ≤ ‖x‖⁻¹ := inv_nonneg.mpr hxp.le
          have hmul := mul_le_mul_of_nonneg_right hnorm hi
          nlinarith

/-- Radial normalization is real differentiable away from zero. -/
theorem differentiableAt_radialNormalization {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℝ radialNormalization z := by
  have hn : DifferentiableAt ℝ (fun w : ℂ => ‖w‖) z :=
    (differentiableAt_id.norm ℝ hz)
  exact (hn.inv (norm_ne_zero_iff.mpr hz)).smul differentiableAt_id

/-- The real derivative of radial normalization has norm at most four outside the half disk. -/
theorem norm_fderiv_radialNormalization_le {z : ℂ} (hz : (1 / 2 : ℝ) < ‖z‖) :
    ‖fderiv ℝ radialNormalization z‖ ≤ 4 := by
  have hs : {w : ℂ | (1 / 2 : ℝ) ≤ ‖w‖} ∈ 𝓝 z := by
    apply mem_of_superset ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)
    intro w hw
    change (1 / 2 : ℝ) < ‖w‖ at hw
    change (1 / 2 : ℝ) ≤ ‖w‖
    exact le_of_lt hw
  exact norm_fderiv_le_of_lipschitzOn ℝ hs lipschitzOnWith_radialNormalization

/-- Normalization sends nonzero vectors to the unit circle. -/
theorem norm_radialNormalization {z : ℂ} (hz : z ≠ 0) : ‖radialNormalization z‖ = 1 := by
  rw [radialNormalization, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (norm_pos_iff.2 hz)),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]

/-- Normalization is constant along each positive ray. -/
theorem radialNormalization_smul_of_pos {r : ℝ} (hr : 0 < r) (z : ℂ) :
    radialNormalization (r • z) = radialNormalization z := by
  rw [radialNormalization, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_inv_rev,
    smul_smul, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one, radialNormalization]

/-- Multiplying the normalized vector by its original length recovers the vector. -/
theorem norm_smul_radialNormalization {z : ℂ} (hz : z ≠ 0) : ‖z‖ • radialNormalization z = z := by
  rw [radialNormalization, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz), one_smul]

/-- The polar-coordinate map traces the circle about the translated center. -/
theorem circleMap_eq_add_polarCoord_symm (x : ℂ) (r θ : ℝ) :
    circleMap x r θ = x + Complex.polarCoord.symm (r, θ) := by
  simp [circleMap, Complex.polarCoord_symm_apply, Complex.exp_mul_I]

/-- A circle with one point removed is covered by the open polar angle interval. -/
theorem sphere_subset_insert_image_circleMap {x : ℂ} {r : ℝ} (hr : 0 < r) :
    Metric.sphere x r ⊆ insert (circleMap x r Real.pi)
      (circleMap x r '' Ioo (-Real.pi) Real.pi) := by
  have hspan := (periodic_circleMap x r).image_Ioc Real.two_pi_pos (-Real.pi)
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, range_circleMap, abs_of_pos hr] at hspan
  rw [← hspan]
  rintro _ ⟨θ, hθ, rfl⟩
  rcases hθ.2.lt_or_eq with hlt | heq
  · exact Or.inr ⟨θ, ⟨hθ.1, hlt⟩, rfl⟩
  · exact Or.inl (congrArg _ heq)

private theorem volume_image_le_lintegral_enorm_deriv {S : Set ℝ} (hS : MeasurableSet S)
    {p : ℝ → ℝ} (hp : ∀ θ ∈ S, DifferentiableAt ℝ p θ) :
    volume (p '' S) ≤ ∫⁻ θ in S, ‖deriv p θ‖ₑ := by
  have hfd (θ : ℝ) (hθ : θ ∈ S) : HasFDerivWithinAt p (fderiv ℝ p θ) S θ :=
    (hp θ hθ).hasFDerivAt.hasFDerivWithinAt
  calc
    _ ≤ ∫⁻ θ in S, ENNReal.ofReal |(fderiv ℝ p θ).det| :=
      addHaar_image_le_lintegral_abs_det_fderiv volume hS hfd
    _ = _ := by
      refine setLIntegral_congr_fun hS fun θ _ => ?_
      change ENNReal.ofReal |LinearMap.det (fderiv ℝ p θ : ℝ →ₗ[ℝ] ℝ)| = _
      rw [LinearMap.det_ring]
      change ENNReal.ofReal |deriv p θ| = _
      rw [← Real.norm_eq_abs, ofReal_norm]

/-- The length of the real image of a circular slice is bounded by the circular integral of
    the norm of the complex derivative, times a bound for the outer derivative. -/
theorem volume_image_circleMap_comp_le_lintegral {S : Set ℝ} (hS : MeasurableSet S)
    {f : ℂ → ℂ} {q : ℂ → ℝ} {x : ℂ} {r C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ θ ∈ S, DifferentiableAt ℂ f (circleMap x r θ))
    (hq : ∀ θ ∈ S, DifferentiableAt ℝ q (f (circleMap x r θ)))
    (hqn : ∀ θ ∈ S, ‖fderiv ℝ q (f (circleMap x r θ))‖ ≤ C) :
    volume ((q ∘ f ∘ circleMap x r) '' S) ≤
      ∫⁻ θ in S, ENNReal.ofReal (C * |r|) * ‖deriv f (circleMap x r θ)‖ₑ := by
  have hp (θ : ℝ) (hθ : θ ∈ S) : DifferentiableAt ℝ (q ∘ f ∘ circleMap x r) θ :=
    (hq θ hθ).comp θ (((hf θ hθ).restrictScalars ℝ).comp θ (differentiable_circleMap x r θ))
  apply (volume_image_le_lintegral_enorm_deriv hS hp).trans
  refine setLIntegral_mono' hS fun θ hθ => ?_
  have hc := differentiable_circleMap x r θ
  have hfc := hf θ hθ
  have hfr := hfc.restrictScalars ℝ
  have hqθ := hq θ hθ
  have hnormc : ‖fderiv ℝ (circleMap x r) θ‖ = |r| := by
    rw [← norm_deriv_eq_norm_fderiv, deriv_circleMap]
    simp
  have hnormf : ‖fderiv ℝ f (circleMap x r θ)‖ = ‖deriv f (circleMap x r θ)‖ := by
    rw [hfc.fderiv_restrictScalars (𝕜 := ℝ), ContinuousLinearMap.norm_restrictScalars,
      norm_deriv_eq_norm_fderiv]
  have hnormp : ‖deriv (q ∘ f ∘ circleMap x r) θ‖ ≤ C * |r| * ‖deriv f (circleMap x r θ)‖ := by
    rw [norm_deriv_eq_norm_fderiv, fderiv_comp θ hqθ (hfr.comp θ hc), fderiv_comp θ hfr hc]
    calc
      _ ≤ ‖fderiv ℝ q (f (circleMap x r θ))‖ *
          ‖(fderiv ℝ f (circleMap x r θ)).comp (fderiv ℝ (circleMap x r) θ)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C * (‖deriv f (circleMap x r θ)‖ * |r|) := by
        gcongr
        · exact hqn θ hθ
        · rw [← hnormf, ← hnormc]
          exact ContinuousLinearMap.opNorm_comp_le _ _
      _ = _ := by ring
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (mul_nonneg hC (abs_nonneg _))]
  exact ENNReal.ofReal_le_ofReal hnormp

/-- A real projection of the holomorphic image of the part of a circle inside the domain
    has measure at most the polar slice length times a bound for the outer derivative. -/
theorem volume_image_inter_sphere_le_polar_length {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {q : ℂ → ℝ} {x : ℂ} {r C : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C)
    (hq : ∀ z ∈ U ∩ Metric.sphere x r, DifferentiableAt ℝ q (f z))
    (hqn : ∀ z ∈ U ∩ Metric.sphere x r, ‖fderiv ℝ q (f z)‖ ≤ C) :
    volume ((q ∘ f) '' (U ∩ Metric.sphere x r)) ≤ ENNReal.ofReal C *
      (ENNReal.ofReal r * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        U.indicator (fun z => ‖deriv f z‖ₑ) (x + Complex.polarCoord.symm (r, θ))) := by
  let A : Set ℝ := Ioo (-Real.pi) Real.pi
  let S : Set ℝ := circleMap x r ⁻¹' U ∩ A
  let p : ℝ → ℝ := q ∘ f ∘ circleMap x r
  have hSm : MeasurableSet S := (hU.measurableSet.preimage (measurable_circleMap _ _)).inter
    measurableSet_Ioo
  have hs (θ : ℝ) (hθ : θ ∈ S) : circleMap x r θ ∈ U ∩ Metric.sphere x r := by
    refine ⟨hθ.1, ?_⟩
    have hmem := circleMap_mem_sphere' x r θ
    rw [abs_of_pos hr] at hmem
    exact hmem
  have hsub : (q ∘ f) '' (U ∩ Metric.sphere x r) ⊆ insert (p Real.pi) (p '' S) := by
    rintro _ ⟨z, hz, rfl⟩
    rcases sphere_subset_insert_image_circleMap hr hz.2 with hcut | ⟨θ, hθ, hθz⟩
    · exact Or.inl (congrArg (q ∘ f) hcut)
    · have hθU : circleMap x r θ ∈ U := by rw [hθz]; exact hz.1
      exact Or.inr ⟨θ, ⟨hθU, hθ⟩, congrArg (q ∘ f) hθz⟩
  have hlen : (∫⁻ θ in S, ‖deriv f (circleMap x r θ)‖ₑ) =
      ∫⁻ θ in A, U.indicator (fun z => ‖deriv f z‖ₑ) (x + Complex.polarCoord.symm (r, θ)) := by
    simp_rw [← circleMap_eq_add_polarCoord_symm]
    rw [← Measure.restrict_restrict (hU.measurableSet.preimage (measurable_circleMap x r)),
      ← lintegral_indicator (hU.measurableSet.preimage (measurable_circleMap x r))]
    rfl
  calc
    _ ≤ volume (insert (p Real.pi) (p '' S)) := measure_mono hsub
    _ ≤ volume (p '' S) := by
      rw [insert_eq]
      exact (measure_union_le _ _).trans_eq (by rw [measure_singleton, zero_add])
    _ ≤ ∫⁻ θ in S, ENNReal.ofReal (C * |r|) * ‖deriv f (circleMap x r θ)‖ₑ :=
      volume_image_circleMap_comp_le_lintegral hSm hC
        (fun θ hθ => hf.differentiableAt (hU.mem_nhds (hs θ hθ).1))
        (fun θ hθ => hq _ (hs θ hθ)) (fun θ hθ => hqn _ (hs θ hθ))
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, abs_of_pos hr,
        ENNReal.ofReal_mul hC, mul_assoc, hlen]

private theorem unit_cap_preconnected {c : ℝ} (hc : 0 < c) :
    IsPreconnected {v : ℂ | ‖v‖ = 1 ∧ c < v.re} := by
  let s : Set ℂ := Metric.closedBall 0 1 ∩ {v : ℂ | c < v.re}
  have hs : Convex ℝ s := by
    exact (convex_closedBall 0 1).inter ((convex_Ioi c).linear_preimage Complex.reLm)
  have hspos : ∀ v ∈ s, 0 < ‖v‖ := by
    intro v hv
    have h : 0 < v.re := lt_trans hc hv.2
    exact lt_of_lt_of_le h (Complex.re_le_norm v)
  let f : ℂ → ℂ := fun v => v / (‖v‖ : ℂ)
  have hcont : ContinuousOn f s := by
    apply continuousOn_id.div
    · exact Complex.continuous_ofReal.comp_continuousOn continuous_norm.continuousOn
    · intro v hv
      exact_mod_cast (hspos v hv).ne'
  have himage : f '' s = {v : ℂ | ‖v‖ = 1 ∧ c < v.re} := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hpos := hspos w hw
      have hle : ‖w‖ ≤ 1 := by simpa [s, Metric.mem_closedBall, dist_zero_right] using hw.1
      have hre : 0 < w.re := lt_trans hc hw.2
      constructor
      · simp [f, hpos.ne']
      · change c < (w / (‖w‖ : ℂ)).re
        rw [Complex.div_ofReal_re]
        have : w.re ≤ w.re / ‖w‖ := (le_div_iff₀ hpos).2 (by nlinarith)
        exact lt_of_lt_of_le hw.2 this
    · rintro ⟨hvnorm, hvre⟩
      refine ⟨v, ⟨?_, hvre⟩, ?_⟩
      · simp [Metric.mem_closedBall, dist_zero_right, hvnorm]
      · simp [f, hvnorm]
  rw [← himage]
  exact hs.isPreconnected.image f hcont

private theorem norm_affine_lt_one {a v : ℂ} {r : ℝ} (ha : ‖a‖ = 1)
    (hr : 0 < r) (hv : ‖v‖ = 1) :
    ‖a - (r : ℂ) * a * v‖ < 1 ↔ r / 2 < v.re := by
  have hns : Complex.normSq v = 1 := by rw [Complex.normSq_eq_norm_sq, hv]; norm_num
  have hsq : v.re ^ 2 + v.im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using hns
  have hmul := congrArg (fun x : ℝ => r ^ 2 * x) hsq
  have hcalc : Complex.normSq (1 - (r : ℂ) * v) = 1 + r ^ 2 - 2 * r * v.re := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [hmul]
  have hn : ‖a - (r : ℂ) * a * v‖ = ‖1 - (r : ℂ) * v‖ := by
    have heq : a - (r : ℂ) * a * v = a * (1 - (r : ℂ) * v) := by ring
    rw [heq, norm_mul, ha, one_mul]
  rw [hn]
  have hnorm : ‖1 - (r : ℂ) * v‖ ^ 2 = 1 + r ^ 2 - 2 * r * v.re := by
    rw [← Complex.normSq_eq_norm_sq, hcalc]
  have hnonneg := norm_nonneg (1 - (r : ℂ) * v)
  constructor <;> intro h <;> nlinarith [sq_nonneg (‖1 - (r : ℂ) * v‖ - 1)]

/-- The intersection of the open unit disk with a circle centered on its boundary is preconnected. -/
theorem isPreconnected_ball_inter_sphere {a : ℂ} {r : ℝ} (ha : ‖a‖ = 1)
    (hr : 0 < r) :
    IsPreconnected (Metric.ball (0 : ℂ) 1 ∩ Metric.sphere a r) := by
  let f : ℂ → ℂ := fun v => a - (r : ℂ) * a * v
  let s : Set ℂ := {v : ℂ | ‖v‖ = 1 ∧ r / 2 < v.re}
  have hc : IsPreconnected s := unit_cap_preconnected (by linarith)
  have hf : Continuous f := by fun_prop
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have heq : f '' s = Metric.ball (0 : ℂ) 1 ∩ Metric.sphere a r := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      constructor
      · simpa [Metric.mem_ball, dist_zero_right, f] using
          (norm_affine_lt_one ha hr hv.1).2 hv.2
      · change dist (a - (r : ℂ) * a * v) a = r
        rw [dist_eq_norm]
        have : a - (r : ℂ) * a * v - a = -((r : ℂ) * a * v) := by ring
        rw [this, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr, ha, hv.1]
        ring
    · rintro ⟨hzball, hzsphere⟩
      let v : ℂ := (a - z) / ((r : ℂ) * a)
      have hvnorm : ‖v‖ = 1 := by
        have hdist : ‖a - z‖ = r := by
          simpa [dist_eq_norm, norm_sub_rev] using hzsphere
        simp [v, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr, ha, hdist, hr.ne']
      have hfv : f v = z := by
        dsimp [f, v]
        field_simp
        ring
      refine ⟨v, ⟨hvnorm, ?_⟩, hfv⟩
      apply (norm_affine_lt_one ha hr hvnorm).1
      simpa [f, hfv, Metric.mem_ball, dist_zero_right] using hzball
  rw [← heq]
  exact hc.image f hf.continuousOn

end Rigidity.Section2

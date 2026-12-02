import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Group.LIntegral

/-! Circular slice lengths of injective holomorphic maps. -/

open MeasureTheory Set
open scoped ENNReal

namespace Rigidity.Section2

/-- The real Jacobian of a complex-differentiable map is the squared norm of its complex
    derivative. -/
private theorem abs_det_fderiv_eq_norm_deriv_sq {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) : |(fderiv ℝ f z).det| = ‖deriv f z‖ ^ 2 := by
  have hdet : (fderiv ℂ f z : ℂ →ₗ[ℂ] ℂ).det = deriv f z := by
    rw [LinearMap.det_ring]
    rfl
  rw [hf.fderiv_restrictScalars (𝕜 := ℝ)]
  change |LinearMap.det (((fderiv ℂ f z).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)| = _
  rw [ContinuousLinearMap.coe_restrictScalars, LinearMap.det_restrictScalars, hdet,
    Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]

/-- The area of the image of an open set under an injective holomorphic map equals the integral
    of the squared norm of the complex derivative. -/
theorem volume_image_eq_lintegral_norm_deriv_sq {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) :
    volume (f '' U) = ∫⁻ z in U, ‖deriv f z‖ₑ ^ 2 := by
  have hdiff (z : ℂ) (hz : z ∈ U) : DifferentiableAt ℂ f z :=
    hf.differentiableAt (hU.mem_nhds hz)
  have hfd (z : ℂ) (hz : z ∈ U) : HasFDerivWithinAt f (fderiv ℝ f z) U z :=
    ((hdiff z hz).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hU.measurableSet hfd hinj]
  refine setLIntegral_congr_fun hU.measurableSet fun z hz => ?_
  rw [abs_det_fderiv_eq_norm_deriv_sq (hdiff z hz), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm]

private theorem sq_lintegral_Ioo_neg_pi_le {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ θ in Ioo (-Real.pi) Real.pi, G θ) ^ 2 ≤
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ θ in Ioo (-Real.pi) Real.pi, G θ ^ 2 := by
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq
    (volume.restrict (Ioo (-Real.pi) Real.pi)) Real.HolderConjugate.two_two
    hG.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  have hlen : Real.pi - -Real.pi = 2 * Real.pi := by ring
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply,
    MeasurableSet.univ, univ_inter, Real.volume_Ioo, hlen, one_mul] at hcs
  have hsq (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  calc
    _ ≤ ((∫⁻ θ in Ioo (-Real.pi) Real.pi, G θ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (2 * Real.pi) ^ (1 / 2 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ bot_le hcs 2
    _ = _ := by
      rw [mul_pow, hsq, hsq, mul_comm]
      simp_rw [ENNReal.rpow_two]

/-- The squared polar slice lengths, integrated against the inverse radius, are bounded by
    the area integral of the squared density. -/
theorem lintegral_polar_length_sq_div_le {G : ℂ → ℝ≥0∞} (hG : Measurable G) (R : ℝ) :
    (∫⁻ r in Ioo 0 R, ((ENNReal.ofReal r) * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        G (Complex.polarCoord.symm (r, θ))) ^ 2 * (ENNReal.ofReal r)⁻¹) ≤
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ z, G z ^ 2 := by
  have hPc : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
    simp_rw [Complex.polarCoord_symm_apply]
    fun_prop
  set S : Set (ℝ × ℝ) := Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi
  have hST : S ⊆ Complex.polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    rw [Complex.polarCoord_target]
    exact ⟨hr.1, hθ.1, hθ.2⟩
  have hpolar : ∫⁻ p in S, ENNReal.ofReal p.1 * G (Complex.polarCoord.symm p) ^ 2 ≤
      ∫⁻ z, G z ^ 2 := by
    rw [← Complex.lintegral_comp_polarCoord_symm]
    exact lintegral_mono_set hST
  have htonelli : (∫⁻ r in Ioo 0 R, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r * G (Complex.polarCoord.symm (r, θ)) ^ 2) =
      ∫⁻ p in S, ENNReal.ofReal p.1 * G (Complex.polarCoord.symm p) ^ 2 := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
    exact ((ENNReal.measurable_ofReal.comp measurable_fst).mul
      ((hG.comp hPc.measurable).pow_const 2)).aemeasurable
  calc
    _ ≤ ∫⁻ r in Ioo 0 R, ENNReal.ofReal (2 * Real.pi) * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r * G (Complex.polarCoord.symm (r, θ)) ^ 2 := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro r hr
      let g : ℝ → ℝ≥0∞ := fun θ => G (Complex.polarCoord.symm (r, θ))
      have hg : Measurable g := hG.comp (hPc.comp (Continuous.prodMk_right r)).measurable
      have hne0 : ENNReal.ofReal r ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hr.1
      have hnet : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
      have cancel (b : ℝ≥0∞) : (ENNReal.ofReal r * b) ^ 2 * (ENNReal.ofReal r)⁻¹ =
          ENNReal.ofReal r * b ^ 2 := by
        calc
          _ = ENNReal.ofReal r * b ^ 2 * (ENNReal.ofReal r * (ENNReal.ofReal r)⁻¹) := by ring
          _ = _ := by rw [ENNReal.mul_inv_cancel hne0 hnet, mul_one]
      change _ * _ ≤ ENNReal.ofReal (2 * Real.pi) * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r * g θ ^ 2
      rw [cancel, lintegral_const_mul' _ _ hnet, ← mul_left_comm]
      exact mul_le_mul_right (sq_lintegral_Ioo_neg_pi_le hg) _
    _ = ENNReal.ofReal (2 * Real.pi) * ∫⁻ p in S,
        ENNReal.ofReal p.1 * G (Complex.polarCoord.symm p) ^ 2 := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, htonelli]
    _ ≤ _ := mul_le_mul_right hpolar _

/-- A finite inverse-weighted lower integral forces arbitrarily small values near zero. -/
private theorem exists_small_of_lintegral_inv_lt_top
    (L : ℝ → ℝ≥0∞) {R : ℝ}
    (hfin : (∫⁻ r in Ioo 0 R, L r * ENNReal.ofReal r⁻¹) < ∞)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) (hε : 0 < ε) :
    ∃ r ∈ Ioo 0 ρ, L r < ENNReal.ofReal ε := by
  by_contra h
  push Not at h
  have hbound :
      (∫⁻ r in Ioo 0 ρ, ENNReal.ofReal ε * ENNReal.ofReal r⁻¹) < ∞ := by
    refine lt_of_le_of_lt ?_ hfin
    calc
      (∫⁻ r in Ioo 0 ρ, ENNReal.ofReal ε * ENNReal.ofReal r⁻¹) ≤
          ∫⁻ r in Ioo 0 ρ, L r * ENNReal.ofReal r⁻¹ := by
            apply lintegral_mono_ae
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
            exact mul_le_mul_left (h r hr) _
      _ ≤ ∫⁻ r in Ioo 0 R, L r * ENNReal.ofReal r⁻¹ :=
        lintegral_mono_set (Ioo_subset_Ioo le_rfl hρR)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hbound
  have hinv : (∫⁻ r in Ioo 0 ρ, ENNReal.ofReal r⁻¹) < ∞ := by
    have hne : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
    by_contra hn
    have ht : (∫⁻ r in Ioo 0 ρ, ENNReal.ofReal r⁻¹) = ∞ := top_unique (not_lt.mp hn)
    rw [ht, ENNReal.mul_top hne] at hbound
    exact (lt_irrefl ∞) hbound
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioo 0 ρ)] (fun r : ℝ => r⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact inv_nonneg.mpr hr.1.le
  have hint : IntegrableOn (fun r : ℝ => r⁻¹) (Ioo 0 ρ) :=
    ⟨measurable_inv.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnonneg).2 hinv⟩
  have hpow : IntegrableOn (fun r : ℝ => r ^ (-1 : ℝ)) (Ioo 0 ρ) := by
    simpa only [Real.rpow_neg_one] using hint
  have : (-1 : ℝ) < -1 := (intervalIntegral.integrableOn_Ioo_rpow_iff hρ).1 hpow
  exact (lt_irrefl _) this

private theorem exists_lt_polar_length {G : ℂ → ℝ≥0∞} (hG : Measurable G)
    (hfin : (∫⁻ z, G z ^ 2) < ∞) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ r ∈ Ioo 0 R, ENNReal.ofReal r * (∫⁻ θ in Ioo (-Real.pi) Real.pi,
      G (Complex.polarCoord.symm (r, θ))) < ENNReal.ofReal ε := by
  let L : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal r * (∫⁻ θ in Ioo (-Real.pi) Real.pi,
    G (Complex.polarCoord.symm (r, θ)))
  have hbound : (∫⁻ r in Ioo 0 R, L r ^ 2 * ENNReal.ofReal r⁻¹) < ∞ := by
    rw [setLIntegral_congr_fun measurableSet_Ioo
      (fun r hr => by rw [ENNReal.ofReal_inv_of_pos hr.1])]
    exact (lintegral_polar_length_sq_div_le hG R).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  obtain ⟨r, hr, hsmall⟩ := exists_small_of_lintegral_inv_lt_top
    (fun r => L r ^ 2) hbound hR le_rfl (sq_pos_of_pos hε)
  refine ⟨r, hr, ?_⟩
  change L r < ENNReal.ofReal ε
  by_contra! hlarge
  have hle := pow_le_pow_left₀ bot_le hlarge 2
  rw [← ENNReal.ofReal_pow hε.le] at hle
  exact (not_le_of_gt hsmall) hle

/-- A holomorphic injection with bounded image has arbitrarily short circular slices about
    any center. Only the part of a circle inside the domain contributes to the length. -/
theorem exists_lt_holomorphic_polar_length {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U)
    (hbounded : Bornology.IsBounded (f '' U)) (x : ℂ) {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) :
    ∃ r ∈ Ioo 0 R, ENNReal.ofReal r * (∫⁻ θ in Ioo (-Real.pi) Real.pi,
      U.indicator (fun z => ‖deriv f z‖ₑ) (x + Complex.polarCoord.symm (r, θ))) <
        ENNReal.ofReal ε := by
  let H : ℂ → ℝ≥0∞ := U.indicator (fun z => ‖deriv f z‖ₑ)
  let G : ℂ → ℝ≥0∞ := fun z => H (x + z)
  have hHm : Measurable H := (measurable_deriv f).enorm.indicator hU.measurableSet
  have hGm : Measurable G := hHm.comp (measurable_const.add measurable_id)
  have hsq : ∀ z, H z ^ 2 = U.indicator (fun w => ‖deriv f w‖ₑ ^ 2) z := by
    intro z
    by_cases hz : z ∈ U <;> simp [H, hz]
  have hGfin : (∫⁻ z, G z ^ 2) < ∞ := by
    change (∫⁻ z, H (x + z) ^ 2) < ∞
    rw [lintegral_add_left_eq_self (fun z => H z ^ 2) x]
    simp_rw [hsq, lintegral_indicator hU.measurableSet,
      ← volume_image_eq_lintegral_norm_deriv_sq hU hf hinj]
    exact hbounded.measure_lt_top
  exact exists_lt_polar_length hGm hGfin hR hε

end Rigidity.Section2

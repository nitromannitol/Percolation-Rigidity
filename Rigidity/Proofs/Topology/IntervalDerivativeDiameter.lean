import Rigidity.Proofs.Topology.IntervalDerivativeExtension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-! # Diameter bounds for interval extensions -/

open Set MeasureTheory Filter
open scoped Interval Topology

namespace Rigidity.Topology

/-- The diameter of a continuous extension is bounded by the integral of the speed. -/
theorem dist_le_integral_norm_deriv_of_extension
    {a b : ℝ} {f F : ℝ → ℂ}
    (hF : ContinuousOn F (Icc a b)) (heq : EqOn F f (Ioo a b))
    (hf : DifferentiableOn ℝ f (Ioo a b))
    (hi : IntegrableOn (deriv f) (Ioo a b))
    {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    dist (F u) (F v) ≤ ∫ x in Ioo a b, ‖deriv f x‖ := by
  have ordered : ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      dist (F u) (F v) ≤ ∫ x in Ioo a b, ‖deriv f x‖ := by
    intro u v hu hv huv
    have hsub : Ioo u v ⊆ Ioo a b := Ioo_subset_Ioo hu.1 hv.2
    have hevent (x : ℝ) (hx : x ∈ Ioo a b) : F =ᶠ[𝓝 x] f := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact heq hy
    have hd : DifferentiableOn ℝ F (Ioo u v) := by
      intro x hx
      exact ((hf.differentiableAt (isOpen_Ioo.mem_nhds (hsub hx))).congr_of_eventuallyEq
        (hevent x (hsub hx))).differentiableWithinAt
    have hnorm : IntegrableOn (fun x => ‖deriv f x‖) (Ioo a b) := hi.norm
    have hbi : IntervalIntegrable (fun x => ‖deriv f x‖) volume u v :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le huv).2 (hnorm.mono_set hsub)
    have hbound : ‖F v - F u‖ ≤ ∫ x in u..v, ‖deriv f x‖ := by
      apply norm_sub_le_integral_of_norm_deriv_le_of_le huv
        (hF.mono (Icc_subset_Icc hu.1 hv.2)) hd
      · exact Filter.Eventually.of_forall (fun x hx => le_of_eq
          (congrArg norm ((hevent x (hsub hx)).deriv_eq)))
      · exact hbi
    calc
      dist (F u) (F v) = ‖F v - F u‖ := by rw [dist_comm, dist_eq_norm]
      _ ≤ ∫ x in u..v, ‖deriv f x‖ := hbound
      _ = ∫ x in Ioo u v, ‖deriv f x‖ := by
        rw [intervalIntegral.integral_of_le huv, integral_Ioc_eq_integral_Ioo]
      _ ≤ ∫ x in Ioo a b, ‖deriv f x‖ :=
        setIntegral_mono_set hnorm (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
          (Filter.Eventually.of_forall hsub)
  rcases le_total u v with huv | hvu
  · exact ordered hu hv huv
  · rw [dist_comm]
    exact ordered hv hu hvu

end Rigidity.Topology

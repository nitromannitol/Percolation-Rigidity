import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Extension from an interval with integrable derivative

A Banach-valued differentiable curve with integrable derivative on an open interval extends
continuously to the real line.
-/

open Set MeasureTheory
open scoped Interval

namespace Rigidity.Topology

/-- A differentiable curve with integrable derivative on an open interval admits a continuous
extension to the real line. -/
theorem exists_continuous_extension_of_integrableOn_deriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} {f : ℝ → E} (hf : DifferentiableOn ℝ f (Ioo a b))
    (hi : IntegrableOn (deriv f) (Ioo a b)) :
    ∃ F : ℝ → E, Continuous F ∧ EqOn F f (Ioo a b) := by
  classical
  by_cases h : (Ioo a b).Nonempty
  · obtain ⟨c, hc⟩ := h
    let g : ℝ → E := (Ioo a b).indicator (deriv f)
    have hg : Integrable g := hi.integrable_indicator measurableSet_Ioo
    refine ⟨fun x => f c + ∫ t in c..x, g t, ?_, ?_⟩
    · exact continuous_const.add (intervalIntegral.continuous_primitive
        (fun _ _ => hg.intervalIntegrable) c)
    · intro x hx
      have hsub : [[c, x]] ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset hc hx
      have hdiff : ∀ y ∈ [[c, x]], DifferentiableAt ℝ f y := by
        intro y hy
        exact hf.differentiableAt (isOpen_Ioo.mem_nhds (hsub hy))
      have hint : IntervalIntegrable (deriv f) volume c x :=
        (hi.mono_set hsub).intervalIntegrable
      have heq : (∫ t in c..x, g t) = ∫ t in c..x, deriv f t := by
        apply intervalIntegral.integral_congr
        intro y hy
        exact indicator_of_mem (hsub hy) (deriv f)
      change f c + (∫ t in c..x, g t) = f x
      rw [heq, intervalIntegral.integral_deriv_eq_sub hdiff hint, add_comm]
      exact sub_add_cancel (f x) (f c)
  · refine ⟨fun _ => 0, continuous_const, ?_⟩
    intro x hx
    exact (h ⟨x, hx⟩).elim

end Rigidity.Topology

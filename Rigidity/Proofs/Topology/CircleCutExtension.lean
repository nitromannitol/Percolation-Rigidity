import Rigidity.Proofs.Topology.CircleCutAngles
import Rigidity.Proofs.Topology.IntervalDerivativeExtension
import Rigidity.Proofs.Topology.ConformalLengthArea

/-! Continuous extensions of short holomorphic circular cuts. -/

open MeasureTheory Set
open scoped ENNReal

namespace Rigidity.Section2

/-- A finite polar length gives an integrable derivative and a continuous extension of the
holomorphic image of the circular arc inside the unit disk. -/
theorem circleCut_integrable_deriv_and_extension {g : ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hlen : ENNReal.ofReal r * (∫⁻ θ in Ioo (-Real.pi) Real.pi,
      (Metric.ball (0 : ℂ) 1).indicator (fun z => ‖deriv g z‖ₑ)
        ((-1 : ℂ) + Complex.polarCoord.symm (r, θ))) < ∞) :
    IntegrableOn (deriv (g ∘ circleMap (-1) r))
        (Ioo (-Real.arccos (r / 2)) (Real.arccos (r / 2))) ∧
      ∃ F : ℝ → ℂ, Continuous F ∧
        EqOn F (g ∘ circleMap (-1) r)
          (Ioo (-Real.arccos (r / 2)) (Real.arccos (r / 2))) := by
  let A : Set ℝ := Ioo (-Real.arccos (r / 2)) (Real.arccos (r / 2))
  let B : Set ℝ := Ioo (-Real.pi) Real.pi
  let c : ℝ → ℂ := circleMap (-1) r
  have hangle : Real.arccos (r / 2) < Real.pi := Real.arccos_lt_pi.mpr (by linarith)
  have hAB : A ⊆ B := Ioo_subset_Ioo (by linarith) (le_of_lt hangle)
  have hc (θ : ℝ) (hθ : θ ∈ A) : c θ ∈ Metric.ball (0 : ℂ) 1 :=
    (circleMap_neg_one_mem_ball_iff hr hr1 (hAB hθ)).2 hθ
  have hdiff (θ : ℝ) (hθ : θ ∈ A) : DifferentiableAt ℝ (g ∘ c) θ :=
    ((hg.differentiableAt (Metric.isOpen_ball.mem_nhds (hc θ hθ))).restrictScalars ℝ).comp θ
      (differentiable_circleMap (-1) r θ)
  have hn (θ : ℝ) (hθ : θ ∈ A) :
      ‖deriv (g ∘ c) θ‖ ≤ r * ‖deriv g (c θ)‖ := by
    have hgθ := hg.differentiableAt (Metric.isOpen_ball.mem_nhds (hc θ hθ))
    have hnormg : ‖fderiv ℝ g (c θ)‖ = ‖deriv g (c θ)‖ := by
      rw [hgθ.fderiv_restrictScalars (𝕜 := ℝ), ContinuousLinearMap.norm_restrictScalars,
        norm_deriv_eq_norm_fderiv]
    have hnormc : ‖fderiv ℝ c θ‖ = r := by
      rw [← norm_deriv_eq_norm_fderiv, deriv_circleMap]
      simp [abs_of_pos hr]
    rw [norm_deriv_eq_norm_fderiv,
      fderiv_comp θ (hgθ.restrictScalars ℝ) (differentiable_circleMap (-1) r θ)]
    calc
      _ ≤ ‖fderiv ℝ g (c θ)‖ * ‖fderiv ℝ c θ‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ = _ := by rw [hnormg, hnormc, mul_comm]
  have hint : IntegrableOn (deriv (g ∘ c)) A := by
    refine ⟨(measurable_deriv (g ∘ c)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    calc
      (∫⁻ θ in A, ‖deriv (g ∘ c) θ‖ₑ) ≤
          ∫⁻ θ in A, ENNReal.ofReal r *
            (Metric.ball (0 : ℂ) 1).indicator (fun z => ‖deriv g z‖ₑ)
              ((-1 : ℂ) + Complex.polarCoord.symm (r, θ)) := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro θ hθ
        rw [← circleMap_eq_add_polarCoord_symm, indicator_of_mem (hc θ hθ)]
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hr.le]
        exact ENNReal.ofReal_le_ofReal (hn θ hθ)
      _ ≤ ∫⁻ θ in B, ENNReal.ofReal r *
            (Metric.ball (0 : ℂ) 1).indicator (fun z => ‖deriv g z‖ₑ)
              ((-1 : ℂ) + Complex.polarCoord.symm (r, θ)) := lintegral_mono_set hAB
      _ = ENNReal.ofReal r * (∫⁻ θ in B,
            (Metric.ball (0 : ℂ) 1).indicator (fun z => ‖deriv g z‖ₑ)
              ((-1 : ℂ) + Complex.polarCoord.symm (r, θ))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ < ∞ := hlen
  exact ⟨hint, Rigidity.Topology.exists_continuous_extension_of_integrableOn_deriv
    (fun θ hθ => (hdiff θ hθ).differentiableWithinAt) hint⟩

/-- A bounded holomorphic injection admits arbitrarily small circular cuts with continuously
extended image arcs. -/
theorem exists_small_circleCut_extension {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hinj : InjOn g (Metric.ball 0 1))
    (hbounded : Bornology.IsBounded (g '' Metric.ball 0 1))
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ r ∈ Ioo 0 R, r < 1 ∧
      ENNReal.ofReal r * (∫⁻ θ in Ioo (-Real.pi) Real.pi,
        (Metric.ball (0 : ℂ) 1).indicator (fun z => ‖deriv g z‖ₑ)
          ((-1 : ℂ) + Complex.polarCoord.symm (r, θ))) < ENNReal.ofReal ε ∧
      IntegrableOn (deriv (g ∘ circleMap (-1) r))
        (Ioo (-Real.arccos (r / 2)) (Real.arccos (r / 2))) ∧
      ∃ F : ℝ → ℂ, Continuous F ∧ EqOn F (g ∘ circleMap (-1) r)
        (Ioo (-Real.arccos (r / 2)) (Real.arccos (r / 2))) := by
  obtain ⟨r, hr, hlen⟩ := exists_lt_holomorphic_polar_length Metric.isOpen_ball hg hinj
    hbounded (-1) (lt_min hR zero_lt_one) hε
  refine ⟨r, ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_left _ _)⟩,
    lt_of_lt_of_le hr.2 (min_le_right _ _), hlen, ?_⟩
  exact circleCut_integrable_deriv_and_extension hr.1
    (lt_of_lt_of_le hr.2 (min_le_right _ _)) hg (hlen.trans ENNReal.ofReal_lt_top)

end Rigidity.Section2

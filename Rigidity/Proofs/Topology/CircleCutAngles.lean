import Rigidity.Proofs.Topology.ConformalCircleSlice
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! The angular interval of a circle lying in the unit disk. -/

open Set Metric

namespace Rigidity.Section2

/-- The part of a circle centered at `-1` inside the unit disk is the central arc. -/
theorem circleMap_neg_one_mem_ball_iff {r θ : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    circleMap (-1 : ℂ) r θ ∈ Metric.ball (0 : ℂ) 1 ↔
      θ ∈ Ioo (-Real.arccos (r / 2)) (Real.arccos (r / 2)) := by
  have hnorm : ‖circleMap (-1 : ℂ) r θ‖ ^ 2 =
      1 + r ^ 2 - 2 * r * Real.cos θ := by
    calc
      ‖circleMap (-1 : ℂ) r θ‖ ^ 2 =
          (-1 + r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            simp [circleMap, pow_two]
      _ = 1 + r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) -
          2 * r * Real.cos θ := by ring
      _ = 1 + r ^ 2 - 2 * r * Real.cos θ := by
        rw [Real.cos_sq_add_sin_sq]
        ring
  have hball : circleMap (-1 : ℂ) r θ ∈ Metric.ball (0 : ℂ) 1 ↔
      r / 2 < Real.cos θ := by
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), hnorm]
    constructor
    · intro h
      have hp : 0 < r * (2 * Real.cos θ - r) := by
        nlinarith
      by_contra! hc
      have hn := mul_nonpos_of_nonneg_of_nonpos hr.le
        (show 2 * Real.cos θ - r ≤ 0 by linarith)
      linarith
    · intro h
      have hp : 0 < r * (2 * Real.cos θ - r) :=
        mul_pos hr (by linarith)
      nlinarith
  have habs : |θ| < Real.pi := abs_lt.mpr ⟨hθ.1, hθ.2⟩
  have hc : Real.cos (Real.arccos (r / 2)) = r / 2 :=
    Real.cos_arccos (by linarith) (by linarith)
  have hangle : r / 2 < Real.cos θ ↔ |θ| < Real.arccos (r / 2) := by
    calc
      r / 2 < Real.cos θ ↔ Real.cos (Real.arccos (r / 2)) < Real.cos |θ| := by
        rw [hc, Real.cos_abs]
      _ ↔ |θ| < Real.arccos (r / 2) :=
        Real.strictAntiOn_cos.lt_iff_gt
          ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
          ⟨abs_nonneg _, habs.le⟩
  simpa only [Set.mem_Ioo, abs_lt] using hball.trans hangle

end Rigidity.Section2

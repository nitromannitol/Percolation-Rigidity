import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.ClusterPt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-!
# The exterior of a boundary-centered disk cut

The unit disk with a closed disk centered on its boundary removed is path connected
when the radius of the removed disk is less than one.
-/

open Set Metric
open scoped Convex InnerProductSpace

namespace DiskCutExterior

private theorem antipode_inner (ξ z : ℂ) (hξ : ‖ξ‖ = 1) :
    ⟪z - ξ, -ξ - z⟫_ℝ = 1 - ‖z‖ ^ 2 := by
  have hsymm : ⟪z, ξ⟫_ℝ = ⟪ξ, z⟫_ℝ := real_inner_comm ξ z
  simp only [inner_sub_left, inner_sub_right, inner_neg_right,
    real_inner_self_eq_norm_sq, hξ, one_pow]
  linarith

private theorem segment_avoids_closedBall {ξ z p : ℂ} {r : ℝ}
    (hz : z ∉ closedBall ξ r) (hinner : 0 ≤ ⟪z - ξ, p - z⟫_ℝ) :
    [z -[ℝ] p] ⊆ (closedBall ξ r)ᶜ := by
  intro q hq
  rw [segment_eq_image'] at hq
  obtain ⟨s, hs, rfl⟩ := hq
  have hz' : r < ‖z - ξ‖ := by
    simpa only [mem_closedBall, dist_eq_norm, not_le] using hz
  have hrepr : z + s • (p - z) - ξ = (z - ξ) + s • (p - z) := by
    abel
  have hsq := norm_add_sq_real (z - ξ) (s • (p - z))
  rw [real_inner_smul_right] at hsq
  have hmul : 0 ≤ s * ⟪z - ξ, p - z⟫_ℝ := mul_nonneg hs.1 hinner
  have hnorm : ‖z - ξ‖ ≤ ‖z + s • (p - z) - ξ‖ := by
    rw [hrepr]
    have h₁ := norm_nonneg (z - ξ)
    have h₂ := norm_nonneg ((z - ξ) + s • (p - z))
    have h₃ := sq_nonneg ‖s • (p - z)‖
    nlinarith
  change z + s • (p - z) ∉ closedBall ξ r
  simp only [mem_closedBall, dist_eq_norm, not_le]
  exact hz'.trans_le hnorm

/-- Removing a boundary-centered closed disk of radius less than one leaves a path-connected set. -/
theorem isPathConnected_ball_diff_closedBall (ξ : ℂ) (r : ℝ)
    (hξ : ξ ∈ sphere (0 : ℂ) 1) (_hr₀ : 0 < r) (hr₁ : r < 1) :
    IsPathConnected (ball (0 : ℂ) 1 \ closedBall ξ r) := by
  have hξnorm : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hzero : (0 : ℂ) ∈ ball (0 : ℂ) 1 \ closedBall ξ r := by
    constructor
    · simp
    · simp only [mem_closedBall, dist_eq_norm, zero_sub, norm_neg, hξnorm, not_le]
      exact hr₁
  apply isPathConnected_iff.mpr
  refine ⟨⟨0, hzero⟩, ?_⟩
  intro z hz w hw
  have hanti (u : ℂ) (hu : u ∈ ball (0 : ℂ) 1) :
      0 < ⟪u - ξ, -ξ - u⟫_ℝ := by
    rw [antipode_inner ξ u hξnorm]
    have hu' : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
    have hnonneg := norm_nonneg u
    nlinarith
  let U : Set ℝ := {t | 0 < ⟪z - ξ, -(t • ξ) - z⟫_ℝ ∧
                              0 < ⟪w - ξ, -(t • ξ) - w⟫_ℝ}
  have hUopen : IsOpen U := by
    have hzcont : Continuous (fun t : ℝ => ⟪z - ξ, -(t • ξ) - z⟫_ℝ) := by
      fun_prop
    have hwcont : Continuous (fun t : ℝ => ⟪w - ξ, -(t • ξ) - w⟫_ℝ) := by
      fun_prop
    exact (isOpen_lt continuous_const hzcont).inter (isOpen_lt continuous_const hwcont)
  have hUone : (1 : ℝ) ∈ U := by
    change 0 < ⟪z - ξ, -((1 : ℝ) • ξ) - z⟫_ℝ ∧
      0 < ⟪w - ξ, -((1 : ℝ) • ξ) - w⟫_ℝ
    exact ⟨by simpa only [one_smul] using hanti z hz.1,
      by simpa only [one_smul] using hanti w hw.1⟩
  have hclosure : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
    exact ⟨zero_le_one, le_rfl⟩
  obtain ⟨t, htU, ht⟩ := (mem_closure_iff_nhds.mp hclosure) U (hUopen.mem_nhds hUone)
  let p : ℂ := -(t • ξ)
  have hp : p ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    simp only [p, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, hξnorm, mul_one]
    exact ht.2
  have hzseg : [z -[ℝ] p] ⊆ ball (0 : ℂ) 1 \ closedBall ξ r := by
    intro q hq
    exact ⟨(convex_ball (0 : ℂ) 1).segment_subset hz.1 hp hq,
      segment_avoids_closedBall hz.2 (le_of_lt htU.1) hq⟩
  have hwseg : [w -[ℝ] p] ⊆ ball (0 : ℂ) 1 \ closedBall ξ r := by
    intro q hq
    exact ⟨(convex_ball (0 : ℂ) 1).segment_subset hw.1 hp hq,
      segment_avoids_closedBall hw.2 (le_of_lt htU.2) hq⟩
  exact (JoinedIn.of_segment_subset hzseg).trans (JoinedIn.of_segment_subset hwseg).symm

end DiskCutExterior

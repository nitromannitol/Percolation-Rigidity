import Rigidity.Proofs.Topology.PlanarJordan.Arcs

/-!
# Small parameter intervals on an embedded circle
-/

namespace MatedCRTHarmonic.Planar.Jordan.Arcs

open Metric Set Function Real

/-- A sufficiently small interval of angles maps into a prescribed ball, and
some ball about its center meets the embedded circle only in the corresponding
open interval of angles. -/
theorem exists_small_parameter_interval
    (e : sphere (0 : Plane) 1 → Plane) (he : Topology.IsEmbedding e)
    (α ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < π / 2 ∧
      (∀ θ : ℝ, |θ - α| ≤ δ → e (param θ) ∈ ball (e (param α)) ε) ∧
      ∃ ρ : ℝ, 0 < ρ ∧
        ∀ y ∈ range e, y ∈ ball (e (param α)) ρ →
          ∃ θ ∈ Ioo (α - δ) (α + δ), e (param θ) = y := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  have hopen : IsOpen ((fun θ : ℝ => e (param θ)) ⁻¹' ball (e (param α)) ε) :=
    isOpen_ball.preimage (he.continuous.comp continuous_param)
  have hmem : α ∈ (fun θ : ℝ => e (param θ)) ⁻¹' ball (e (param α)) ε :=
    mem_ball_self hε
  obtain ⟨η, hη, hηball⟩ := Metric.isOpen_iff.1 hopen α hmem
  let δ : ℝ := min (η / 2) (π / 4)
  have hδpos : 0 < δ := lt_min (by linarith) (by positivity)
  have hδπ : δ < π / 2 :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith [pi_pos])
  have hδη : δ < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hsmall : ∀ θ : ℝ, |θ - α| ≤ δ →
      e (param θ) ∈ ball (e (param α)) ε := by
    intro θ hθ
    apply hηball
    rw [Metric.mem_ball, Real.dist_eq]
    exact lt_of_le_of_lt hθ hδη
  let A : Set Plane := (fun θ : ℝ => e (param θ)) '' Icc (α + δ) (α + 2 * π - δ)
  have hAclosed : IsClosed A :=
    (isCompact_Icc.image (he.continuous.comp continuous_param)).isClosed
  have hxA : e (param α) ∉ A := by
    rintro ⟨θ, hθ, hθeq⟩
    have hpe : param θ = param α := he.injective hθeq
    obtain ⟨m, hm⟩ := param_eq_iff.1 hpe
    obtain ⟨hθ1, hθ2⟩ := hθ
    have hdiff : (m : ℝ) * (2 * π) = θ - α := by linarith
    have hpos : (0 : ℝ) < (m : ℝ) * (2 * π) := by rw [hdiff]; linarith
    have hlt : (m : ℝ) * (2 * π) < 2 * π := by rw [hdiff]; linarith
    have hmpos : (0 : ℝ) < (m : ℝ) :=
      lt_of_mul_lt_mul_right (by rw [zero_mul]; exact hpos) hp.le
    have hmlt : (m : ℝ) < 1 :=
      lt_of_mul_lt_mul_right (by rw [one_mul]; exact hlt) hp.le
    have hmpos' : (0 : ℤ) < m := by exact_mod_cast hmpos
    have hmlt' : m < (1 : ℤ) := by exact_mod_cast hmlt
    omega
  obtain ⟨ρ, hρ, hρball⟩ := Metric.isOpen_iff.1 hAclosed.isOpen_compl _ hxA
  refine ⟨δ, hδpos, hδπ, hsmall, ρ, hρ, ?_⟩
  intro y hy hyball
  have hyA : y ∉ A := hρball hyball
  obtain ⟨z, rfl⟩ := hy
  obtain ⟨θ₀, hθ₀⟩ := param_surjective z
  let θ := toIcoMod hp α θ₀
  have hθmem : θ ∈ Ico α (α + 2 * π) := toIcoMod_mem_Ico hp α θ₀
  have hθpar : param θ = z := by
    have hz : θ₀ - θ = (toIcoDiv hp α θ₀ : ℤ) • (2 * π) :=
      self_sub_toIcoMod hp α θ₀
    rw [zsmul_eq_mul] at hz
    have h : param θ = param θ₀ := by
      rw [param_eq_iff]
      exact ⟨-(toIcoDiv hp α θ₀), by push_cast; linarith⟩
    rw [h, hθ₀]
  have hθoutside : ¬ (α + δ ≤ θ ∧ θ ≤ α + 2 * π - δ) := by
    intro hθ
    apply hyA
    exact ⟨θ, hθ, congrArg e hθpar⟩
  by_cases hleft : θ < α + δ
  · refine ⟨θ, ⟨by linarith [hθmem.1], hleft⟩, congrArg e hθpar⟩
  · have hright : α + 2 * π - δ < θ := by
      by_contra h
      exact hθoutside ⟨le_of_not_gt hleft, le_of_not_gt h⟩
    refine ⟨θ - 2 * π, ⟨by linarith, by linarith [hθmem.2]⟩, ?_⟩
    have hperiod : param (θ - 2 * π) = param θ := by
      calc
        param (θ - 2 * π) = param ((θ - 2 * π) + 2 * π) :=
          (param_periodic _).symm
        _ = param θ := by congr 1; ring
    rw [hperiod, hθpar]

end MatedCRTHarmonic.Planar.Jordan.Arcs

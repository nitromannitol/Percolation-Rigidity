/- Adapted from Lattice-Probability (https://github.com/nitromannitol/Lattice-Probability),
   `LatticeProb/Bonanno/QuantumZipper/Proofs/Complex/BasicsCayley.lean` at
   08f3048b1df641ec7ca237049e975628ebcfd7f8. -/
/- The Lattice-Probability source credits Leonardo Bonanno's lean-formalizations
   (https://github.com/leobon12/lean-formalizations), module QuantumZipper.Proofs.Complex.BasicsCayley
   at commit 31e7483. -/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Field.Lemmas

/-! Möbius automorphisms of the open unit disk. -/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate

namespace Rigidity.External.RiemannMap

/-- The disk Möbius map `z ↦ (z - a)/(1 - ā z)`. -/
def diskMobius (a z : ℂ) : ℂ := (z - a) / (1 - conj a * z)

theorem normSq_denom_sub_normSq_num (a z : ℂ) :
    normSq (1 - conj a * z) - normSq (z - a) = (1 - normSq a) * (1 - normSq z) := by
  simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, one_re, one_im]
  ring

theorem diskMobius_denom_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - conj a * z ≠ 0 := by
  intro h
  have h1 : conj a * z = 1 := by linear_combination -h
  have := congrArg norm h1
  rw [norm_mul, Complex.norm_conj, norm_one] at this
  nlinarith [norm_nonneg a, norm_nonneg z]

theorem one_sub_sq_norm_diskMobius {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - ‖diskMobius a z‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / normSq (1 - conj a * z) := by
  have h0 := diskMobius_denom_ne_zero ha hz
  have hn : normSq (1 - conj a * z) ≠ 0 := (normSq_pos.2 h0).ne'
  rw [diskMobius, norm_div, div_pow, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
    Complex.sq_norm, eq_div_iff hn, sub_mul, div_mul_cancel₀ _ hn, one_mul]
  linear_combination normSq_denom_sub_normSq_num a z

theorem diskMobius_mem_ball {a z : ℂ} (ha : ‖a‖ < 1) (hz : z ∈ ball (0 : ℂ) 1) :
    diskMobius a z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hz ⊢
  have h := one_sub_sq_norm_diskMobius ha hz.le
  have : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / normSq (1 - conj a * z) :=
    div_pos (mul_pos (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg z]))
      (normSq_pos.2 (diskMobius_denom_ne_zero ha hz.le))
  nlinarith [norm_nonneg (diskMobius a z)]

theorem diskMobius_self (a : ℂ) : diskMobius a a = 0 := by simp [diskMobius]

theorem diskMobius_neg_diskMobius {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    diskMobius (-a) (diskMobius a z) = z := by
  have h0 := diskMobius_denom_ne_zero ha hz
  have hna : (1 : ℂ) - conj a * a ≠ 0 := by
    rw [mul_comm, Complex.mul_conj']
    intro h
    have : ‖a‖ ^ 2 = 1 := by exact_mod_cast (sub_eq_zero.1 h).symm
    nlinarith [norm_nonneg a]
  have h0' : 1 - z * conj a ≠ 0 := by rw [mul_comm]; exact h0
  have hna' : 1 - a * conj a ≠ 0 := by rw [mul_comm]; exact hna
  have e1 : (z - a) / (1 - conj a * z) - -a = z * (1 - conj a * a) / (1 - conj a * z) := by
    field_simp; ring
  have e2 : 1 - conj (-a) * ((z - a) / (1 - conj a * z)) =
      (1 - conj a * a) / (1 - conj a * z) := by
    rw [map_neg]; field_simp; ring
  unfold diskMobius
  rw [e1, e2]
  field_simp

theorem differentiableOn_diskMobius {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (diskMobius a) (closedBall (0 : ℂ) 1) := fun z hz => by
  have : DifferentiableAt ℂ (fun w : ℂ => (w - a) / (1 - conj a * w)) z :=
    DifferentiableAt.div (by fun_prop) (by fun_prop)
      (diskMobius_denom_ne_zero ha (mem_closedBall_zero_iff.1 hz))
  exact this.differentiableWithinAt

end Rigidity.External.RiemannMap

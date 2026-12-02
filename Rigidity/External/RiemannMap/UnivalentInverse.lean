/- Adapted from Lattice-Probability (https://github.com/nitromannitol/Lattice-Probability),
   `LatticeProb/Bonanno/QuantumZipper/Proofs/Complex/BasicsUnivalent.lean` at
   08f3048b1df641ec7ca237049e975628ebcfd7f8.
   Original source: Leonardo Bonanno, lean-formalizations
   (https://github.com/leobon12/lean-formalizations), commit 31e7483. -/
import Rigidity.External.RiemannMap.UnivalentDerivative

/-! Holomorphic inverses of univalent maps. -/

noncomputable section

open Set Filter Topology Complex

namespace Rigidity.External.RiemannMap

variable {f : ℂ → ℂ} {U : Set ℂ}

/-- **Open mapping for univalent maps**: images of open subsets are open. -/
theorem isOpen_image_of_injOn (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hinj : InjOn f U) {V : Set ℂ} (hV : IsOpen V) (hVU : V ⊆ U) : IsOpen (f '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have hA : AnalyticAt ℂ f z := hf.analyticAt (hU.mem_nhds (hVU hz))
  rcases hA.eventually_constant_or_nhds_le_map_nhds with h | h
  · exact absurd h (not_eventually_eq_of_injOn hU hinj (hVU hz))
  · exact h (image_mem_map (hV.mem_nhds hz))

/-- A univalent map as an open partial homeomorphism with source `U` and target `f '' U`. -/
def univalentOPH (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) :
    OpenPartialHomeomorph ℂ ℂ :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv f U) hf.continuousOn
    (by
      intro W hW
      have hW' : IsOpen (Subtype.val '' W) := hU.isOpenMap_subtype_val W hW
      have : (U.restrict f) '' W = f '' (Subtype.val '' W) := by
        rw [Set.image_image]; rfl
      change IsOpen ((U.restrict f) '' W)
      rw [this]
      exact isOpen_image_of_injOn hU hf hinj hW' (Subtype.coe_image_subset U W))
    hU

@[simp] theorem univalentOPH_apply (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hinj : InjOn f U) (z : ℂ) : univalentOPH hU hf hinj z = f z := rfl

@[simp] theorem univalentOPH_source (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hinj : InjOn f U) : (univalentOPH hU hf hinj).source = U := rfl

@[simp] theorem univalentOPH_target (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hinj : InjOn f U) : (univalentOPH hU hf hinj).target = f '' U := rfl

/-- The inverse of a univalent map is holomorphic, with derivative `1 / f'(f⁻¹ w)`. -/
theorem hasDerivAt_univalentOPH_symm (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hinj : InjOn f U) {w : ℂ} (hw : w ∈ f '' U) :
    HasDerivAt (univalentOPH hU hf hinj).symm
      (deriv f ((univalentOPH hU hf hinj).symm w))⁻¹ w := by
  set e := univalentOPH hU hf hinj
  have hw' : w ∈ e.target := hw
  have hs : e.symm w ∈ U := e.map_target hw'
  exact e.hasDerivAt_symm hw' (deriv_ne_zero_of_injOn hU hf hinj hs)
    ((hf.differentiableAt (hU.mem_nhds hs)).hasDerivAt)

theorem differentiableOn_univalentOPH_symm (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hinj : InjOn f U) : DifferentiableOn ℂ (univalentOPH hU hf hinj).symm (f '' U) :=
  fun _ hw => (hasDerivAt_univalentOPH_symm hU hf hinj hw).differentiableAt.differentiableWithinAt

theorem univalentOPH_symm_apply_apply (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hinj : InjOn f U) {z : ℂ} (hz : z ∈ U) : (univalentOPH hU hf hinj).symm (f z) = z :=
  (univalentOPH hU hf hinj).left_inv hz

theorem univalentOPH_apply_symm_apply (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hinj : InjOn f U) {w : ℂ} (hw : w ∈ f '' U) : f ((univalentOPH hU hf hinj).symm w) = w :=
  (univalentOPH hU hf hinj).right_inv hw

end Rigidity.External.RiemannMap

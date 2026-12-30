/-
Authors: Pedro Tradacete
-/

import BanLat.Examples.Lp.Basic
import BanLat.PConvexity.Basic
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Lattice sums in real Lp spaces

The functional calculus on a finite family of functions agrees almost everywhere
with pointwise evaluation. In particular, real Lp spaces have p-convexity constant
at most one.
-/

open Filter NormedSpace PosHomFunction
open scoped ENNReal

noncomputable section

namespace MeasureTheory.Lp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {p q : ℝ≥0∞} {n : ℕ}

/-- The supremum of `|f|` on the unit sphere bounds `|f x|` by `‖f‖ * ‖x‖`
for every positively homogeneous continuous function `f`. -/
private lemma norm_apply_le (f : posHomFunctions n) (x : Fin n → ℝ) :
    ‖f x‖ ≤ ‖f‖ * ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hu : normalize x ∈ ellInfinityUnitSphere n :=
    mem_sphere_zero_iff_norm.mpr (norm_normalize_eq_one_iff.mpr hx)
  have h := abs_apply_le_norm f ⟨normalize x, hu⟩
  have he := map_smul_of_nonneg f ‖x‖ (norm_nonneg _) (normalize x)
  rw [norm_smul_normalize] at he
  rw [he, norm_smul_of_nonneg (norm_nonneg _), mul_comm ‖f‖, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

/-- Applying a continuous positively homogeneous function pointwise to a finite
family of real Lp functions gives another Lp function. -/
private lemma memLp_apply (x : Fin n → Lp ℝ p μ) (f : posHomFunctions n) :
    MemLp (fun a ↦ f (fun i ↦ x i a)) p μ := by
  have hx : MemLp (fun a i ↦ x i a) p μ := memLp_pi_iff.mpr fun i ↦ Lp.memLp (x i)
  exact hx.of_le_mul (f.1.continuous.comp_aestronglyMeasurable hx.aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ norm_apply_le f _)

/-- Evaluating positively homogeneous functions on a fixed family of Lp functions
defines a lattice homomorphism into Lp. -/
private def pointwise (x : Fin n → Lp ℝ p μ) : VecLatHom (posHomFunctions n) (Lp ℝ p μ) where
  toFun f := (memLp_apply x f).toLp _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl

variable [Fact (1 ≤ p)]

/-- The functional calculus on real Lp spaces is given by pointwise evaluation
almost everywhere. -/
theorem coeFn_functionalCalculus (x : Fin n → Lp ℝ p μ) (f : posHomFunctions n) :
    ⇑(functionalCalculus x f) =ᵐ[μ] fun a ↦ f (fun i ↦ x i a) := by
  have he : pointwise x = functionalCalculus x :=
    eq_functionalCalculus_of_map_coordinate x _ fun i ↦
      Lp.ext (memLp_apply x (coordinate i)).coeFn_toLp
  rw [← he]
  exact (memLp_apply x f).coeFn_toLp

/-- A lattice q-sum in Lp agrees almost everywhere with the pointwise ℓᑫ norm. -/
theorem coeFn_latticePSum (q : ℝ≥0∞) [Fact (1 ≤ q)] (x : Fin n → Lp ℝ p μ) :
    ⇑(latticePSum q x) =ᵐ[μ] fun a ↦ ‖WithLp.toLp q (fun i ↦ x i a)‖ :=
  coeFn_functionalCalculus x (pSumFunction q n)

/-- For finite `p`, the p-th power of the Lp norm of a lattice p-sum equals
the sum of the p-th powers of the individual Lp norms. -/
theorem norm_latticePSum_rpow (hp : p ≠ ∞) (x : Fin n → Lp ℝ p μ) :
    ‖latticePSum p x‖ ^ p.toReal = ∑ i, ‖x i‖ ^ p.toReal := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp' := ENNReal.toReal_pos hp₀ hp
  have he (f : Lp ℝ p μ) : ‖f‖ ^ p.toReal = ∫ a, ‖f a‖ ^ p.toReal ∂μ := by
    lift p to NNReal using hp
    exact norm_rpow_eq_integral_norm_rpow (ENNReal.coe_ne_zero.mp hp₀) f
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ ↦ (Lp.memLp (x i)).integrable_norm_rpow hp₀ hp)]
  apply integral_congr_ae
  filter_upwards [coeFn_latticePSum p x] with a ha
  rw [ha, norm_norm, PiLp.norm_eq_sum hp', one_div]
  exact Real.rpow_inv_rpow (by positivity) hp'.ne'

/-- For finite `p`, the Lp norm of a lattice p-sum equals the ℓᵖ norm of the
component norms. -/
theorem norm_latticePSum (hp : p ≠ ∞) (x : Fin n → Lp ℝ p μ) :
    ‖latticePSum p x‖ = ‖WithLp.toLp p (fun i ↦ ‖x i‖)‖ := by
  have hp₀ := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  simp only [PiLp.norm_eq_sum hp₀, Real.norm_eq_abs, abs_norm, one_div,
    ← norm_latticePSum_rpow hp x, Real.rpow_rpow_inv (norm_nonneg _) hp₀.ne']

/-- Real Lp spaces have p-convexity constant at most one for finite p. -/
theorem convexWith_id (hp : p ≠ ∞) : IsPConvexWith p 1 (Lp ℝ p μ) :=
  ⟨zero_le_one, fun _ x ↦ (norm_latticePSum hp x).trans_le (one_mul _).symm.le⟩

end MeasureTheory.Lp

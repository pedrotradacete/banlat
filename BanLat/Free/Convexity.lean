/-
Authors: Pedro Tradacete
-/

import BanLat.Free.Comparison
import BanLat.PConvexity.Factorization

/-!
# Convexity of free Banach lattices

A convexity estimate on the generators extends to the free lattice. For increasing
exponents, the same constant bounds the inverse of the canonical inclusion.
-/

open scoped ENNReal

noncomputable section

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : Type v} [NormedAddCommGroup X] [Lattice X]
  [IsOrderedAddMonoid X] [BanachLattice X]
variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {C : ℝ}

namespace FBLp

/-- Every contraction into a lattice of p-convexity constant at most one extends to
a contractive lattice homomorphism on `FBLp p E`. -/
private lemma exists_contractive_extension (hX : IsPConvexWith p 1 X)
    (T : E →L[ℝ] X) (hT : ‖T‖ ≤ 1) :
    ∃ L : FBLp p E →L[ℝ] X, IsVecLatHom L ∧ (∀ x, L (of p x) = T x) ∧ ‖L‖ ≤ 1 := by
  obtain ⟨L, hL, he, hn, _⟩ := universal_property p (show IsPConvex p X from ⟨1, hX⟩) T
  exact ⟨L, hL, he, hn.trans ((mul_le_mul hX.convexityConstant_le hT
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _))⟩

/-- A p-convex operator extends to a lattice homomorphism on the free p-convex
lattice with norm bounded by the same constant. -/
theorem exists_extension_of_convexWith {T : E →L[ℝ] X} (hT : ConvexWith p C T) :
    ∃ L : FBLp p E →L[ℝ] X, IsVecLatHom L ∧ (∀ x, L (of p x) = T x) ∧ ‖L‖ ≤ C := by
  obtain ⟨W, _, _, _, _, hW, A, B, hB, hA₁, hBC, hBA⟩ := hT.exists_factorization
  obtain ⟨M, hM, he, hn⟩ := exists_contractive_extension hW A hA₁
  refine ⟨B.comp M, ((VecLatHom.ofIsVecLatHom B hB).comp
    (VecLatHom.ofIsVecLatHom M hM)).isVecLatHom, fun x ↦ ?_, ?_⟩
  · exact (congrArg B (he x)).trans (DFunLike.congr_fun hBA x)
  exact (B.opNorm_comp_le M).trans ((mul_le_of_le_one_right (norm_nonneg _) hn).trans hBC)

/-- An operator is p-convex with constant `C` iff it extends to a lattice homomorphism
on `FBLp p E` of norm at most `C`. -/
theorem convexWith_iff_exists_extension (T : E →L[ℝ] X) :
    ConvexWith p C T ↔
      ∃ L : FBLp p E →L[ℝ] X, IsVecLatHom L ∧ (∀ x, L (of p x) = T x) ∧ ‖L‖ ≤ C := by
  refine ⟨exists_extension_of_convexWith, ?_⟩
  rintro ⟨L, hL, he, hn⟩
  have h := convexWith_comp_of_isVecLatHom (convexWith_id p)
    (of p).toContinuousLinearMap L hL
  rw [show L.comp (of p).toContinuousLinearMap = T from ContinuousLinearMap.ext he] at h
  exact h.mono ((mul_le_of_le_one_right (norm_nonneg _)
    (of p).norm_toContinuousLinearMap_le).trans hn)

/-- For `p ≤ q`, a q-convexity bound `C` on the generators makes the inclusion
from `FBLp p E` into `FBLp q E` a lattice isomorphism with inverse norm at most `C`. -/
private lemma exists_inclusion_equiv (hpq : p ≤ q)
    (h : ConvexWith q C (of p (E := E)).toContinuousLinearMap) :
    ∃ e : VecLatEquiv (FBLp p E) (FBLp q E), (∀ f, e f = inclusion hpq f) ∧
      ‖e.symm.toVecLatHom.toContinuousLinearMap‖ ≤ C := by
  obtain ⟨L, hL, he, hn⟩ := exists_extension_of_convexWith h
  let I := inclusion (E := E) hpq
  have hI : IsVecLatHom I := inclusion_isVecLatHom hpq
  have hleft : L.comp I = ContinuousLinearMap.id ℝ _ :=
    continuousLinearMap_ext p _ _ ((VecLatHom.ofIsVecLatHom L hL).comp
      (VecLatHom.ofIsVecLatHom I hI)).isVecLatHom VecLatHom.id.isVecLatHom
        (fun x ↦ (congrArg L (inclusion_of hpq x)).trans (he x))
  have hright : I.comp L = ContinuousLinearMap.id ℝ _ :=
    continuousLinearMap_ext q _ _ ((VecLatHom.ofIsVecLatHom I hI).comp
      (VecLatHom.ofIsVecLatHom L hL)).isVecLatHom VecLatHom.id.isVecLatHom
        (fun x ↦ (congrArg I (he x)).trans (inclusion_of hpq x))
  exact ⟨{ I.toLinearMap with
    invFun := L
    left_inv := DFunLike.congr_fun hleft
    right_inv := DFunLike.congr_fun hright
    map_sup' := hI.map_sup'
    map_inf' := hI.map_inf' }, fun _ ↦ rfl, hn⟩

/-- A lattice isomorphism from a free lattice to the free q-convex lattice bounds
its q-convexity constant by the distortion of the isomorphism. -/
private lemma convexWith_of_equiv (e : VecLatEquiv (FBLp p E) (FBLp q E))
    (he : ‖e.toVecLatHom.toContinuousLinearMap‖ *
      ‖e.symm.toVecLatHom.toContinuousLinearMap‖ ≤ C) :
    IsPConvexWith q C (FBLp p E) := by
  let A := e.toVecLatHom.toContinuousLinearMap
  let B := e.symm.toVecLatHom.toContinuousLinearMap
  have hid : B.comp A = ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.ext e.toLinearEquiv.left_inv
  have h := convexWith_comp_of_isVecLatHom (convexWith_id q)
    A B e.symm.toVecLatHom.isVecLatHom
  rw [hid, mul_comm] at h
  exact h.mono he

/-- For `p ≤ q`, the free p-convex lattice satisfies the q-convexity estimate with
constant `C` iff its canonical embedding of `E` does. -/
theorem convexWith_iff_of (hpq : p ≤ q) :
    IsPConvexWith q C (FBLp p E) ↔ ConvexWith q C (of p (E := E)).toContinuousLinearMap := by
  constructor
  · intro h
    refine ⟨h.1, fun n x ↦ ?_⟩
    simpa only [ContinuousLinearMap.id_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.norm_map] using h.2 n (fun i ↦ of p (x i))
  intro h
  obtain ⟨e, he, hn⟩ := exists_inclusion_equiv hpq h
  have hI : e.toVecLatHom.toContinuousLinearMap = inclusion hpq :=
    ContinuousLinearMap.ext he
  exact convexWith_of_equiv e ((mul_le_of_le_one_left (norm_nonneg _)
    ((congrArg norm hI).trans_le (norm_inclusion_le hpq))).trans hn)

/-- For `p ≤ q`, the free p-convex lattice has q-convexity constant at most `C` iff
the canonical inclusion into `FBLp q E` is invertible with inverse norm at most `C`. -/
theorem convexWith_iff_inclusion_equiv (hpq : p ≤ q) :
    IsPConvexWith q C (FBLp p E) ↔
      ∃ e : VecLatEquiv (FBLp p E) (FBLp q E), (∀ f, e f = inclusion hpq f) ∧
        ‖e.symm.toVecLatHom.toContinuousLinearMap‖ ≤ C := by
  rw [convexWith_iff_of hpq]
  refine ⟨exists_inclusion_equiv hpq, ?_⟩
  rintro ⟨e, he, hn⟩
  refine (convexWith_iff_exists_extension _).mpr
    ⟨_, e.symm.toVecLatHom.isVecLatHom, fun x ↦ ?_, hn⟩
  rw [← inclusion_of hpq x, ← he]
  exact e.toLinearEquiv.left_inv _

/-- For `p ≤ q`, the free p-convex lattice has q-convexity constant at most `C` iff it is
lattice isomorphic to `FBLp q E` with distortion `‖e‖ * ‖e⁻¹‖` at most `C`. -/
theorem convexWith_iff_exists_equiv (hpq : p ≤ q) :
    IsPConvexWith q C (FBLp p E) ↔
      ∃ e : VecLatEquiv (FBLp p E) (FBLp q E),
        ‖e.toVecLatHom.toContinuousLinearMap‖ *
          ‖e.symm.toVecLatHom.toContinuousLinearMap‖ ≤ C := by
  refine ⟨fun h ↦ ?_, fun ⟨e, he⟩ ↦ convexWith_of_equiv e he⟩
  obtain ⟨e, he, hn⟩ := (convexWith_iff_inclusion_equiv hpq).mp h
  have hI : e.toVecLatHom.toContinuousLinearMap = inclusion hpq :=
    ContinuousLinearMap.ext he
  exact ⟨e, (mul_le_of_le_one_left (norm_nonneg _)
    ((congrArg norm hI).trans_le (norm_inclusion_le hpq))).trans hn⟩

/-- For `p ≤ q`, a q-convexity bound on `FBLp p E` also holds for every contraction
from `E` into a Banach lattice of p-convexity constant at most one. -/
theorem convexWith_of_contraction (hpq : p ≤ q) (h : IsPConvexWith q C (FBLp p E))
    (hX : IsPConvexWith p 1 X) (T : E →L[ℝ] X) (hT : ‖T‖ ≤ 1) : ConvexWith q C T := by
  obtain ⟨L, hL, he, hn⟩ := exists_contractive_extension hX T hT
  refine ⟨h.1, fun n x ↦ ?_⟩
  have hx : ‖latticePSum q (fun i ↦ of p (x i))‖ ≤ C * ‖WithLp.toLp q (fun i ↦ ‖x i‖)‖ :=
    ((convexWith_iff_of hpq).mp h).2 n x
  have heq : L (latticePSum q (fun i ↦ of p (x i))) = latticePSum q (fun i ↦ T (x i)) :=
    (latticePSum_map q (VecLatHom.ofIsVecLatHom L hL) _).trans
      (congrArg (latticePSum q) (funext fun i ↦ he (x i)))
  rw [← heq]
  exact (L.le_of_opNorm_le hn _).trans ((one_mul _).trans_le hx)

/-- For `p ≤ q`, a q-convexity bound `C` on `FBLp p E` holds iff every contraction from `E`
into a lattice of p-convexity constant at most one factors through a lattice of q-convexity
constant at most one by a contraction followed by a lattice homomorphism of norm at most `C`. -/
theorem convexWith_iff_forall_factorization (hpq : p ≤ q) :
    IsPConvexWith q C (FBLp p E) ↔
      ∀ (Y : Type u) [NormedAddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
        [BanachLattice Y], IsPConvexWith p 1 Y → ∀ T : E →L[ℝ] Y, ‖T‖ ≤ 1 →
          ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : Lattice W)
            (_ : IsOrderedAddMonoid W) (_ : BanachLattice W),
            IsPConvexWith q 1 W ∧ ∃ (A : E →L[ℝ] W) (B : W →L[ℝ] Y),
              IsVecLatHom B ∧ ‖A‖ ≤ 1 ∧ ‖B‖ ≤ C ∧ B.comp A = T := by
  simp_rw [← convexWith_iff_exists_factorization]
  exact ⟨fun h _ _ _ _ _ ↦ convexWith_of_contraction hpq h,
    fun h ↦ (convexWith_iff_of hpq).mpr
      (h (FBLp p E) (convexWith_id p) _ (of p).norm_toContinuousLinearMap_le)⟩

end FBLp

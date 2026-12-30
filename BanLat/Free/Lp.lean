/-
Authors: Pedro Tradacete
-/

import BanLat.Examples.Ellp.Basic
import BanLat.Examples.Lp.Multiplier
import BanLat.Free.Convexity

/-!
# Testing convexity on operators into Lp

Testing all contractions into real Lp spaces characterizes the q-convexity of the
free p-convex lattice. Finite counting measures suffice for the reverse implication.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

universe u v

namespace FBLp

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {C : ℝ} {m n : ℕ}

variable {ι : Type v} [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

/-- For finite `p`, the Lp norm on a finite counting space is the ℓᵖ norm of the
values in any enumeration. -/
private lemma norm_count (hp : p ≠ ∞) (e : Fin m ≃ ι)
    (f : Lp ℝ p (Measure.count : Measure ι)) :
    ‖f‖ = ‖WithLp.toLp p (fun i ↦ f (e i))‖ := by
  have hp₀ := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  let := Fintype.ofEquiv _ e
  let : Fact (0 < p) := ⟨hp₀⟩
  have hp' := ENNReal.toReal_pos hp₀.ne' hp
  rw [← Lp.norm_lpCountLinearEquiv f, lp.norm_eq_tsum_rpow hp', tsum_fintype,
    PiLp.norm_eq_sum hp', ← e.sum_comp]
  rfl

/-- An admissible dual family is realized by a contraction into an Lp space over
a finite counting measure. -/
private lemma exists_count_contraction (hp : p ≠ ∞) (e : Fin m ≃ ι)
    (φ : Fin m → StrongDual ℝ E) (hφ : NormAdmissible p φ) :
    ∃ T : E →L[ℝ] Lp ℝ p (Measure.count : Measure ι), ‖T‖ ≤ 1 ∧
      ∀ x i, T x (e i) = φ i x := by
  let : Finite ι := Finite.of_equiv _ e
  let : Fact (0 < p) := ⟨zero_lt_one.trans_le (Fact.out : 1 ≤ p)⟩
  have hm (x : E) : MemLp (fun a ↦ φ (e.symm a) x) p (Measure.count : Measure ι) :=
    (memLp_count_iff_memℓp _).mpr (Memℓp.all _)
  let S : E →ₗ[ℝ] Lp ℝ p (Measure.count : Measure ι) :=
    { toFun := fun x ↦ (hm x).toLp _
      map_add' := fun x y ↦ by
        simp only [map_add, ← MemLp.toLp_add, Pi.add_def]
      map_smul' := fun c x ↦ by
        simp only [map_smul, RingHom.id_apply, ← MemLp.toLp_const_smul, Pi.smul_def] }
  have he (x : E) (i : Fin m) : S x (e i) = φ i x := by
    exact (Measure.ae_count_iff.mp (hm x).coeFn_toLp (e i)).trans
      (congrArg (fun j ↦ φ j x) (e.symm_apply_apply i))
  have hb (x : E) : ‖S x‖ ≤ 1 * ‖x‖ := by
    rw [norm_count hp e, one_mul]
    simpa only [he] using normAdmissible_eval_le_norm p φ hφ x
  exact ⟨S.mkContinuous 1 hb, S.mkContinuous_norm_le zero_le_one hb, he⟩

/-- For `p < ∞` and `p ≤ q`, the free p-convex lattice has q-convexity constant at
most `C` iff every contraction from `E` into a real Lp space is q-convex with constant `C`. -/
theorem convexWith_iff_forall_lp (hp : p ≠ ∞) (hpq : p ≤ q) :
    IsPConvexWith q C (FBLp p E) ↔
      ∀ (α : Type v) [MeasurableSpace α] (μ : Measure α) (T : E →L[ℝ] Lp ℝ p μ),
        ‖T‖ ≤ 1 → ConvexWith q C T := by
  refine ⟨fun h _ _ _ ↦ convexWith_of_contraction hpq h (Lp.convexWith_id hp), fun h ↦ ?_⟩
  have hC := (h (ULift.{v} Unit) Measure.count 0 (by simp)).1
  refine (convexWith_iff_of hpq).mpr ⟨hC, fun n x ↦ ?_⟩
  change ‖latticePSum q (fun i ↦ of p (x i))‖ ≤ _
  refine norm_le_of_admissible hp _ (mul_nonneg hC (norm_nonneg _)) fun m φ hφ ↦ ?_
  let e : Fin m ≃ ULift.{v} (Fin m) := Equiv.ulift.symm
  obtain ⟨T, hT, he⟩ := exists_count_contraction hp e φ hφ
  have hb := (h _ Measure.count T hT).2 n x
  have ha := Measure.ae_count_iff.mp (Lp.coeFn_latticePSum q (fun i ↦ T (x i)))
  rw [norm_count hp e] at hb
  simp only [ha, he] at hb
  simp only [latticePSum_apply]
  exact hb

/-- For `p < ∞` and `p ≤ q`, a q-convexity bound `C` on `FBLp p E` holds iff every
contraction from `E` into real Lp factors through a lattice of q-convexity constant at most
one by a contraction followed by a lattice homomorphism of norm at most `C`. -/
theorem convexWith_iff_forall_lp_factorization (hp : p ≠ ∞) (hpq : p ≤ q) :
    IsPConvexWith q C (FBLp p E) ↔
      ∀ (α : Type v) [MeasurableSpace α] (μ : Measure α) (T : E →L[ℝ] Lp ℝ p μ), ‖T‖ ≤ 1 →
        ∃ (W : Type v) (_ : NormedAddCommGroup W) (_ : Lattice W)
          (_ : IsOrderedAddMonoid W) (_ : BanachLattice W),
          IsPConvexWith q 1 W ∧ ∃ (R : E →L[ℝ] W) (S : W →L[ℝ] Lp ℝ p μ),
            IsVecLatHom S ∧ ‖R‖ ≤ 1 ∧ ‖S‖ ≤ C ∧ S.comp R = T := by
  simpa only [← convexWith_iff_exists_factorization] using
    (convexWith_iff_forall_lp.{u, v} (E := E) (C := C) hp hpq)

/-- For `p < q < ∞`, a q-convexity bound `C` on `FBLp p E` holds iff every contraction
from `E` into real Lp factors through Lq on the same measure space by a contraction
followed by a nonnegative multiplier of norm at most `C`. -/
theorem convexWith_iff_forall_lp_multiplier (hpq : p < q) (hq : q ≠ ∞) :
    IsPConvexWith q C (FBLp p E) ↔
      ∀ (α : Type v) [MeasurableSpace α] (μ : Measure α) (T : E →L[ℝ] Lp ℝ p μ), ‖T‖ ≤ 1 →
        ∃ (R : E →L[ℝ] Lp ℝ q μ) (B : Lp ℝ q μ →L[ℝ] Lp ℝ p μ) (w : α → ℝ),
          ‖R‖ ≤ 1 ∧ ‖B‖ ≤ C ∧ B.comp R = T ∧ Measurable w ∧ (∀ᵐ a ∂μ, 0 ≤ w a) ∧
            ∀ f, ⇑(B f) =ᵐ[μ] fun a ↦ w a * f a := by
  simpa only [← Lp.convexWith_iff_exists_multiplier hpq hq] using
    (convexWith_iff_forall_lp.{u, v} (E := E) (C := C) (hpq.trans_le le_top).ne hpq.le)

end FBLp

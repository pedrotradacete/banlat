/-
Authors: Pedro Tradacete
-/

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.Dual

/-!
# Absolutely summing operators

An absolutely `(q,p)`-summing operator sends finite families in the weak ℓᵖ unit ball
to families whose norms have uniformly bounded ℓᑫ norm. The least such bound is
the summing norm. Both exponents may be infinite.
-/

open scoped ENNReal

noncomputable section

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (q p : ℝ≥0∞)

/-- An operator satisfies the `(q,p)`-summing inequality with constant `C ≥ 0` if
every finite family of weak ℓᵖ norm at most one has image of ℓᑫ norm at most `C`. -/
def SummingWith (C : ℝ) (T : E →L[ℝ] F) : Prop :=
  0 ≤ C ∧ ∀ (n : ℕ) (x : Fin n → E),
    (∀ φ : StrongDual ℝ E, ‖φ‖ ≤ 1 → ‖WithLp.toLp p (fun i ↦ φ (x i))‖ ≤ 1) →
      ‖WithLp.toLp q (fun i ↦ ‖T (x i)‖)‖ ≤ C

/-- An operator is absolutely `(q,p)`-summing if one constant bounds its summing
inequality for every finite family, independently of the length. -/
def IsAbsolutelySumming (T : E →L[ℝ] F) : Prop :=
  ∃ C, SummingWith q p C T

/-- The `(q,p)`-summing norm is the infimum of the admissible constants.
For an absolutely summing operator it is the least such constant. -/
def summingNorm (T : E →L[ℝ] F) : ℝ :=
  sInf {C | SummingWith q p C T}

variable {q p} {C D : ℝ} {T : E →L[ℝ] F}

/-- Every larger constant also bounds the summing inequality. -/
theorem SummingWith.mono (h : SummingWith q p C T) (hCD : C ≤ D) :
    SummingWith q p D T :=
  ⟨h.1.trans hCD, fun n x hx ↦ (h.2 n x hx).trans hCD⟩

/-- The summing norm is bounded by every admissible constant. -/
theorem SummingWith.summingNorm_le (h : SummingWith q p C T) :
    summingNorm q p T ≤ C :=
  csInf_le ⟨0, fun _ hD ↦ hD.1⟩ h

/-- Limits of admissible `(q,p)`-summing constants are again admissible. -/
private lemma isClosed_summingWith :
    IsClosed {C | SummingWith q p C T} := by
  simp only [SummingWith, Set.ofPred_and, Set.ofPred_forall]
  exact isClosed_Ici.inter (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_Ici)

/-- An absolutely summing operator satisfies the summing inequality at its optimal constant. -/
theorem IsAbsolutelySumming.summingNorm_spec (h : IsAbsolutelySumming q p T) :
    SummingWith q p (summingNorm q p T) T :=
  isClosed_summingWith.csInf_mem h ⟨0, fun _ hD ↦ hD.1⟩

/-- Testing on one vector shows that every summing constant bounds the operator norm. -/
theorem SummingWith.norm_le [Fact (1 ≤ q)] [Fact (1 ≤ p)] (h : SummingWith q p C T) :
    ‖T‖ ≤ C := by
  refine opNorm_le_of_unit_norm h.1 fun x hx ↦ ?_
  have hφ (φ : StrongDual ℝ E) (hφ : ‖φ‖ ≤ 1) :
      ‖WithLp.toLp p (Function.const (Fin 1) (φ x))‖ ≤ 1 := by
    simpa [PiLp.norm_toLp_const', hx] using φ.le_of_opNorm_le hφ x
  simpa [PiLp.norm_toLp_const'] using
    (show ‖WithLp.toLp q (Function.const (Fin 1) ‖T x‖)‖ ≤ C from h.2 1 (fun _ ↦ x) hφ)

end ContinuousLinearMap

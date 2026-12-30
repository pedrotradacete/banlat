/-
Authors: Pedro Tradacete
-/

import BanLat.DisjointEstimates.Basic
import BanLat.Free.FBL
import BanLat.Operators.Summing
import BanLat.Preliminaries.PiLpDualPairing
import Mathlib.Analysis.Normed.Module.DoubleDual

/-!
# Upper estimates of free Banach lattices

For conjugate exponents `p` and `q`, the upper p-estimate of the free Banach lattice
is equivalent, with the same constant, to the `(q,1)`-summing inequality for the
identity on the dual of the generating space.
-/

open scoped ENNReal
open ContinuousLinearMap

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ} {n m : ℕ}

namespace FBL

/-- A weak ℓ¹ test on the predual also controls evaluation by every bidual unit vector. -/
private lemma bidual_test {φ : Fin n → StrongDual ℝ E} (hφ : FBLp.NormAdmissible 1 φ)
    (z : StrongDual ℝ (StrongDual ℝ E)) (hz : ‖z‖ ≤ 1) :
    ‖WithLp.toLp 1 (fun i ↦ z (φ i))‖ ≤ 1 := by
  obtain ⟨b, hb, he⟩ := PiLp.exists_norming (p := 1) (q := ∞) (fun i ↦ z (φ i))
  have hnorm : ‖∑ i, b i • φ i‖ ≤ 1 := by
    refine opNorm_le_of_unit_norm zero_le_one fun x hx ↦ ?_
    rw [sum_apply]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦
      (norm_smul_le (b i) (φ i x)).trans (mul_le_of_le_one_left (norm_nonneg _)
        ((PiLp.norm_apply_le (WithLp.toLp ∞ b) i).trans hb))).trans ?_)
    simpa only [PiLp.norm_eq_of_L1, PiLp.toLp_apply] using hφ x hx.le
  have h := (le_abs_self (z (∑ i, b i • φ i))).trans
    ((z.le_of_opNorm_le hz _).trans ((one_mul _).trans_le hnorm))
  simpa only [← he, map_sum, map_smul, smul_eq_mul, mul_comm] using h

/-- A signed sum of a finite dual family realizes its weak ℓ¹ norm. -/
private lemma exists_signed_sum (φ : Fin n → StrongDual ℝ E) :
    ∃ ψ : StrongDual ℝ E, (∀ x, ‖ψ x‖ ≤ ∑ i, ‖φ i x‖) ∧
      ∀ x : E, ‖x‖ ≤ 1 → ∑ i, ‖φ i x‖ ≤ ‖ψ‖ := by
  let L (s : Fin n → Bool) := ∑ i, if s i then φ i else -φ i
  obtain ⟨s, _, hs⟩ := Finset.exists_max_image Finset.univ (fun s ↦ ‖L s‖)
    Finset.univ_nonempty
  refine ⟨L s, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [L, sum_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    split <;> simp
  · let t (i : Fin n) := decide (0 ≤ φ i x)
    have h : L t x = ∑ i, ‖φ i x‖ := by
      simp only [L, sum_apply, t, decide_eq_true_eq, Real.norm_eq_abs]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split <;> simp_all only [neg_apply, abs_of_nonneg, abs_of_neg, not_le]
    rw [← h]
    exact (le_abs_self _).trans ((L t).unit_le_opNorm x hx |>.trans (hs _ (Finset.mem_univ _)))

/-- If the dual family has weak ℓ¹ norm at most `D`, the sum of the absolute values
of `f` on that family is at most `D * ‖f‖`. -/
private lemma eval_sum_le (f : FBL E) (φ : Fin n → StrongDual ℝ E) {D : ℝ} (hD : 0 ≤ D)
    (hφ : ∀ x : E, ‖x‖ ≤ 1 → ∑ i, ‖φ i x‖ ≤ D) :
    ∑ i, ‖f (φ i)‖ ≤ D * ‖f‖ := by
  refine le_of_tendsto_of_tendsto (f := fun _ : ℝ ↦ ∑ i, ‖f (φ i)‖)
    (g := fun r ↦ r * ‖f‖) (b := nhdsWithin D (Set.Ioi D)) tendsto_const_nhds
    (continuousWithinAt_id.mul continuousWithinAt_const) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hDr : D < r := hr
  have htest (x : E) (hx : ‖x‖ ≤ 1) : ‖WithLp.toLp 1 (fun i ↦ φ i x)‖ ≤ r := by
    simpa only [PiLp.norm_eq_of_L1, PiLp.toLp_apply] using (hφ x hx).trans hDr.le
  simpa only [PiLp.norm_eq_of_L1, PiLp.toLp_apply] using
    FBLp.freeNorm_scaled_family_le 1 f φ (hD.trans_lt hDr) htest

/-- The absolute evaluations of `f` sum to at most `‖f‖ * ‖ψ‖` for a functional `ψ`
whose absolute value is bounded pointwise by the sum of `|φ k|` where `f (φ k) ≠ 0`. -/
private lemma eval_block (f : FBL E) (φ : Fin m → StrongDual ℝ E) :
    ∃ ψ : StrongDual ℝ E, (∑ k, ‖f (φ k)‖) ≤ ‖f‖ * ‖ψ‖ ∧
      ∀ x, ‖ψ x‖ ≤ ∑ k, if f (φ k) = 0 then 0 else ‖φ k x‖ := by
  let θ (k : Fin m) : StrongDual ℝ E := if f (φ k) = 0 then 0 else φ k
  obtain ⟨ψ, hψ, hθ⟩ := exists_signed_sum θ
  refine ⟨ψ, ?_, fun x ↦ ?_⟩
  · rw [mul_comm]
    refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_) (eval_sum_le f θ (norm_nonneg ψ) hθ)
    by_cases h : f (φ k) = 0 <;> simp [θ, h]
  · refine (hψ x).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    by_cases h : f (φ k) = 0 <;> simp [θ, h]

/-- At a fixed functional `φ`, at most one member of a disjoint family is nonzero,
so the sum counts `‖φ x‖` at most once. -/
private lemma disjoint_column_le {f : Fin n → FBL E}
    (hd : Pairwise fun i j ↦ IsVLDisjoint (f i) (f j)) (φ : StrongDual ℝ E) (x : E) :
    (∑ i, if f i φ = 0 then 0 else ‖φ x‖) ≤ ‖φ x‖ := by
  by_cases h : ∀ i, f i φ = 0
  · simp [h]
  push Not at h
  obtain ⟨i, hi⟩ := h
  rw [Finset.sum_eq_single i]
  · simp [hi]
  · intro j _ hji
    have h := congrArg (FBLp.evalVecLatHom 1 φ) (hd hji : |f j| ⊓ |f i| = 0)
    rw [map_inf, VecLatHom.map_abs, VecLatHom.map_abs, map_zero] at h
    have hj : f j φ = 0 := by
      by_contra hne
      exact (lt_min (abs_pos.mpr hne) (abs_pos.mpr hi)).ne h.symm
    simp [hj]
  · simp

variable [p.HolderConjugate q]

/-- If the dual identity is `(q,1)`-summing with constant `C`, each admissible test
of a disjoint sum is bounded by `C` times the ℓᵖ norm of the summands' norms. -/
private lemma disjoint_eval_le
    (hs : SummingWith q 1 C (ContinuousLinearMap.id ℝ (StrongDual ℝ E)))
    (f : Fin n → FBL E) (hd : Pairwise fun i j ↦ IsVLDisjoint (f i) (f j))
    (φ : Fin m → StrongDual ℝ E) (hφ : FBLp.NormAdmissible 1 φ) :
    ‖WithLp.toLp 1 (fun k ↦ (∑ i, f i : FBL E) (φ k))‖ ≤
      C * ‖WithLp.toLp p (fun i ↦ ‖f i‖)‖ := by
  choose ψ hb hψ using fun i ↦ eval_block (f i) φ
  have hadm : FBLp.NormAdmissible 1 ψ := by
    intro x hx
    simp only [PiLp.norm_eq_of_L1]
    refine (Finset.sum_le_sum fun i _ ↦ hψ i x).trans ?_
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun k _ ↦ disjoint_column_le hd (φ k) x).trans
      (by simpa [PiLp.norm_eq_of_L1] using hφ x hx)
  have hq : ‖WithLp.toLp q (fun i ↦ ‖ψ i‖)‖ ≤ C := hs.2 n ψ (bidual_test hadm)
  rw [PiLp.norm_eq_of_L1, mul_comm]
  refine le_trans (b := ∑ k, ∑ i, ‖f i (φ k)‖) (Finset.sum_le_sum fun k _ ↦ ?_) ?_
  · exact (congrArg norm (map_sum (FBLp.evalVecLatHom 1 (φ k)) f Finset.univ)).trans_le
      (norm_sum_le _ _)
  · rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun i _ ↦ hb i).trans
      ((PiLp.sum_mul_le_norm_mul (p := p) (q := q) _ _).trans
        (mul_le_mul_of_nonneg_left hq (norm_nonneg _)))

/-- The `(q,1)`-summing inequality for the dual identity gives the upper p-estimate
on the free Banach lattice with the same constant for conjugate `p` and `q`. -/
private lemma upper_of_summing
    (hs : SummingWith q 1 C (ContinuousLinearMap.id ℝ (StrongDual ℝ E))) :
    UpperEstimateWith p C (FBL E) :=
  ⟨hs.1, fun _ f hd ↦ FBLp.norm_le_of_admissible ENNReal.one_ne_top _
    (mul_nonneg hs.1 (norm_nonneg _)) (fun _ ↦ disjoint_eval_le hs f hd)⟩

/-- On a finite test set, `w` dominates `f` where `f > g`, and `-w` dominates `g`
where `f ≤ g`. -/
private lemma separate_tests (φ : Fin m → StrongDual ℝ E) (f g : FBL E) :
    ∃ w : FBL E, ∀ k, (g (φ k) < f (φ k) → f (φ k) ≤ w (φ k)) ∧
      (f (φ k) ≤ g (φ k) → g (φ k) ≤ -(w (φ k))) := by
  obtain ⟨a, ha⟩ := (Set.finite_range fun k ↦
    (f (φ k) + g (φ k)) / (f (φ k) - g (φ k))).bddAbove
  let b := max a 0
  refine ⟨b • (f - g) - g, fun k ↦ ?_⟩
  have hb : 0 ≤ b := le_max_right _ _
  change (g (φ k) < f (φ k) → f (φ k) ≤ b * (f (φ k) - g (φ k)) - g (φ k)) ∧
    (f (φ k) ≤ g (φ k) → g (φ k) ≤ -(b * (f (φ k) - g (φ k)) - g (φ k)))
  refine ⟨fun h ↦ le_sub_iff_add_le.mpr ((div_le_iff₀ (sub_pos.mpr h)).mp
    ((ha (Set.mem_range_self k)).trans (le_max_left _ _))), fun h ↦ ?_⟩
  linarith [mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr h)]

/-- Nonnegative elements dominated respectively by the positive and negative parts
of the same element are disjoint. -/
private lemma disjoint_of_opposite_bounds {u v w : FBL E} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huw : u ≤ w⁺) (hvw : v ≤ (-w)⁺) : IsVLDisjoint u v := by
  rw [posPart_neg] at hvw
  exact isVLDisjoint_of_inf_eq_zero (le_antisymm
    ((inf_le_inf huw hvw).trans_eq (posPart_inf_negPart_eq_zero w)) (le_inf hu hv))

/-- The signed comparison for indices `i` and `j`, with opposite signs in the two
orders of each distinct pair. -/
private def cut (w : Fin n → Fin n → FBL E) (i j : Fin n) : FBL E :=
  if i < j then w i j else -w j i

/-- The truncation of `f i` by the positive part of the infimum of its signed
comparisons with all indices. -/
private def piece (f : Fin n → FBL E) (w : Fin n → Fin n → FBL E) (i : Fin n) : FBL E :=
  f i ⊓ (Finset.univ.inf' ⟨i, Finset.mem_univ _⟩ (cut w i))⁺

/-- Truncation preserves nonnegativity of the family. -/
private lemma piece_nonneg {f : Fin n → FBL E} (hf : ∀ i, 0 ≤ f i)
    (w : Fin n → Fin n → FBL E) (i : Fin n) : 0 ≤ piece f w i :=
  le_inf (hf i) (posPart_nonneg _)

/-- Each truncated element lies below the positive part of every comparison at its index. -/
private lemma piece_le (f : Fin n → FBL E) (w : Fin n → Fin n → FBL E)
    (i j : Fin n) : piece f w i ≤ (cut w i j)⁺ :=
  inf_le_right.trans (posPart_mono (Finset.inf'_le _ (Finset.mem_univ j)))

/-- The opposite signs in each comparison make the truncations of a nonnegative
family pairwise disjoint. -/
private lemma disjoint_piece {f : Fin n → FBL E} (hf : ∀ i, 0 ≤ f i)
    (w : Fin n → Fin n → FBL E) : Pairwise fun i j ↦ IsVLDisjoint (piece f w i) (piece f w j) := by
  intro i j hij
  refine disjoint_of_opposite_bounds (piece_nonneg hf w i) (piece_nonneg hf w j)
    (piece_le f w i j) ((piece_le f w j i).trans_eq ?_)
  rcases hij.lt_or_gt with h | h <;> simp [cut, h, h.not_gt]

/-- At each test point the sum of the truncated elements dominates every original
value, since the last maximizing index retains its full value. -/
private lemma le_piece_sum {f : Fin n → FBL E} (hf : ∀ i, 0 ≤ f i)
    {w : Fin n → Fin n → FBL E} (φ : StrongDual ℝ E)
    (hw : ∀ i j, (f j φ < f i φ → f i φ ≤ w i j φ) ∧
      (f i φ ≤ f j φ → f j φ ≤ -(w i j φ))) (k : Fin n) :
    f k φ ≤ (∑ i, piece f w i : FBL E) φ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j ↦ toLex (f j φ, j))
    ⟨k, Finset.mem_univ _⟩
  have hmax (j : Fin n) : f j φ ≤ f i φ ∧ (f j φ = f i φ → j ≤ i) :=
    Prod.Lex.toLex_le_toLex'.mp (hi j (Finset.mem_univ _))
  have hcut (j : Fin n) : f i φ ≤ cut w i j φ := by
    by_cases hij : i < j
    · rw [cut, ite_eq_left hij]
      exact (hw i j).1 ((hmax j).1.lt_of_ne (fun h ↦ hij.not_ge ((hmax j).2 h)))
    · rw [cut, ite_eq_right hij]
      exact (hw j i).2 (hmax j).1
  let L := FBLp.evalVecLatHom 1 φ
  refine (hmax k).1.trans (le_trans (b := L (piece f w i)) ?_
    (L.monotone (Finset.single_le_sum (fun j _ ↦ piece_nonneg hf w j) (Finset.mem_univ i))))
  erw [piece, map_inf, posPart_def, map_sup,
    Finset.apply_inf'_eq_inf'_comp _ L (map_inf L)]
  exact le_inf le_rfl (le_sup_of_le_left (Finset.le_inf' _ _ fun j _ ↦ hcut j))

/-- The upper p-estimate with constant `C` bounds the diagonal pairing with any
weak ℓ¹ unit ball family by `C` times the ℓᵖ norm of the vector norms. -/
private lemma pairing_le_of_upper (hu : UpperEstimateWith p C (FBL E))
    (φ : Fin n → StrongDual ℝ E) (hφ : FBLp.NormAdmissible 1 φ) (x : Fin n → E) :
    ∑ i, φ i (x i) ≤ C * ‖WithLp.toLp p (fun i ↦ ‖x i‖)‖ := by
  let f (i : Fin n) := |of (x i)|
  have hf (i) : 0 ≤ f i := abs_nonneg _
  choose w hw using fun i j ↦ separate_tests φ (f i) (f j)
  let g := piece f w
  have hnorm (i) : ‖g i‖ ≤ ‖x i‖ := by
    refine le_trans (b := ‖f i‖) (norm_le_norm_of_abs_le_abs ?_) ?_
    · rw [abs_of_nonneg (piece_nonneg hf w i), abs_of_nonneg (hf i)]
      exact inf_le_left
    · exact (norm_abs_eq_norm _).trans_le (norm_of _).le
  have h := FBLp.norm_eval_le 1 (∑ i, g i) φ hφ
  rw [PiLp.norm_eq_of_L1] at h
  refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_)
    (h.trans ((hu.2 n g (disjoint_piece hf w)).trans
      (mul_le_mul_of_nonneg_left ?_ hu.1)))
  · exact (le_abs_self _).trans ((le_piece_sum hf (φ i) (fun j k ↦ hw j k i) i).trans
      (le_abs_self _))
  · exact norm_le_norm_of_abs_le_abs fun i ↦
      (abs_norm (g i)).trans_le ((hnorm i).trans_eq (abs_norm (x i)).symm)

/-- For conjugate exponents, the upper p-estimate on the free Banach lattice and the
`(q,1)`-summing inequality on the dual identity have exactly the same constants. -/
theorem upperEstimateWith_iff_summingWith_dual_id :
    UpperEstimateWith p C (FBL E) ↔
      SummingWith q 1 C (ContinuousLinearMap.id ℝ (StrongDual ℝ E)) := by
  constructor
  · refine fun hu ↦ ⟨hu.1, fun n φ hφ ↦ ?_⟩
    exact PiLp.norm_dual_family_le_of_sum_apply_le (p := p) φ hu.1
      (pairing_le_of_upper hu φ fun x hx ↦ hφ (NormedSpace.inclusionInDoubleDual ℝ E x)
        ((NormedSpace.double_dual_bound ℝ E x).trans hx))
  · exact upper_of_summing

/-- The free Banach lattice has an upper p-estimate exactly when the identity on the
dual is absolutely `(q,1)`-summing, with `p` and `q` conjugate. -/
theorem hasUpperEstimate_iff_isAbsolutelySumming_dual_id :
    HasUpperEstimate p (FBL E) ↔
      IsAbsolutelySumming q 1 (ContinuousLinearMap.id ℝ (StrongDual ℝ E)) :=
  exists_congr fun _ ↦ upperEstimateWith_iff_summingWith_dual_id

/-- The summing norm of the dual identity is the least upper p-estimate constant
of the free Banach lattice. -/
theorem isLeast_upperEstimateWith
    (h : IsAbsolutelySumming q 1 (ContinuousLinearMap.id ℝ (StrongDual ℝ E))) :
    IsLeast {C | UpperEstimateWith p C (FBL E)}
      (summingNorm q 1 (ContinuousLinearMap.id ℝ (StrongDual ℝ E))) :=
  ⟨upperEstimateWith_iff_summingWith_dual_id.mpr h.summingNorm_spec,
    fun _ hC ↦ (upperEstimateWith_iff_summingWith_dual_id.mp hC).summingNorm_le⟩

end FBL

/-
Authors: Pedro Tradacete
-/

import BanLat.Free.Convexity
import BanLat.PConvexity.Monotonicity
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Extrapolation of convexity for free Banach lattices

The proof compares weighted moments on finite families. Splitting at a threshold
gives a bound by the first moment plus a small multiple of a higher moment.
-/

open scoped ENNReal

noncomputable section

namespace FBLp

section Moments

variable {p s L : ℝ}

/-- For `1 ≤ p < s`, the threshold `L` gives a linear bound for `a ^ p` below `L`
and a bound in terms of `a ^ s` above `L`. -/
private lemma rpow_split (hp : 1 ≤ p) (hps : p < s) (hL : 0 < L)
    {a : ℝ} (ha : 0 ≤ a) :
    a ^ p ≤ L ^ (p - 1) * a + a ^ s / L ^ (s - p) := by
  rcases le_total a L with h | h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact (show a ^ p = a ^ (p - 1) * a by
      simpa using Real.rpow_add_of_nonneg ha (sub_nonneg.mpr hp) zero_le_one).trans_le
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha h (sub_nonneg.mpr hp)) ha)
  refine le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀ (by positivity)).mpr ?_)
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL.le h (sub_nonneg.mpr hps.le))
    (Real.rpow_nonneg ha p)).trans_eq (by rw [← Real.rpow_add (hL.trans_le h), add_sub_cancel])

/-- The weighted p-th moment of `a / r` is bounded by a linear combination of its
first and s-th moments, with coefficients determined by the threshold `L`. -/
private lemma moment_split (hp : 1 ≤ p) (hps : p < s) (hL : 0 < L)
    {n : ℕ} (w a : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i)
    {r : ℝ} (hr : 0 < r) :
    (∑ i, w i * a i ^ p) / r ^ p ≤
      L ^ (p - 1) * ((∑ i, w i * a i) / r) +
        ((∑ i, w i * a i ^ s) / r ^ s) / L ^ (s - p) := by
  simp only [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h := mul_le_mul_of_nonneg_left
    (rpow_split hp hps hL (div_nonneg (ha i) hr.le)) (hw i)
  rw [Real.div_rpow (ha i) hr.le, Real.div_rpow (ha i) hr.le, mul_add,
    mul_left_comm (w i)] at h
  simpa only [← mul_div_assoc] using h

/-- For `1 ≤ p < s`, the weighted ℓᵖ norm is bounded by a multiple of the weighted
ℓ¹ norm plus `1 / M` times the weighted ℓˢ norm, uniformly in the family and weights. -/
private lemma exists_moment_bound (hp : 1 ≤ p) (hps : p < s) {M : ℝ} (hM : 0 < M) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {n : ℕ} (w a : Fin n → ℝ), (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ a i) →
      (∑ i, w i * a i ^ p) ^ p⁻¹ ≤
        A * (∑ i, w i * a i) + (∑ i, w i * a i ^ s) ^ s⁻¹ / M := by
  let L := (2 * M ^ s) ^ (s - p)⁻¹
  have hL : 0 < L := by unfold L; positivity
  refine ⟨2 * L ^ (p - 1), by positivity, fun {n} w a hw ha ↦ ?_⟩
  let r := (∑ i, w i * a i ^ p) ^ p⁻¹
  let t := (∑ i, w i * a i ^ s) ^ s⁻¹
  have ht : 0 ≤ t := Real.rpow_nonneg
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (Real.rpow_nonneg (ha i) _)) _
  have hb : 0 ≤ ∑ i, w i * a i := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (ha i)
  rcases le_or_gt r (t / M) with h | h
  · exact le_add_of_nonneg_of_le (by positivity) h
  have hr := lt_of_le_of_lt (div_nonneg ht hM.le) h
  have hs : 0 < s := (zero_lt_one.trans_le hp).trans hps
  have ht' : (∑ i, w i * a i ^ s) / r ^ s ≤ M ^ s := by
    refine (div_le_iff₀ (by positivity)).mpr ?_
    rw [← Real.mul_rpow hM.le hr.le, mul_comm M r]
    exact (Real.rpow_inv_le_iff_of_pos
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (Real.rpow_nonneg (ha i) _))
      (by positivity) hs).mp ((div_lt_iff₀ hM).mp h).le
  have hsplit := moment_split hp hps hL w a hw ha hr
  have he : r ^ p = ∑ i, w i * a i ^ p :=
    Real.rpow_inv_rpow (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hw i) (Real.rpow_nonneg (ha i) _)) (zero_lt_one.trans_le hp).ne'
  have hL' : L ^ (s - p) = 2 * M ^ s :=
    Real.rpow_inv_rpow (by positivity) (sub_pos.mpr hps).ne'
  rw [← he, div_self (by positivity), hL', ← mul_div_assoc] at hsplit
  have hhalf := (div_le_iff₀ (show 0 < 2 * M ^ s by positivity)).mpr
    (show (∑ i, w i * a i ^ s) / r ^ s ≤ (1 / 2) * (2 * M ^ s) by linarith)
  refine le_add_of_le_of_nonneg ?_ (div_nonneg ht hM.le)
  linarith [(le_div_iff₀ hr).mp (show 1 / 2 ≤ L ^ (p - 1) * (∑ i, w i * a i) / r by
    linarith)]

end Moments

open NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p q s : ℝ≥0∞}
variable {m n : ℕ} {C : ℝ}

/-- Multiplying each entry by the p-th root of its weight realizes the weighted
ℓᵖ norm as an ordinary ℓᵖ norm. -/
private lemma norm_weighted (hp : 0 < p.toReal) (w a : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    ‖WithLp.toLp p (fun i ↦ w i ^ p.toReal⁻¹ * a i)‖ =
      (∑ i, w i * |a i| ^ p.toReal) ^ p.toReal⁻¹ := by
  simp only [PiLp.norm_eq_sum hp, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (hw _) _), one_div]
  simp_rw [Real.mul_rpow (Real.rpow_nonneg (hw _) _) (abs_nonneg _),
    Real.rpow_inv_rpow (hw _) hp.ne']

/-- Every family in the ℓᵖ unit ball consists of unit ball vectors scaled by the
p-th roots of nonnegative weights of total mass at most one. -/
private lemma exists_weights (hp : 0 < p.toReal) (x : Fin n → E)
    (hx : ‖WithLp.toLp p (fun j ↦ ‖x j‖)‖ ≤ 1) :
    ∃ (w : Fin n → ℝ) (u : Fin n → E), (∀ j, 0 ≤ w j) ∧ (∑ j, w j) ≤ 1 ∧
      (∀ j, ‖u j‖ ≤ 1) ∧ ∀ j, w j ^ p.toReal⁻¹ • u j = x j := by
  refine ⟨fun j ↦ ‖x j‖ ^ p.toReal, fun j ↦ normalize (x j),
    fun _ ↦ by positivity, ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · simp only [PiLp.norm_eq_sum hp, Real.norm_eq_abs, abs_norm, one_div] at hx
    simpa using (Real.rpow_inv_le_iff_of_pos (by positivity) zero_le_one hp).mp hx
  · by_cases h : x j = 0
    · simp [h]
    exact (norm_normalize_eq_one_iff.mpr h).le
  rw [Real.rpow_rpow_inv (norm_nonneg _) hp.ne', norm_smul_normalize]

variable [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ s)]

/-- The sum of evaluations at a finite dual family, as a continuous functional. -/
private def evalSum (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : Fin m → StrongDual ℝ E) :
    StrongDual ℝ (FBLp p E) :=
  ∑ i, (evalVecLatHom p (φ i)).toContinuousLinearMap

/-- The evaluation functional sends `f` to the sum of its values at the `φ i`. -/
private lemma evalSum_apply (φ : Fin m → StrongDual ℝ E) (f : FBLp p E) :
    evalSum p φ f = ∑ i, f (φ i) :=
  sum_apply _ _ _

/-- A q-convexity bound `C` on `FBLp p E` bounds the sum of the ℓᑫ norms of the
rows `φ i (x j)` by `C * ‖evalSum p φ‖` times the ℓᑫ norm of the vector norms. -/
private lemma evalSum_latticePSum_le (h : IsPConvexWith q C (FBLp p E))
    (φ : Fin m → StrongDual ℝ E) (x : Fin n → E) :
    ∑ i, ‖WithLp.toLp q (fun j ↦ φ i (x j))‖ ≤
      ‖evalSum p φ‖ * (C * ‖WithLp.toLp q (fun j ↦ ‖x j‖)‖) := by
  let f := latticePSum q (fun j ↦ of p (x j))
  have hf : ‖f‖ ≤ C * ‖WithLp.toLp q (fun j ↦ ‖x j‖)‖ := by
    simpa only [f, ContinuousLinearMap.id_apply, LinearIsometry.norm_map] using
      h.2 n (fun j ↦ of p (x j))
  have he := (le_abs_self (evalSum p φ f)).trans (((evalSum p φ).le_opNorm f).trans
    (mul_le_mul_of_nonneg_left hf (norm_nonneg _)))
  simp only [evalSum_apply, f, latticePSum_apply] at he
  exact he

/-- For unit ball vectors and weights of total mass at most one, s-convexity bounds
the sum of the weighted ℓˢ norms of the evaluations by `C * ‖evalSum p φ‖`. -/
private lemma higher_moment_le (h : IsPConvexWith s C (FBLp p E)) (hs : 0 < s.toReal)
    (φ : Fin m → StrongDual ℝ E) (w : Fin n → ℝ) (u : Fin n → E)
    (hw : ∀ j, 0 ≤ w j) (hw₁ : ∑ j, w j ≤ 1) (hu : ∀ j, ‖u j‖ ≤ 1) :
    ∑ i, (∑ j, w j * |φ i (u j)| ^ s.toReal) ^ s.toReal⁻¹ ≤ ‖evalSum p φ‖ * C := by
  let y (j : Fin n) := w j ^ s.toReal⁻¹ • u j
  have hy : ‖WithLp.toLp s (fun j ↦ ‖y j‖)‖ ≤ 1 := by
    simp only [y, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (hw _) _)]
    rw [norm_weighted hs w (fun j ↦ ‖u j‖) hw]
    refine Real.rpow_le_one (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hw j) (Real.rpow_nonneg (abs_nonneg _) _)) (le_trans ?_ hw₁) (by positivity)
    refine Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (hw j) ?_
    rw [abs_norm]
    exact Real.rpow_le_one (norm_nonneg _) (hu j) hs.le
  have hb := (evalSum_latticePSum_le h φ y).trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right h.1 hy) (norm_nonneg _))
  simpa only [y, map_smul, smul_eq_mul, norm_weighted hs w _ hw] using hb

/-- For an admissible weak ℓ¹ family, the weighted sum of absolute evaluations on
unit ball vectors is at most one when the weights have total mass at most one. -/
private lemma first_moment_le {φ : Fin m → StrongDual ℝ E} (hφ : NormAdmissible 1 φ)
    (w : Fin n → ℝ) (u : Fin n → E) (hw : ∀ j, 0 ≤ w j)
    (hw₁ : ∑ j, w j ≤ 1) (hu : ∀ j, ‖u j‖ ≤ 1) :
    ∑ i, ∑ j, w j * |φ i (u j)| ≤ 1 := by
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) hw₁
  rw [← Finset.mul_sum]
  refine mul_le_of_le_one_right (hw j) ?_
  simpa only [PiLp.norm_eq_of_L1, PiLp.toLp_apply, Real.norm_eq_abs] using hφ (u j) (hu j)

/-- It suffices to bound the evaluation functional on lattice p-sums of generators. -/
private lemma norm_evalSum_le (hp : p < ∞) {B : ℝ} (hB : 0 ≤ B)
    (φ : Fin m → StrongDual ℝ E)
    (hb : ∀ (n : ℕ) (x : Fin n → E), ‖WithLp.toLp p (fun j ↦ ‖x j‖)‖ ≤ 1 →
      ∑ i, ‖WithLp.toLp p (fun j ↦ φ i (x j))‖ ≤ B) :
    ‖evalSum p φ‖ ≤ B := by
  refine (evalSum p φ).opNorm_le_bound hB fun f ↦ ?_
  rw [evalSum_apply, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have he (i : Fin m) : |f| (φ i) = |f (φ i)| := (evalVecLatHom p (φ i)).map_abs f
  simpa only [he, norm_abs_eq_norm] using sum_eval_le_of_generator_bound p hp φ hb |f|

/-- For `p < s < ∞`, s-convexity of `FBLp p E` gives a uniform bound on the norms
of sums of evaluations over all admissible weak ℓ¹ families. -/
private lemma exists_evalSum_bound (hps : p < s) (hs : s < ∞)
    (h : IsPConvexWith s C (FBLp p E)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {m : ℕ} (φ : Fin m → StrongDual ℝ E),
      NormAdmissible 1 φ → ‖evalSum p φ‖ ≤ B := by
  have hp := hps.trans hs
  have hp₁ : 1 ≤ p.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp.ne).mpr (Fact.out : 1 ≤ p)
  have hps' := (ENNReal.toReal_lt_toReal hp.ne hs.ne).mpr hps
  have hp₀ := zero_lt_one.trans_le hp₁
  let M := 2 * (C + 1)
  have hM : 0 < M := mul_pos zero_lt_two (add_pos_of_nonneg_of_pos h.1 zero_lt_one)
  obtain ⟨A, hA, hsplit⟩ := exists_moment_bound hp₁ hps' hM
  refine ⟨2 * A, by positivity, fun {m} φ hφ ↦ ?_⟩
  have hhalf : ‖evalSum p φ‖ * C / M ≤ ‖evalSum p φ‖ / 2 := by
    refine (div_le_iff₀ hM).mpr ?_
    dsimp [M]
    linarith [norm_nonneg (evalSum p φ)]
  suffices ‖evalSum p φ‖ ≤ A + ‖evalSum p φ‖ * C / M by linarith
  refine norm_evalSum_le hp
    (add_nonneg hA (div_nonneg (mul_nonneg (norm_nonneg _) h.1) hM.le)) φ fun n x hx ↦ ?_
  obtain ⟨w, u, hw, hw₁, hu, he⟩ := exists_weights hp₀ x hx
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    hsplit w (fun j ↦ |φ i (u j)|) hw (fun _ ↦ abs_nonneg _)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hsum
  have heval (i : Fin m) (j : Fin n) : φ i (x j) = w j ^ p.toReal⁻¹ * φ i (u j) := by
    rw [← he j, map_smul, smul_eq_mul]
  simp_rw [heval, norm_weighted hp₀ w _ hw]
  exact hsum.trans (add_le_add (mul_le_of_le_one_right hA
    (first_moment_le hφ w u hw hw₁ hu)) (div_le_div_of_nonneg_right
      (higher_moment_le h (hp₀.trans hps') φ w u hw hw₁ hu) hM.le))

/-- For `p < q`, the uniform evaluation bound transfers q-convexity of `FBLp p E`
to the ordinary free Banach lattice, including when `q = ∞`. -/
private lemma isPConvex_one_of_lt (hpq : p < q) (h : IsPConvexWith q C (FBLp p E)) :
    IsPConvex q (FBLp 1 E) := by
  obtain ⟨s, hps, hsq⟩ := exists_between hpq
  have hp₁ := (Fact.out : 1 ≤ p)
  let : Fact (1 ≤ s) := ⟨hp₁.trans hps.le⟩
  obtain ⟨B, hB, hb⟩ := exists_evalSum_bound hps (hsq.trans_le le_top) (h.of_le hsq.le)
  refine ⟨B * C, (convexWith_iff_of (hp₁.trans hpq.le)).mpr
    ⟨mul_nonneg hB h.1, fun n x ↦ ?_⟩⟩
  change ‖latticePSum q (fun j ↦ of 1 (x j))‖ ≤ _
  refine norm_le_of_admissible ENNReal.one_ne_top _
    (mul_nonneg (mul_nonneg hB h.1) (norm_nonneg _)) fun m φ hφ ↦ ?_
  simp only [PiLp.norm_eq_of_L1, latticePSum_apply, Real.norm_eq_abs, abs_norm]
  rw [mul_assoc]
  exact (evalSum_latticePSum_le h φ x).trans
    (mul_le_mul_of_nonneg_right (hb φ hφ) (mul_nonneg h.1 (norm_nonneg _)))

/-- If the free p-convex lattice is q-convex for some `p < q`, the free r-convex
lattice is q-convex for every exponent `r`, including infinity. -/
theorem isPConvex_of_lt (hpq : p < q) (h : IsPConvex q (FBLp p E))
    (r : ℝ≥0∞) [Fact (1 ≤ r)] : IsPConvex q (FBLp r E) := by
  rcases le_total q r with hqr | hrq
  · exact ⟨1, convexWith_of_le hqr⟩
  obtain ⟨C, hC⟩ := h
  obtain ⟨B, hB⟩ := isPConvex_one_of_lt hpq hC
  exact ⟨B, (convexWith_iff_of hrq).mpr
    (convexWith_of_contraction (Fact.out : 1 ≤ q) hB (convexWith_of_le (Fact.out : 1 ≤ r))
      (of r).toContinuousLinearMap (of r).norm_toContinuousLinearMap_le)⟩

end FBLp

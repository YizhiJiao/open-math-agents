import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace A350577

open Metric Set

private theorem normalized_log_on_ball {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball c R)) (hnz : ∀ z ∈ ball c R, f z ≠ 0) :
    ∃ g : ℂ → ℂ, g c = 0 ∧ ∀ z ∈ ball c R,
      HasDerivAt g (logDeriv f z) z ∧ Complex.exp (g z) * f c = f z := by
  have hlog : DifferentiableOn ℂ (logDeriv f) (ball c R) :=
    (hf.deriv isOpen_ball).div hf hnz
  obtain ⟨g, hgc, hg⟩ := hlog.isExactOn_ball.with_val_at c 0
  let F (z : ℂ) := Complex.exp (-g z) * f z
  have hF (z : ℂ) (hz : z ∈ ball c R) : HasDerivAt F 0 z := by
    have h := ((hg z hz).neg.cexp).mul
      ((hf z hz).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hcoeff : Complex.exp ((-g) z) * -logDeriv f z * f z +
        Complex.exp ((-g) z) * deriv f z = 0 := by
      rw [logDeriv_apply]
      field_simp [hnz z hz]
      ring
    rw [hcoeff] at h
    exact h
  have hconst : EqOn F (fun _ => f c) (ball c R) := by
    refine isOpen_ball.eqOn_of_deriv_eq (convex_ball c R).isPreconnected
      (fun z hz => (hF z hz).differentiableAt.differentiableWithinAt)
      (differentiableOn_const (f c)) (fun z hz => ?_) (mem_ball_self hR) ?_
    · rw [(hF z hz).deriv, deriv_const]
    · simp [F, hgc]
  refine ⟨g, hgc, fun z hz => ⟨hg z hz, ?_⟩⟩
  calc
    Complex.exp (g z) * f c = Complex.exp (g z) * (Complex.exp (-g z) * f z) := by
      exact congrArg (Complex.exp (g z) * ·) (hconst hz).symm
    _ = f z := by rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- Bound the logarithmic derivative on a smaller disk by the logarithm of the ratio
of the upper bound on the large disk to the lower bound at its center. -/
theorem norm_logDeriv_le_of_ball {f : ℂ → ℂ} {c z : ℂ} {r R m M : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hm : 0 < m) (hcenter : m ≤ ‖f c‖)
    (hf : DifferentiableOn ℂ f (ball c R)) (hnz : ∀ w ∈ ball c R, f w ≠ 0)
    (hM : ∀ w ∈ ball c R, ‖f w‖ ≤ M) (hz : dist z c ≤ r) :
    ‖logDeriv f z‖ ≤ 8 * (Real.log (M / m) + 1) * R / (R - r) ^ 2 := by
  have hR : 0 < R := hr.trans_lt hrR
  have hmcM : m ≤ M := hcenter.trans (hM c (mem_ball_self hR))
  have hMpos : 0 < M := hm.trans_le hmcM
  let B := Real.log (M / m) + 1
  have hB : 0 < B := by
    have hlog := Real.log_nonneg ((one_le_div hm).2 hmcM)
    dsimp [B]
    linarith
  obtain ⟨g, hgc, hg⟩ := normalized_log_on_ball hR hf hnz
  have hgd : DifferentiableOn ℂ g (ball c R) :=
    fun w hw => (hg w hw).1.differentiableAt.differentiableWithinAt
  have hgre (w : ℂ) (hw : w ∈ ball c R) : (g w).re ≤ B := by
    have hnorm := congrArg norm (hg w hw).2
    rw [norm_mul, Complex.norm_exp] at hnorm
    have hle : Real.exp (g w).re ≤ M / m := by
      apply (le_div_iff₀ hm).2
      exact (mul_le_mul_of_nonneg_left hcenter (Real.exp_pos _).le).trans (hnorm.le.trans (hM w hw))
    have hlog := (Real.le_log_iff_exp_le (div_pos hMpos hm)).2 hle
    dsimp [B]
    linarith
  have htranslate : MapsTo (fun w : ℂ => c + w) (ball 0 R) (ball c R) := by
    intro w hw
    simpa [mem_ball, dist_eq_norm, add_sub_cancel_left] using hw
  have hBorel (w : ℂ) (hw : w ∈ ball c R) :
      ‖g w‖ ≤ 2 * B * dist w c / (R - dist w c) := by
    have hw' : w - c ∈ ball (0 : ℂ) R := by simpa [mem_ball, dist_eq_norm] using hw
    have h := Complex.borelCaratheodory_zero hB
      (hgd.comp ((differentiableOn_const c).add differentiableOn_id) htranslate)
      (fun u hu => hgre (c + u) (htranslate hu)) hR hw' (by simpa using hgc)
    simpa [show c + (w - c) = w by ring, dist_eq_norm] using h
  let δ := (R - r) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hdist (w : ℂ) (hw : w ∈ closedBall z δ) : dist w c ≤ R - δ := by
    have hwz := mem_closedBall.mp hw
    have htri := dist_triangle w z c
    dsimp [δ] at hwz ⊢
    linarith
  have hsub : closedBall z δ ⊆ ball c R := by
    intro w hw
    exact mem_ball.mpr ((hdist w hw).trans_lt (by linarith))
  have hCauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ
    (hgd.diffContOnCl_ball hsub) (C := 2 * B * R / δ) (fun w hw => by
      have hwc := hsub (sphere_subset_closedBall hw)
      apply (hBorel w hwc).trans
      have hd := hdist w (sphere_subset_closedBall hw)
      gcongr <;> linarith)
  rw [(hg z (mem_ball.mpr (hz.trans_lt hrR))).1.deriv] at hCauchy
  calc
    ‖logDeriv f z‖ ≤ (2 * B * R / δ) / δ := hCauchy
    _ = 8 * B * R / (R - r) ^ 2 := by
      dsimp [δ]
      field_simp
      ring

end A350577

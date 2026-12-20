import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/- Real weights. The unchanging background has mass at least one after scaling.
   Index i changes from old to new at edge i, independently at every head. -/
noncomputable section
open Finset
namespace Latest
variable {m H d : ℕ} {C e : ℝ}

structure Row (m d : ℕ) (C : ℝ) where
  base : ℝ
  b : Fin d → ℝ
  w : Bool → ℕ → ℝ
  v : Bool → ℕ → Fin d → ℝ
  hb : 1 ≤ base
  hv : ∀ k, |b k| ≤ 1
  hw : ∀ a i, 0 ≤ w a i ∧ w a i ≤ C
  unit : ∀ a i k, |v a i k| ≤ 1

namespace Row
variable (r : Row m d C)
def part (f : ℕ → ℝ) (i : ℕ) := ∑ j ∈ range i, f j
def rest (f : ℕ → ℝ) (m i : ℕ) := part f m - part f i
def P (i : ℕ) := 1 + part (r.w true) i
def Q (i : ℕ) := 1 + rest (r.w false) m i
def Z (i : ℕ) := r.base + r.P i + r.Q i - 2
def term (a : Bool) (k : Fin d) (j : ℕ) := r.w a j * r.v a j k
def N (i : ℕ) (k : Fin d) := r.base * r.b k +
    part (r.term true k) i + rest (r.term false k) m i
def out (i : ℕ) (k : Fin d) := r.N i k / r.Z i

lemma pstep (i) : r.P (i+1) = r.P i + r.w true i := by
  simp [P, part, sum_range_succ, add_assoc]
lemma qstep (i) : r.Q i = r.Q (i+1) + r.w false i := by
  simp only [Q, rest, part, sum_range_succ]
  ring
lemma nstep (i k) : r.N (i+1) k = r.N i k + r.term true k i - r.term false k i := by
  simp only [N, rest, part, sum_range_succ]
  ring
lemma pge (i) : 1 ≤ r.P i :=
  le_add_of_nonneg_right (sum_nonneg fun j _ => (r.hw true j).1)
lemma qge {i} (hi : i ≤ m) : 1 ≤ r.Q i := by
  apply le_add_of_nonneg_right
  exact sub_nonneg.mpr (sum_le_sum_of_subset_of_nonneg (range_mono hi)
    fun j _ _ => (r.hw false j).1)
lemma zge {i} (hi : i ≤ m) : 1 ≤ r.Z i := by
  unfold Z
  linarith [r.hb, r.pge i, r.qge hi]
lemma term_le (a i k) : |r.term a k i| ≤ r.w a i := by
  rw [term, abs_mul, abs_of_nonneg (r.hw a i).1]
  exact mul_le_of_le_one_right (r.hw a i).1 (r.unit a i k)
lemma out_le {i} (hi : i ≤ m) (k) : |r.out i k| ≤ 1 := by
  have bound (a) (t : Finset ℕ) : |∑ j ∈ t, r.term a k j| ≤ ∑ j ∈ t, r.w a j :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => r.term_le a j k)
  have bg : |r.base * r.b k| ≤ r.base := by
    rw [abs_mul, abs_of_nonneg (by linarith [r.hb] : 0 ≤ r.base)]
    exact mul_le_of_le_one_right (by linarith [r.hb]) (r.hv k)
  have tail : |rest (r.term false k) m i| ≤ rest (r.w false) m i := by
    unfold rest part
    rw [← sum_sdiff_eq_sub (range_mono hi), ← sum_sdiff_eq_sub (range_mono hi)]
    apply bound
  have init : |part (r.term true k) i| ≤ part (r.w true) i := bound _ _
  rw [out, abs_div, abs_of_pos (by linarith [r.zge hi] : 0 < r.Z i),
    div_le_iff₀ (by linarith [r.zge hi] : 0 < r.Z i)]
  unfold N Z P Q
  refine (abs_add_le _ _).trans ?_
  have hh := abs_add_le (r.base * r.b k) (part (r.term true k) i)
  linarith
lemma eqN {i} (hi : i ≤ m) (k) : r.out i k * r.Z i = r.N i k :=
  div_mul_cancel₀ _ (by linarith [r.zge hi] : r.Z i ≠ 0)

lemma cost {i} (hi : i < m) (k) :
    |r.out (i+1) k - r.out i k| * max (r.Z i) (r.Z (i+1)) ≤
      2*(r.w true i + r.w false i) := by
  have aux (y : ℝ) (hy : |y| ≤ 1) :
      |(r.term true k i - r.term false k i) - y*(r.w true i - r.w false i)| ≤
       2*(r.w true i + r.w false i) := by
    have z := abs_sub (r.w true i) (r.w false i)
    rw [abs_of_nonneg (r.hw true i).1, abs_of_nonneg (r.hw false i).1] at z
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    linarith [mul_le_of_le_one_left (abs_nonneg (r.w true i - r.w false i)) hy,
      abs_sub (r.term true k i) (r.term false k i), r.term_le true i k, r.term_le false i k]
  have zd : r.w true i - r.w false i = r.Z (i+1) - r.Z i := by
    unfold Z
    linarith [r.pstep i, r.qstep i]
  have nd : r.term true k i - r.term false k i =
      r.out (i+1) k * r.Z (i+1) - r.out i k * r.Z i := by
    rw [r.eqN hi, r.eqN hi.le]
    linarith [r.nstep i k]
  have h0 := aux _ (r.out_le hi.le k)
  have h1 := aux _ (r.out_le hi k)
  rw [zd, nd] at h0 h1
  rcases le_total (r.Z i) (r.Z (i+1)) with h|h
  · rw [max_eq_right h, ← abs_of_nonneg (by linarith [r.zge hi] : 0 ≤ r.Z (i+1)), ← abs_mul]
    apply le_trans (le_of_eq _) h0
    congr 1
    ring
  · rw [max_eq_left h, ← abs_of_nonneg (by linarith [r.zge hi.le] : 0 ≤ r.Z i), ← abs_mul]
    apply le_trans (le_of_eq _) h1
    congr 1
    ring

def lengthAt (i : ℕ) := Real.log (r.P i) - Real.log (r.Q i)
def cap (K : ℝ) (i : ℕ) := min (r.P i) K - min (r.Q i) K
lemma logcharge {x w t : ℝ} (hx : 1 ≤ x) (hw : 0 ≤ w) (ht : x+w ≤ t) :
    w ≤ (Real.log (x+w) - Real.log x) * t := by
  have a : 0 < x := by linarith
  have b : 0 < x+w := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos a b)
  rw [Real.log_div a.ne' b.ne'] at h
  have g := (le_div_iff₀ b).mp (show Real.log x - Real.log (x+w) + 1 ≤ x/(x+w) by linarith)
  have u := Real.log_le_log a (show x ≤ x+w by linarith)
  nlinarith [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr u)]
lemma varStep {i} (hi : i < m) (k) :
    |r.out (i+1) k - r.out i k| ≤ 2*(r.lengthAt (i+1) - r.lengthAt i) := by
  let t := max (r.Z i) (r.Z (i+1))
  have a : r.P (i+1) ≤ t :=
    le_trans (by unfold Z; linarith [r.qge hi, r.hb] : r.P (i+1) ≤ r.Z (i+1)) (le_max_right _ _)
  have b : r.Q i ≤ t :=
    le_trans (by unfold Z; linarith [r.pge i, r.hb] : r.Q i ≤ r.Z i) (le_max_left _ _)
  have p := logcharge (r.pge i) (r.hw true i).1 ((r.pstep i) ▸ a : r.P i + r.w true i ≤ t)
  have q := logcharge (r.qge hi) (r.hw false i).1 ((r.qstep i) ▸ b : r.Q (i+1) + r.w false i ≤ t)
  rw [← r.pstep i] at p
  rw [← r.qstep i] at q
  apply le_of_mul_le_mul_right _ (show 0 < t from lt_of_lt_of_le (by linarith [r.zge hi.le]) (le_max_left _ _))
  unfold lengthAt
  exact (r.cost hi k).trans (by change 2 * _ ≤ _ * t; linarith)
end Row
end Latest

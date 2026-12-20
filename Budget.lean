import Path
noncomputable section
open Finset
namespace Latest
variable {m H d : ℕ} {C e : ℝ}
abbrev Heads (m H d : ℕ) (C : ℝ) := Fin H → Row m d C
abbrev Reply (H d : ℕ) := Fin H → Fin d → ℝ
def replies (r : Heads m H d C) (i : ℕ) : Reply H d := fun h => (r h).out i
def Near (e : ℝ) (x y : Reply H d) := ∀ h k, |x h k - y h k| ≤ e
def K (C e : ℝ) := 2*C/e+C+1
def bound (C e : ℝ) (H : ℕ) := 4*H*K C e/e
def span (C : ℝ) (m H : ℕ) := 4*H*Real.log (1+m*C)
def V (r : Heads m H d C) (i : ℕ) := ∑ h, 2*(r h).lengthAt i
def T (e : ℝ) (r : Heads m H d C) (i : ℕ) :=
  ∑ h, 2*(r h).cap (K C e) i/e

lemma sum_up_to {f : ℕ → ℝ} (hf : ∀ i, f i ≤ C) (n) :
    Row.part f n ≤ n*C := by
  calc
    _ ≤ ∑ _i ∈ range n, C := sum_le_sum fun i _ => hf i
    _ = _ := by simp

lemma Vrange (r : Heads m H d C) : V r m - V r 0 ≤ span C m H := by
  unfold V
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ _h : Fin H, 4 * Real.log (1+m*C) := by
      apply sum_le_sum
      intro h _
      have hp := Real.log_le_log (show 0 < (r h).P m by linarith [(r h).pge m])
        (add_le_add_right (sum_up_to (fun i => ((r h).hw true i).2) m) 1 : (r h).P m ≤ 1+m*C)
      have hq : (r h).Q 0 ≤ 1+m*C := by
        have h0 := sum_up_to (fun i => ((r h).hw false i).2) m
        simpa [Row.Q, Row.rest, Row.part] using h0
      have hq' := Real.log_le_log (show 0 < (r h).Q 0 by linarith [(r h).qge (Nat.zero_le m)]) hq
      have a : (r h).P 0 = 1 := by simp [Row.P, Row.part]
      have b : (r h).Q m = 1 := by simp [Row.Q, Row.rest]
      unfold Row.lengthAt
      rw [a,b,Real.log_one]
      linarith
    _ = _ := by simp [span]; ring

lemma Tbound (r : Heads m H d C) (hc : 0 ≤ C) (he : 0 < e) {i j} (_hi : i ≤ m) (hj : j ≤ m) :
    T e r j - T e r i ≤ bound C e H := by
  have hk : 0 ≤ K C e := by unfold K; positivity
  have a (x : ℝ) (hx : 1 ≤ x) : 0 ≤ min x (K C e) := le_min (by linarith) hk
  unfold T
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ _h : Fin H, 4 * K C e / e := by
      apply sum_le_sum
      intro h _
      rw [← sub_div]
      apply div_le_div_of_nonneg_right _ he.le
      unfold Row.cap
      linarith [a _ ((r h).pge i), a _ ((r h).qge hj), min_le_right ((r h).P j) (K C e),
        min_le_right ((r h).Q i) (K C e)]
    _ = _ := by simp [bound]; ring

lemma capStep (r : Row m d C) (i) (L : ℝ) :
    0 ≤ r.cap L (i+1) - r.cap L i := by
  unfold Row.cap
  have a : r.P i ≤ r.P (i+1) := by rw [r.pstep]; exact le_add_of_nonneg_right (r.hw _ _).1
  have b : r.Q (i+1) ≤ r.Q i := by rw [r.qstep i]; exact le_add_of_nonneg_right (r.hw _ _).1
  linarith [min_le_min_left L a, min_le_min_left L b, min_le_min_right L a, min_le_min_right L b]

lemma Tstep (r : Heads m H d C) (he : 0 < e) (i) :
    0 ≤ T e r (i+1) - T e r i := by
  unfold T
  rw [← sum_sub_distrib]
  apply sum_nonneg
  intro h _
  rw [← sub_div, ← mul_sub]
  exact div_nonneg (mul_nonneg (by norm_num) (capStep _ _ _)) he.le

lemma bigStep (r : Heads m H d C) (he : 0 < e) {i} (hi : i < m)
    (far : ¬ Near (2*e) (replies r (i+1)) (replies r i)) :
    1 ≤ T e r (i+1) - T e r i := by
  unfold Near replies at far
  push Not at far
  obtain ⟨h,k,hk⟩ := far
  let a := r h
  let z := max (a.Z i) (a.Z (i+1))
  have hz : 1 ≤ z := le_trans (a.zge hi.le) (le_max_left _ _)
  have hw : e*z < a.w true i + a.w false i := by
    have t := mul_lt_mul_of_pos_right hk (by linarith : 0 < z)
    change 2*e*z < |a.out (i+1) k - a.out i k| * z at t
    have t' := t.trans_le (a.cost hi k)
    linarith
  have hc : 0 ≤ C := (a.hw true i).1.trans (a.hw true i).2
  have hz' : z ≤ K C e := by
    have t : z ≤ 2*C/e := (le_div_iff₀ he).mpr (by linarith [(a.hw true i).2,(a.hw false i).2])
    unfold K
    linarith
  have hp : a.P (i+1) ≤ K C e :=
    le_trans (show a.P (i+1) ≤ a.Z (i+1) by unfold Row.Z; linarith [a.hb,a.qge hi])
      ((le_max_right _ _).trans hz')
  have hq : a.Q i ≤ K C e :=
    le_trans (show a.Q i ≤ a.Z i by unfold Row.Z; linarith [a.hb,a.pge i])
      ((le_max_left _ _).trans hz')
  unfold T
  rw [← sum_sub_distrib]
  apply le_trans _ (single_le_sum (f := fun g => 2*(r g).cap (K C e) (i+1)/e - 2*(r g).cap (K C e) i/e)
    (fun g _ => by
      rw [← sub_div, ← mul_sub]
      exact div_nonneg (mul_nonneg (by norm_num) (capStep _ _ _)) he.le) (mem_univ h))
  change 1 ≤ 2*a.cap _ _ / e - 2*a.cap _ _ / e
  rw [← sub_div, le_div_iff₀ he]
  unfold Row.cap
  rw [min_eq_left hp, min_eq_left hq,
      min_eq_left (by linarith [a.pstep i,(a.hw true i).1] : a.P i ≤ K C e),
      min_eq_left (by linarith [a.qstep i,(a.hw false i).1] : a.Q (i+1) ≤ K C e)]
  linarith [a.pstep i,a.qstep i,mul_le_mul_of_nonneg_left hz he.le]

lemma vmono (a : Row m d C) {i} (hi : i < m) :
    a.lengthAt i ≤ a.lengthAt (i+1) := by
  apply sub_le_sub
  · apply Real.log_le_log (by linarith [a.pge i])
    linarith [a.pstep i,(a.hw true i).1]
  · apply Real.log_le_log (by linarith [a.qge hi])
    linarith [a.qstep i,(a.hw false i).1]

lemma Vstep (r : Heads m H d C) {i} (hi : i < m) : V r i ≤ V r (i+1) :=
  sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (vmono _ hi) (by norm_num)

lemma dist (r : Heads m H d C) {j i} (hji : j ≤ i) (hi : i ≤ m) :
    Near (V r i - V r j) (replies r j) (replies r i) := by
  intro h k
  induction i, hji using Nat.le_induction with
  | base => simp
  | succ i hji ih =>
    have h1 := ih (by omega)
    have h2 : |replies r (i+1) h k - replies r i h k| ≤ V r (i+1) - V r i := by
      unfold V
      rw [← sum_sub_distrib]
      apply le_trans _ (single_le_sum (f := fun g => 2*(r g).lengthAt (i+1) - 2*(r g).lengthAt i)
        (fun g _ => sub_nonneg.mpr (mul_le_mul_of_nonneg_left (vmono _ hi) (by norm_num))) (mem_univ h))
      rw [← mul_sub]
      exact (r h).varStep hi k
    rw [abs_sub_comm] at h2
    exact (abs_sub_le _ (replies r i h k) _).trans (by linarith)
end Latest

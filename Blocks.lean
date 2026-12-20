import Charges
import Obstruction
noncomputable section
open Finset
namespace Latest.Local
variable {d H N : ℕ} {C e u : ℝ}

-- The same first-round arrays restricted to consecutive W-slot blocks.
-- P counts active mass on the left. Q counts inactive mass on the right.
structure Chain (N : ℕ) (X : Finset ℕ) (a : ℕ → Head d C) where
  P : ℕ → ℝ
  Q : ℕ → ℝ
  start : P 0 = 1
  finish : Q N = 1
  step : ∀ i < N, P (i+1) = P i + (a i).total true X ∧
    Q i = Q (i+1) + (a i).total false X ∧ P i ≤ (a i).bg ∧ Q (i+1) ≤ (a i).bg

variable {X : Finset ℕ} {a : ℕ → Head d C}
lemma mass_bounds (r : Head d C) (z : Bool) (X : Finset ℕ) :
    0 ≤ r.total z X ∧ r.total z X ≤ X.card*C := by
  refine ⟨sum_nonneg fun i _ => (r.mass _ i).1,?_⟩
  simpa [Head.total] using sum_le_sum (s := X) (fun i _ => (r.mass z i).2)

lemma growth (r : Head d C) (X : Finset ℕ) (u : ℝ) :
    (bad X u r).card*(u*r.bg) ≤ r.total true X + r.total false X := by
  calc
    _ = ∑ _j ∈ bad X u r, u*r.bg := by simp
    _ ≤ ∑ j ∈ bad X u r, (r.w true j + r.w false j) := by
      apply sum_le_sum
      intro j hj
      rcases (mem_filter.mp hj).2 with h|h <;> linarith [(r.mass true j).1,(r.mass false j).1]
    _ ≤ _ := by
      unfold Head.total
      rw [← sum_add_distrib]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun j _ _ => add_nonneg (r.mass _ _).1 (r.mass _ _).1)

lemma total_bad (A : Chain N X a) (wu : 0 < X.card) (hu : 0 < u) :
    (∑ i ∈ range N, ((bad X u (a i)).card:ℝ)) * Real.log (1+u*X.card) ≤
    (X.card:ℝ)*(2*Real.log (1+N*(X.card*C))) := by
  have p (i) (hi : i ≤ N) : 1 ≤ A.P i ∧ A.P i ≤ 1+i*(X.card*C) := by
    induction i with
    | zero => simp [A.start]
    | succ i ih =>
      rw [(A.step i hi).1]
      push_cast
      constructor <;> linarith [(ih (by omega)).1,(ih (by omega)).2,
        (mass_bounds (a i) true X).1,(mass_bounds (a i) true X).2]
  have q (i) (hi : i ≤ N) : 1 ≤ A.Q i ∧ A.Q i ≤ 1+(N-i:ℕ)*(X.card*C) := by
    induction hi using Nat.decreasingInduction with
    | self => simp [A.finish]
    | of_succ i hi ih =>
      rw [(A.step i hi).2.1,show N-i = N-(i+1)+1 by omega,Nat.cast_add,Nat.cast_one]
      constructor <;> linarith [ih.1,ih.2,(mass_bounds (a i) false X).1,(mass_bounds (a i) false X).2]
  let S := fun i => A.P i / A.Q i
  have sp (i) (hi : i ≤ N) : 0 < S i :=
    div_pos (by linarith [(p i hi).1]) (by linarith [(q i hi).1])
  have st (i) (hi : i < N) :
      0 ≤ ((bad X u (a i)).card:ℝ) ∧ ((bad X u (a i)).card:ℝ) ≤ X.card ∧
      S i*(1+u*(bad X u (a i)).card) ≤ S (i+1) := by
    refine ⟨by positivity,by exact_mod_cast (show (bad X u (a i)).card ≤ X.card from card_filter_le _ _),?_⟩
    obtain ⟨l,r,v,w⟩ := A.step i hi
    have pp : 0 < A.P i := by linarith [(p i hi.le).1]
    have qq : 0 < A.Q (i+1) := by linarith [(q _ hi).1]
    have qi : 0 < A.Q i := by linarith [(q i hi.le).1]
    have bg : 0 < (a i).bg := by linarith
    let x := (a i).total true X
    let y := (a i).total false X
    have xp : 0 ≤ x := (mass_bounds _ _ _).1
    have yp : 0 ≤ y := (mass_bounds _ _ _).1
    have g : (bad X u (a i)).card*(u*(a i).bg) ≤ x+y := growth _ _ _
    dsimp [S]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ qi qq,l,r]
    apply le_of_mul_le_mul_right _ bg
    change A.P i * _ * A.Q (i+1) * _ ≤ (A.P i+x)*(A.Q (i+1)+y)*_
    linarith [mul_le_mul_of_nonneg_right g (mul_pos pp qq).le,
      mul_le_mul_of_nonneg_right v (mul_nonneg xp qq.le),
      mul_le_mul_of_nonneg_right w (mul_nonneg yp pp.le),mul_nonneg (mul_nonneg xp yp) bg.le]
  have main := discard S _ N (by exact_mod_cast wu : (0:ℝ) < X.card) hu.le sp st
  apply main.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have g := Real.log_le_log (show 0 < A.P N by linarith [(p N le_rfl).1]) (p N le_rfl).2
  have t := Real.log_le_log (show 0 < A.Q 0 by linarith [(q 0 (Nat.zero_le N)).1]) (q 0 (Nat.zero_le N)).2
  simp only [S,A.finish,A.start,div_one,one_div,Real.log_inv,Nat.sub_zero] at *
  linarith

theorem deterministic (A : ℕ → Fin H → Head d C)
    (B : ℕ → Reply H d → Fin H → Head d C)
    (f : ℕ → Reply H d → Reply H d → ℕ)
    (chains : ∀ h, Chain N X (fun i => A i h))
    (wu : 0 < X.card) (hu : 0 < u) (he : 0 < e)
    (L t : ℕ) (ht : 0 < t) (hl : C ≤ (e/2)*((L:ℝ)*(e/2)))
    (tiny : 4 * ((H*L/t+t*L+1:ℕ):ℝ) * u ≤ e)
    (gap : (H:ℝ)*(X.card*(2*Real.log (1+N*(X.card*C)))) <
       (N:ℝ)*((X.card:ℝ)-((H*L/t+H*L+H*L:ℕ):ℝ))*Real.log (1+u*X.card)) :
    ¬ ∀ i < N, ∀ S ⊆ X, Correct (A i) (B i) (f i) e X S := by
  intro ok
  let M := H*L/t+H*L+H*L
  have big (i) (hi : i < N) : (good X u (A i)).card ≤ M := by
    by_contra! z
    apply impossible (A i) (B i) (f i) he sdiff_subset L t ht hl z _ (ok _ hi)
    intro S sub size
    apply hidden _ he sub
    exact le_trans (by gcongr) tiny
  let R := fun i h => ((bad X u (A i h)).card:ℝ)
  have low (i) (hi : i ∈ range N) : (X.card:ℝ)-M ≤ ∑ h, R i h := by
    let D := univ.biUnion fun h => bad X u (A i h)
    have k : X.card ≤ (X \ D).card + D.card :=
      (card_le_card (show X ⊆ X \ D ∪ D by intro j hj; simp; tauto)).trans (card_union_le _ _)
    have g : X.card ≤ M + ∑ h, (bad X u (A i h)).card :=
      k.trans (Nat.add_le_add (big i (mem_range.mp hi)) card_biUnion_le)
    rw [sub_le_iff_le_add']
    unfold R
    exact_mod_cast g
  have bot := sum_le_sum low
  rw [sum_const,nsmul_eq_mul,card_range,sum_comm] at bot
  have u1 : 0 ≤ Real.log (1+u*X.card) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have h := mul_le_mul_of_nonneg_right bot u1
  rw [sum_mul] at h
  apply (not_le.mpr gap)
  apply h.trans
  simpa using sum_le_sum (s := univ) (fun j _ => total_bad (chains j) wu hu)
#print axioms deterministic
end Latest.Local

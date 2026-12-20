import Path
open Finset
namespace Latest
/- Hide sparse edits. r is the number discarded in one block of width W,
   a = e / (2k) is the threshold relative to the mass already accumulated.
   Use log u ≤ u-1 twice to get the chord bound without differentiation. -/
lemma chord {W r a : ℝ} (hw : 0 < W) (hr : 0 ≤ r) (hrw : r ≤ W) (ha : 0 ≤ a) :
    r * Real.log (1+a*W) ≤ W * Real.log (1+a*r) := by
  have b : 0 < 1+a*W := by positivity
  have c : 0 < 1+a*r := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos b c)
  have g := Real.log_le_sub_one_of_pos (one_div_pos.mpr c)
  rw [Real.log_div b.ne' c.ne'] at h
  rw [Real.log_div one_ne_zero c.ne', Real.log_one] at g
  have x := (le_div_iff₀ c).mp (show Real.log (1+a*W) - Real.log (1+a*r) + 1 ≤ (1+a*W)/(1+a*r) by linarith)
  have y := (le_div_iff₀ c).mp (show 0 - Real.log (1+a*r) + 1 ≤ 1/(1+a*r) by linarith)
  apply le_of_mul_le_mul_right _ c
  linarith [mul_le_mul_of_nonneg_left x hr, mul_le_mul_of_nonneg_left y (sub_nonneg.mpr hrw)]

theorem discard (S r : ℕ → ℝ) (N : ℕ) {W a : ℝ} (hw : 0 < W) (ha : 0 ≤ a)
    (pos : ∀ i ≤ N, 0 < S i)
    (step : ∀ i < N, 0 ≤ r i ∧ r i ≤ W ∧ S i * (1 + a*r i) ≤ S (i+1)) :
    (∑ i ∈ range N, r i) * Real.log (1+a*W) ≤ W*(Real.log (S N) - Real.log (S 0)) := by
  rw [sum_mul, ← sum_range_sub (fun i => Real.log (S i)), mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨h,hw',hs⟩ := step i (mem_range.mp hi)
  have u := pos i (mem_range.mp hi).le
  have v : 0 < 1+a*r i := by positivity
  have g := Real.log_le_log (mul_pos u v) hs
  rw [Real.log_mul u.ne' v.ne'] at g
  exact (chord hw h hw' ha).trans (mul_le_mul_of_nonneg_left (by linarith) hw.le)

-- Two outputs with the same unmodified part and small exceptional masses.
lemma mix {p q x y c u : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (pu : p ≤ u) (qu : q ≤ u)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hc : |c| ≤ 1) :
    |((1-p)*c+p*x) - ((1-q)*c+q*y)| ≤ 2*u := by
  have a := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 hp
  have b := mul_le_mul_of_nonneg_left (abs_le.mp hy).1 hq
  have d := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 hp
  have f := mul_le_mul_of_nonneg_left (abs_le.mp hy).2 hq
  have s : 0 ≤ 1+c := by linarith [(abs_le.mp hc).1]
  have t : 0 ≤ 1-c := by linarith [(abs_le.mp hc).2]
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_right pu s,mul_le_mul_of_nonneg_right qu s,
    mul_le_mul_of_nonneg_right pu t,mul_le_mul_of_nonneg_right qu t]

-- Geometric ramp. y includes the observed suffix strictly after a pivot.
lemma tail {z y r p w m n k factor : ℝ}
    (den : 0 < z) (err : r/z ≤ y+1/8) (low : y ≤ 1/2)
    (decomp : z = r+p) (base : p ≤ 19*n + 2*m*w)
    (scale : 256*n ≤ m*w) (later : k*(w*factor) ≤ r) (hw : 0 < w) :
    k*factor ≤ 4*m := by
  have u := (div_le_iff₀ den).mp (show r/z ≤ 5/8 by linarith)
  apply le_of_mul_le_mul_right _ hw
  linarith

-- Normalize by n. The background weighs at most three, each hit and
-- the null have mass 128. The observation has additive error at most 1/8.
lemma singleton {b y k : ℝ} (bg : 0 ≤ b) (bl : b ≤ 3)
    (nat : k = 0 ∨ k = 1 ∨ 2 ≤ k)
    (err : |y - ((128*k+b-128)/(128*k+b+128))| ≤ 1/8) :
    (-1/6 < y ∧ y < 1/6) ↔ k = 1 := by
  have z : 0 < 128*k+b+128 := by rcases nat with h|h|h <;> linarith
  have a := (le_div_iff₀ z).mp (show y-1/8 ≤ (128*k+b-128)/(128*k+b+128) by linarith [(abs_le.mp err).2])
  have d := (div_le_iff₀ z).mp (show (128*k+b-128)/(128*k+b+128) ≤ y+1/8 by linarith [(abs_le.mp err).1])
  rcases nat with h|h|h
  · have : y ≤ -1/6 := by
      by_contra! g
      linarith [mul_lt_mul_of_pos_right g z]
    constructor <;> intro v <;> linarith
  · subst k
    exact iff_of_true ⟨lt_of_mul_lt_mul_right (by linarith) z.le,
                       lt_of_mul_lt_mul_right (by linarith) z.le⟩ rfl
  · have : 1/6 ≤ y := by
      by_contra! g
      linarith [mul_lt_mul_of_pos_right g z]
    constructor <;> intro v <;> linarith

-- Finite seed space, any collision with the last record is charged once
-- or more. No independence assumption beyond each pair's collision bound.
theorem isolate {α β : Type} [DecidableEq α] [DecidableEq β]
    (seeds : Finset α) (others : Finset β) (collision : β → Finset α) (bins : ℕ)
    (per : ∀ x ∈ others, (collision x).card*bins ≤ seeds.card)
    (size : 4*others.card ≤ bins) (pos : 0 < bins) :
    4*(others.biUnion collision).card ≤ seeds.card := by
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = 4*((others.biUnion collision).card*bins) := by ring
    _ ≤ 4*((∑ x ∈ others, (collision x).card)*bins) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ card_biUnion_le)
    _ ≤ 4*(∑ _x ∈ others, seeds.card) := by
      rw [sum_mul]
      exact Nat.mul_le_mul_left _ (sum_le_sum per)
    _ ≤ _ := by
      simp only [sum_const,smul_eq_mul]
      rw [← Nat.mul_assoc, Nat.mul_comm _ bins]
      exact Nat.mul_le_mul_right _ size

#print axioms discard
#print axioms mix
#print axioms tail
#print axioms singleton
#print axioms isolate
end Latest

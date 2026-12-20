import Path
namespace Latest.Narrow
open Finset

-- M denotes all real mass divided by n. R is winning mass.
lemma sign {M R z y : ℝ} (mp : 0 ≤ M) (obs : |y - M/(M+16)| ≤ 1/8)
    (read : 5/8 < y) (win : M ≤ 3 + (9/8)*R)
    (bit : (R-(M-R))/(M+16) - 1/8 ≤ z) : 0 < z := by
  have pos : 0 < M+16 := by linarith
  have lb : 1/2 < M/(M+16) := by linarith [(abs_le.mp obs).2]
  have h := (lt_div_iff₀ pos).mp lb
  have g : 1/8 < (R-(M-R))/(M+16) := (lt_div_iff₀ pos).mpr (by linarith)
  linarith

lemma fallback {M y : ℝ} (mp : 0 ≤ M) (obs : |y - M/(M+16)| ≤ 1/8)
    (read : y ≤ 5/8) : M ≤ 48 := by
  have h : M/(M+16) ≤ 3/4 := by linarith [(abs_le.mp obs).1]
  linarith [(div_le_iff₀ (by linarith : 0 < M+16)).mp h]

-- A dyadic union bound for winning far below the largest rate.
lemma earlyRisk {prob R : ℝ} {j : ℕ} (hr : 0 < R)
    (sum : prob ≤ ∑ i ∈ range (j+1), (2:ℝ)^i/R)
    (hi : 256*(2:ℝ)^j ≤ R) : prob ≤ 1/128 := by
  have geom (k : ℕ) : ∑ i ∈ range k, (2:ℝ)^i = 2^k - 1 := by
    induction k with
    | zero => simp
    | succ i ih => rw [sum_range_succ,ih,pow_succ]; ring
  simp only [div_eq_mul_inv, ← sum_mul] at sum
  rw [← div_eq_mul_inv,geom,pow_succ] at sum
  exact sum.trans ((div_le_iff₀ hr).mpr (by linarith))

-- When l > 16 the k/m > 2^-l condition implies rate ratio > 256.
lemma rate {a : ℝ} (ha : 0 < a) {l : ℕ} (hl : 16 < l)
    (load : 1 < (2:ℝ)^l * a^128) : 256 < (2:ℝ)^l*a := by
  by_contra! c
  have z := pow_le_pow_left₀ (by positivity : 0 ≤ (2:ℝ)^l*a) c 128
  rw [mul_pow,show 128 = 127+1 from rfl,pow_succ] at z
  change ((2:ℝ)^l)^127 * 2^l * a^128 ≤ 256^128 at z
  have t := mul_lt_mul_of_pos_left load (show 0 < ((2:ℝ)^l)^127 by positivity)
  have s : (2:ℝ)^17 ≤ 2^l := pow_le_pow_right₀ (by norm_num) hl
  have q := pow_le_pow_left₀ (by positivity) s 127
  have d : (256:ℝ)^128 < ((2:ℝ)^17)^127 := by norm_num
  linarith

lemma bitBudget (n : ℕ) :
    (∑ j ∈ range n, ((j:ℝ)+2)*((1:ℝ)/2)^(j+1)) +
      (n+3:ℝ)*((1:ℝ)/2)^n = 3 := by
  induction n with
  | zero => norm_num
  | succ i ih =>
    rw [sum_range_succ,pow_succ]
    push_cast
    linarith

#print axioms sign
#print axioms fallback
#print axioms earlyRisk
#print axioms rate
#print axioms bitBudget
end Latest.Narrow

import Path
noncomputable section
namespace Latest.Local
open Finset
variable {d : ℕ} {C : ℝ}
structure Head (d : ℕ) (C : ℝ) where
  bg : ℝ
  base : Fin d → ℝ
  w : Bool → ℕ → ℝ
  u : Bool → ℕ → Fin d → ℝ
  bgpos : 1 ≤ bg
  base_le : ∀ k, |base k| ≤ bg
  mass : ∀ a j, 0 ≤ w a j ∧ w a j ≤ C
  moment : ∀ a j k, |u a j k| ≤ w a j

namespace Head
variable (r : Head d C) (X S : Finset ℕ)
def key (S : Finset ℕ) (j : ℕ) := decide (j ∈ S)
def W (j : ℕ) := r.w (key S j) j
def V (j : ℕ) (k : Fin d) := r.u (key S j) j k
def den := r.bg + ∑ j ∈ X, r.W S j
def num (k : Fin d) := r.base k + ∑ j ∈ X, r.V S j k
def read (k : Fin d) := r.num X S k / r.den X S

lemma positive : r.bg ≤ r.den X S :=
  le_add_of_nonneg_right (sum_nonneg fun j _ => (r.mass _ j).1)
lemma bounded (k) : |r.read X S k| ≤ 1 := by
  have hd : 0 < r.den X S := by linarith [r.positive X S,r.bgpos]
  rw [read,abs_div,abs_of_pos hd,div_le_iff₀ hd,one_mul]
  exact (abs_add_le _ _).trans (add_le_add (r.base_le k)
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j _ => r.moment _ j k))))

def total (a : Bool) (D : Finset ℕ) := ∑ j ∈ D, r.w a j
lemma change (D : Finset ℕ) (k) :
    |r.read X (S ∪ D) k - r.read X S k| * r.den X (S ∪ D) ≤
      2*(r.total true D + r.total false D) := by
  let T := S ∪ D
  let g := fun j => r.w true j + r.w false j
  have chg (f : Finset ℕ → ℕ → ℝ) (le : ∀ A j, |f A j| ≤ r.W A j)
      (same : ∀ j, key T j = key S j → f T j = f S j) :
      |(∑ j ∈ X, f T j) - ∑ j ∈ X, f S j| ≤ r.total true D + r.total false D := by
    rw [← sum_sub_distrib, total, total, ← sum_add_distrib]
    have sub : X ∩ D ⊆ X := inter_subset_left
    rw [← sum_subset sub (show ∀ j ∈ X, j ∉ X ∩ D → f T j - f S j = 0 by
      intro j jx nj
      have nd : j ∉ D := fun a => nj (mem_inter.mpr ⟨jx,a⟩)
      exact sub_eq_zero.mpr (same _ (by simp [key,T,nd])))]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := g) (show X ∩ D ⊆ D from inter_subset_right)
      (fun j _ _ => add_nonneg (r.mass _ _).1 (r.mass _ _).1))
    apply sum_le_sum
    intro j hj
    by_cases a : j ∈ S
    · rw [same j (by simp [key,T,a]),sub_self,abs_zero]
      exact add_nonneg (r.mass _ _).1 (r.mass _ _).1
    have b := (mem_inter.mp hj).2
    have h := (abs_sub _ _).trans (add_le_add (le T j) (le S j))
    simpa [W,key,T,a,b,g] using h
  have z : |r.den X T - r.den X S| ≤ r.total true D + r.total false D := by
    unfold den
    rw [add_sub_add_left_eq_sub]
    exact chg r.W (by intro A j; unfold W; rw [abs_of_nonneg ((r.mass (key A j) j).1)]) (by intro j h; simp [W,h])
  have y : |r.num X T k - r.num X S k| ≤ r.total true D + r.total false D := by
    unfold num
    rw [add_sub_add_left_eq_sub]
    exact chg (fun A j => r.V A j k) (fun _ j => r.moment _ j k) (by intro j h; simp [V,h])
  have pos (A) : 0 < r.den X A := by linarith [r.positive X A,r.bgpos]
  have eq (A) : r.read X A k * r.den X A = r.num X A k := div_mul_cancel₀ _ (pos A).ne'
  change |r.read X T k - r.read X S k| * r.den X T ≤ _
  rw [← abs_of_pos (pos T), ← abs_mul]
  rw [show (r.read X T k - r.read X S k)*r.den X T =
      r.num X T k - r.num X S k - r.read X S k * (r.den X T-r.den X S) by
      rw [← eq T,← eq S]; ring]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  linarith [mul_le_of_le_one_left (abs_nonneg (r.den X T - r.den X S)) (r.bounded X S k)]

lemma masked {e : ℝ} {j : ℕ} (k : Fin d)
    (x : r.w true j ≤ e/2 * r.den X (S ∪ {j}))
    (y : r.w false j ≤ e/2 * r.den X (S ∪ {j})) :
    |r.read X (S ∪ {j}) k - r.read X S k| ≤ 2*e := by
  have z := r.change X S {j} k
  simp only [total, sum_singleton] at z
  apply le_of_mul_le_mul_right _ (show 0 < r.den X (S ∪ {j}) by
    linarith [r.positive X (S ∪ {j}),r.bgpos])
  linarith
end Head
end Latest.Local

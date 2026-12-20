import Path
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
open Finset
namespace Latest.Geo

-- A bounded out-degree towards earlier vertices suffices, all degrees
-- towards later vertices can be arbitrary.
theorem color (N L : ℕ) (bad : ℕ → Finset ℕ) (bound : ∀ j < N, (bad j).card ≤ L) :
    ∃ c : ℕ → Fin (L+1), ∀ j < N, ∀ i < j, i ∈ bad j → c i ≠ c j := by
  induction N with
  | zero => exact ⟨fun _ => 0,by simp⟩
  | succ j ih =>
    obtain ⟨c,ok⟩ := ih (fun i hi => bound i (by omega))
    have sm : ((bad j).image c).card < (univ : Finset (Fin (L+1))).card := by
      simp only [card_univ,Fintype.card_fin]
      exact Nat.lt_succ_of_le (card_image_le.trans (bound _ (by omega)))
    obtain ⟨u,_,nu⟩ := exists_mem_notMem_of_card_lt_card sm
    refine ⟨fun i => if i=j then u else c i, ?_⟩
    intro k hk i hi h
    have nij : i ≠ j := by omega
    by_cases kj : k=j
    · subst k
      simp only [if_neg nij]
      exact fun g => nu (mem_image.mpr ⟨i,h,g⟩)
    · simp only [if_neg kj, if_neg nij]
      exact ok _ (by omega) i hi h

-- x and y are the projected query and key coordinates on a common chart.
-- The missing coordinate is constant on queries, hence cancels in this sum.
lemma pack {r n M : ℕ} (x y : Fin n → Fin r → ℝ)
    (cell : Fin n → Fin r → Fin M) (δ : ℝ)
    (cl : ∀ i j k, cell i k = cell j k →
       |(x i k + y i k) - (x j k + y j k)| ≤ δ)
    (sep : ∀ i j, j < i →
       (r:ℝ)*δ^2 < 4 * ∑ k, (x i k-x j k)*(y i k-y j k)) :
    n ≤ M^r := by
  have no (i j) (lt : j < i) (eq : cell i = cell j) : False := by
    apply (not_le.mpr (sep i j lt))
    rw [mul_sum]
    calc
      _ ≤ ∑ _k : Fin r, δ^2 := by
        apply sum_le_sum
        intro k _
        have h := abs_le.mp (cl i j k (congrFun eq k))
        linarith [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h.1),
          sq_nonneg ((x i k-x j k)-(y i k-y j k))]
      _ = _ := by simp
  have inj : Function.Injective cell := by
    intro i j h
    rcases lt_trichotomy i j with a|a|a
    · exact (no _ _ a h.symm).elim
    · exact a
    · exact (no _ _ a h).elim
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective cell inj

lemma normalize {R B K u v a b : ℝ} (hr : 1 ≤ R) (hb : 0 < B) (hk : 0 ≤ K)
    (hu : 0 < u) (hu' : u ≤ 1) (hv : 0 < v) (hv' : 1 ≤ R*v)
    (ha : (R*K+1)/B ≤ a) (ha' : -K/B ≤ b) : 1/B ≤ a/u + b/v := by
  have t : (R*K+1)/B ≤ a/u :=
    (le_div_iff₀ hu).mpr ((mul_le_of_le_one_right (by positivity) hu').trans ha)
  have z : -(R*K)/B ≤ b/v := by
    apply (le_div_iff₀ hv).mpr
    apply le_trans _ ha'
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_right hv' hk]) hb.le
  have eq : 1/B = (R*K+1)/B + -(R*K)/B := by ring
  linarith
#print axioms color
#print axioms normalize
#print axioms pack
end Latest.Geo

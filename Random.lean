import Charges
open Finset
namespace Latest.Hash

-- Accepted pivots may depend on the entire seed. All of them must work
-- for the same good seed. P contains every possible pivot for one input.
variable {α : Type} [DecidableEq α]
def clash (perm : α → ℕ → ℕ) (bins target j : ℕ) (s : α) :=
    perm s j % bins = perm s target % bins

open Classical in
theorem everyPivot (Ω : Finset α) (P I : Finset ℕ) (p target : ℕ)
    (perm : α → ℕ → ℕ) (bins : ℕ → ℕ) (_hp : p ∈ P)
    (divides : ∀ j ∈ P, bins p ∣ bins j) (pos : 0 < bins p)
    (per : ∀ i ∈ I, (Ω.filter (clash perm (bins p) target i)).card * bins p ≤ Ω.card)
    (load : 4*I.card ≤ bins p) :
    ∃ Bad ⊆ Ω, 4*Bad.card ≤ Ω.card ∧
      ∀ s ∈ Ω, s ∉ Bad → ∀ j ∈ P, ∀ i ∈ I, ¬ clash perm (bins j) target i s := by
  let D := fun i => Ω.filter (clash perm (bins p) target i)
  refine ⟨I.biUnion D,?_, Latest.isolate Ω I D (bins p) per load pos,?_⟩
  · intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hi).1
  intro s hs sn j hj i hi h
  apply sn
  have eq : perm s i ≡ perm s target [MOD bins j] := h
  exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hs,eq.of_dvd (divides j hj)⟩⟩

theorem permutationSingleton {β : Type} (σ : β → ℕ → ℕ)
    (inj : ∀ s, Function.Injective (σ s)) (m : ℕ)
    (sm : ∀ s i, i < m → σ s i < m)
    (target i : ℕ) (ti : target < m) (ii : i < m) (ne : i ≠ target) (s : β) :
    ¬ clash σ m target i s := by
  unfold clash
  rw [Nat.mod_eq_of_lt (sm s i ii),Nat.mod_eq_of_lt (sm s target ti)]
  exact fun h => ne (inj _ h)

-- Geometric tail of the second-round call budget.
theorem budget (n : ℕ) :
    (∑ j ∈ range n, ((1:ℝ)/2)^j) + 2*((1:ℝ)/2)^n = 2 := by
  induction n with
  | zero => norm_num
  | succ i ih => rw [sum_range_succ,pow_succ]; linarith

lemma bit {v r b : ℝ} (bg : 0 ≤ b) (hb : b ≤ 3) (h : -b ≤ r)
    (e : (128+r)/(256+b)-1/8 ≤ v) : 0 < v := by
  have p : (1:ℝ)/8 < (128+r)/(256+b) := (lt_div_iff₀ (by linarith)).mpr (by linarith)
  linarith

-- A single observation of relative error below one retains the sign.
lemma relative {v x : ℝ} (h : |v-x| < |x|) : 0 < v ↔ 0 < x := by
  by_cases q : 0 < x
  · rw [abs_of_pos q] at h
    exact iff_of_true (by linarith [(abs_lt.mp h).1]) q
  · rw [abs_of_nonpos (le_of_not_gt q)] at h
    exact iff_of_false (by linarith [(abs_lt.mp h).2]) q
#print axioms everyPivot
#print axioms permutationSingleton
#print axioms budget
#print axioms bit
#print axioms relative
end Latest.Hash

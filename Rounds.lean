import Budget
noncomputable section
open Finset
namespace Latest
variable {m H d : ℕ} {C e : ℝ} {α : Type}
def Good1 (e : ℝ) (a : Heads m H d C) (f : Reply H d → α) (y : ℕ → α) (i : ℕ) :=
  ∀ x, Near e x (replies a i) → f x = y i
def Good2 (e : ℝ) (a : Heads m H d C) (b : Reply H d → Heads m H d C)
    (f : Reply H d → Reply H d → α) (y : ℕ → α) (i : ℕ) :=
  ∀ x, Near e x (replies a i) → Good1 e (b x) (f x) y i
open Classical in
def hit (g : ℕ → Prop) (i : ℕ) : ℝ := if g i then 1 else 0
def edges (g : ℕ → Prop) (n : ℕ) := ∑ i ∈ range n, hit (fun j => g j ∧ g (j+1)) i
lemma edges0 (g) : edges g 0 = 0 := by simp [edges]
lemma edgesStep (g i) :
    edges g (i+1) = edges g i + hit (fun j => g j ∧ g (j+1)) i := sum_range_succ _ _

lemma oneStep (a : Heads m H d C) (f : Reply H d → α) {y : ℕ → α} {i}
    (he : 0 < e) (hi : i < m) (hy : y i ≠ y (i+1))
    (g : ℕ → Prop) (x0 : g i → Good1 e a f y i) (x1 : g (i+1) → Good1 e a f y (i+1)) :
    edges g (i+1) - edges g i ≤ T e a (i+1) - T e a i := by
  classical
  rw [edgesStep, add_sub_cancel_left]
  unfold hit
  split
  · rename_i hg
    apply bigStep a he hi
    intro h
    let z : Reply H d := fun j k => (replies a (i+1) j k + replies a i j k)/2
    have hz0 : Near e z (replies a i) := by
      intro j k
      dsimp [z]
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp (h j k)).1,(abs_le.mp (h j k)).2]
    have hz1 : Near e z (replies a (i+1)) := by
      intro j k
      dsimp [z]
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp (h j k)).1,(abs_le.mp (h j k)).2]
    exact hy ((x0 hg.1 z hz0).symm.trans (x1 hg.2 z hz1))
  · exact Tstep _ he _

theorem oneRound (a : Heads m H d C) (f : Reply H d → α) {y : ℕ → α}
    (hc : 0 ≤ C) (he : 0 < e) (hy : ∀ i < m, y i ≠ y (i+1)) :
    edges (Good1 e a f y) m ≤ bound C e H := by
  let g := Good1 e a f y
  have aux (i) (hi : i ≤ m) : edges g i ≤ T e a i - T e a 0 := by
    induction i with
    | zero => simp [edges0]
    | succ i ih =>
      have st := oneStep a f he hi (hy i hi) g id id
      linarith [ih (by omega)]
  exact (aux m le_rfl).trans (Tbound _ hc he (Nat.zero_le _) le_rfl)

theorem twoRound (a : Heads m H d C) (b : Reply H d → Heads m H d C)
    (f : Reply H d → Reply H d → α) {y : ℕ → α}
    (hc : 0 ≤ C) (he : 0 < e) (hy : ∀ i < m, y i ≠ y (i+1)) :
    edges (Good2 e a b f y) m ≤
      span C m H * ((bound C e H + 1)/e) + bound C e H := by
  classical
  let g := Good2 e a b f y
  let rate := (bound C e H + 1)/e
  have rp : 0 ≤ rate := by unfold rate bound K; positivity
  let u := fun j => T e (b (replies a j))
  have aux (i) (hi : i ≤ m) : ∃ j ≤ i, V a i - V a j ≤ e ∧
      edges g i ≤ (V a j - V a 0)*rate + (u j i - u j j) := by
    induction i with
    | zero => exact ⟨0,le_rfl,by linarith, by simp [edges0]⟩
    | succ i ih =>
      obtain ⟨j,hj,hv,hs⟩ := ih (by omega)
      by_cases v : V a (i+1) - V a j ≤ e
      · refine ⟨j, by omega,v,?_⟩
        have near (l) (jl : j ≤ l) (lm : l ≤ m) (vl : V a l - V a j ≤ e) :
            Near e (replies a j) (replies a l) := fun h k => (dist a jl lm h k).trans vl
        have z : edges g (i+1) - edges g i ≤ u j (i+1) - u j i :=
          oneStep _ (f (replies a j)) he hi (hy i hi) g
            (fun h => h _ (near i hj (by omega) hv))
            (fun h => h _ (near _ (by omega) hi v))
        linarith
      · refine ⟨i+1,le_rfl,by linarith,?_⟩
        have ut : u j i - u j j ≤ bound C e H := Tbound _ hc he (by omega) (by omega)
        have z := mul_le_mul_of_nonneg_right (le_of_not_ge v) rp
        have rt : e*rate = bound C e H + 1 := by unfold rate; field_simp
        have q : edges g (i+1) ≤ edges g i + 1 := by
          rw [edgesStep]
          unfold hit
          split <;> linarith
        linarith
  obtain ⟨j,hj,_,hs⟩ := aux m le_rfl
  have t : V a j ≤ V a m := by
    suffices ∀ l, j ≤ l → l ≤ m → V a j ≤ V a l from this m hj le_rfl
    intro l h hl
    induction l, h using Nat.le_induction with
    | base => exact le_rfl
    | succ i _ ih => exact (ih (by omega)).trans (Vstep a hl)
  exact hs.trans (add_le_add
    (mul_le_mul_of_nonneg_right ((sub_le_sub_right t _).trans (Vrange a)) rp)
    (Tbound _ hc he hj le_rfl))

lemma allEdges (g : ℕ → Prop) (hg : ∀ i ≤ m, g i) : edges g m = m := by
  classical
  induction m with
  | zero => simp [edges0]
  | succ i ih =>
    rw [edgesStep, ih (by intro j hj; exact hg _ (by omega))]
    simp [hit, hg i (by omega), hg (i+1) le_rfl]

theorem randomBound {s : ℕ} (g : Fin s → ℕ → Prop) (w : Fin s → ℝ)
    (hw : ∀ t, 0 ≤ w t) (tot : ∑ t, w t = 1)
    (success : ∀ i ≤ m, (2:ℝ)/3 ≤ ∑ t, w t * hit (g t) i)
    {B : ℝ} (eff : ∀ t, edges (g t) m ≤ B) : (m:ℝ)/3 ≤ B := by
  classical
  have aux (i) (hi : i ≤ m) : (i:ℝ)/3 ≤ ∑ t, w t * edges (g t) i := by
    induction i with
    | zero => simp [edges0]
    | succ i ih =>
      have z : (∑ t, w t * edges (g t) i) + (∑ t, w t * hit (g t) i) +
          (∑ t, w t * hit (g t) (i+1)) - (∑ t, w t) ≤ ∑ t, w t * edges (g t) (i+1) := by
        rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
        apply sum_le_sum
        intro t _
        rw [edgesStep]
        unfold hit
        by_cases a : g t i <;> by_cases b : g t (i+1) <;> simp [a,b] <;> linarith [hw t]
      push_cast
      linarith [ih (by omega),success i (by omega),success _ hi]
  apply (aux m le_rfl).trans
  calc
    _ ≤ ∑ t, w t * B := sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (eff t) (hw t))
    _ = _ := by rw [← sum_mul, tot, one_mul]

#print axioms oneRound
#print axioms twoRound
#print axioms randomBound
end Latest

import Rounds
noncomputable section
open Finset
namespace Latest
variable {H n : ℕ} {e C : ℝ}

-- A dummy of weight n and value -1. Real records have value +1.
-- k real records get weight 8n, every other real record has weight 1.
def signal (n k : ℕ) : ℝ := ((n:ℝ)-k+8*n*k-n)/(n-k+8*(n:ℝ)*k+n)
def accurate (e : ℝ) (n : ℕ) (k : ℕ) (z : ℝ) := |z - signal n k| ≤ e

lemma detect (hn : 0 < n) (he : e ≤ 1/8) {k : ℕ} {z : ℝ} (h : accurate e n k z) :
    1/2 < z ↔ 0 < k := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold accurate signal at h
  rcases abs_le.mp h with ⟨a,b⟩
  by_cases hk : 0 < k
  · have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have t : (k:ℝ) ≤ n*(k:ℝ) := by nlinarith
    have u : (n:ℝ) ≤ n*(k:ℝ) := by nlinarith
    have f : (5:ℝ)/8 < ((n:ℝ)-k+8*n*k-n)/(n-k+8*(n:ℝ)*k+n) := by
      apply (lt_div_iff₀ (by nlinarith)).mpr
      nlinarith
    exact iff_of_true (by linarith) hk
  · have : k = 0 := by omega
    subst k
    simp at b ⊢
    linarith

def chooseLast (H : ℕ) (z : ℕ → ℝ) : ℕ :=
  ((range H).filter fun i => 1/2 < z i).sup Nat.succ
def block (S : Finset ℕ) (H b : ℕ) := S.filter fun i => i/H = b
def cell (S : Finset ℕ) (H b j : ℕ) := (block S H b).filter fun i => i%H = j
def decode (H : ℕ) (a b : ℕ → ℝ) :=
  if chooseLast H a = 0 then 0 else (chooseLast H a - 1)*H + chooseLast H b
lemma picked {z : ℕ → ℝ} {u : ℕ} (hu : u < H) (h : 1/2 < z u)
    (hl : ∀ j < H, 1/2 < z j → j ≤ u) : chooseLast H z = u+1 := by
  unfold chooseLast
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    obtain ⟨jH,hz⟩ := mem_filter.mp hj
    exact Nat.succ_le_succ (hl _ (mem_range.mp jH) hz)
  · exact le_sup (f := Nat.succ) (mem_filter.mpr ⟨mem_range.mpr hu,h⟩)

theorem retrieve (hn : 0 < n) (hnH : n ≤ H*H) (he : e ≤ 1/8)
    (S : Finset ℕ) (hs : S ⊆ range n) (a b : ℕ → ℝ)
    (first : ∀ j < H, accurate e n (block S H j).card (a j))
    (second : ∀ j < H, accurate e n (cell S H (chooseLast H a - 1) j).card (b j)) :
    decode H a b = S.sup Nat.succ := by
  have hp : 0 < H := Nat.pos_of_ne_zero (by intro h; simp [h] at hnH; omega)
  have fa (j) (hj : j < H) := (detect hn he (first _ hj)).trans card_pos
  rcases S.eq_empty_or_nonempty with em|ne
  · subst S
    have f : chooseLast H a = 0 := by
      have t : (range H).filter (fun j => 1/2 < a j) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro j hj
        obtain ⟨jH,hz⟩ := mem_filter.mp hj
        have := (fa j (mem_range.mp jH)).mp hz
        simp [block] at this
      unfold chooseLast
      rw [t]
      rfl
    simp [decode,f]
  let u := S.max' ne
  have um : u ∈ S := max'_mem S ne
  have ul (j) (hj : j ∈ S) : j ≤ u := le_max' S j hj
  have uh : u / H < H := (Nat.div_lt_iff_lt_mul hp).mpr (lt_of_lt_of_le (mem_range.mp (hs um)) hnH)
  have v : chooseLast H a = u/H+1 := by
    apply picked uh
    · exact (fa _ uh).mpr ⟨u,mem_filter.mpr ⟨um,rfl⟩⟩
    intro j jH hz
    obtain ⟨i,hi⟩ := (fa j jH).mp hz
    obtain ⟨si,eq⟩ := mem_filter.mp hi
    exact eq ▸ Nat.div_le_div_right (ul i si)
  have fb (j) (hj : j < H) : 1/2 < b j ↔ (cell S H (u/H) j).Nonempty := by
    simpa [v] using (detect hn he (second _ hj)).trans card_pos
  have w : chooseLast H b = u%H+1 := by
    apply picked (Nat.mod_lt _ hp)
    · exact (fb _ (Nat.mod_lt _ hp)).mpr ⟨u,mem_filter.mpr ⟨mem_filter.mpr ⟨um,rfl⟩,rfl⟩⟩
    intro j jH hz
    obtain ⟨i,hi⟩ := (fb _ jH).mp hz
    obtain ⟨bi,eq⟩ := mem_filter.mp hi
    obtain ⟨si,di⟩ := mem_filter.mp bi
    have h := Nat.mod_add_div i H
    rw [di] at h
    have := Nat.mod_add_div u H
    have := ul i si
    omega
  have su : S.sup Nat.succ = u+1 := le_antisymm
    (Finset.sup_le fun i hi => Nat.succ_le_succ (ul i hi)) (le_sup (f := Nat.succ) um)
  simp [decode,v,w,su,Nat.mul_comm (u/H)]
  have := Nat.mod_add_div u H
  omega

theorem separation (hH : 0 < H) (he : 0 < e) (he' : e ≤ 1/8)
    (hc : 0 ≤ C) (gap : bound C e (2*H) < ↑(H*H/2 : ℕ) / (3:ℝ)) :
    (∀ (S : Finset ℕ), S ⊆ range (H*H) → ∀ a b : ℕ → ℝ,
       (∀ j < H, accurate e (H*H) (block S H j).card (a j)) →
       (∀ j < H, accurate e (H*H) (cell S H (chooseLast H a - 1) j).card (b j)) →
       decode H a b = S.sup Nat.succ) ∧
    (∀ {s d : ℕ} (w : Fin s → ℝ), (∀ t, 0 ≤ w t) → ∑ t, w t = 1 →
       ∀ (r : Fin s → Heads (H*H/2) (2*H) d C) (f : Fin s → Reply (2*H) d → ℕ),
       ¬ ∀ i ≤ H*H/2, (2:ℝ)/3 ≤ ∑ t, w t * hit (Good1 e (r t) (f t) id) i) := by
  refine ⟨retrieve (Nat.mul_pos hH hH) le_rfl he', ?_⟩
  intro s d w hw ht r f suc
  exact (not_le.mpr gap) (randomBound _ w hw ht suc
    (fun t => oneRound _ _ hc he (fun i _ => by simp)))

#print axioms retrieve
#print axioms separation
end Latest

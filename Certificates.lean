import Permutation
open Finset
namespace Latest.Hash
noncomputable section
variable {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
abbrev Permutation (α : Type) := Equiv.Perm α

def group (X : Finset α) (f : α → β) (σ : Permutation α) (u : β) :=
  X.filter (fun i => f (σ i) = u)
def report (dec : (γ → Bool) → α) (y : β → ℝ) (v : β → γ → ℝ) :=
  (univ.filter (fun u => -(1:ℝ)/6 < y u ∧ y u < 1/6)).image
    (fun u => dec (fun j => decide (0 < v u j)))
def Valid (X : Finset α) (code : α → γ → Bool) (f : α → β)
    (σ : Permutation α) (y : β → ℝ) (v : β → γ → ℝ) :=
  ∀ u, let S := group X f σ u
       let k := (S.card:ℝ)
       ∃ b : ℝ, 0 ≤ b ∧ b ≤ 3 ∧ |y u - (128*k+b-128)/(128*k+b+128)| ≤ 1/8 ∧
         (∀ i ∈ S, S.card = 1 → ∀ j, (128+(-b))/(256+b)-1/8 ≤
            if code i j then v u j else -v u j)

omit [Fintype α] [DecidableEq α] [Fintype β] in
lemma pass {X : Finset α} {code : α → γ → Bool} {f : α → β}
    {σ : Permutation α} {y : β → ℝ} {v : β → γ → ℝ}
    (valid : Valid X code f σ y v) (u : β) :
    (-(1:ℝ)/6 < y u ∧ y u < 1/6) ↔ (group X f σ u).card = 1 := by
  obtain ⟨b,hb,bl,err,_⟩ := valid u
  have nat (s : ℕ) : (s:ℝ) = 0 ∨ (s:ℝ) = 1 ∨ 2 ≤ (s:ℝ) := by
    have h : s = 0 ∨ s = 1 ∨ 2 ≤ s := by omega
    exact_mod_cast h
  simpa using Latest.singleton hb bl (nat _) err

omit [Fintype α] [DecidableEq α] [Fintype β] in
lemma readLabel {X : Finset α} {code : α → γ → Bool} {f : α → β}
    {σ : Permutation α} {y : β → ℝ} {v : β → γ → ℝ}
    (valid : Valid X code f σ y v) (dec : (γ → Bool) → α) (inv : ∀ i, dec (code i) = i)
    {i u} (hi : i ∈ group X f σ u) (one : (group X f σ u).card = 1) :
    dec (fun j => decide (0 < v u j)) = i := by
  obtain ⟨b,hb,bl,_,ne⟩ := valid u
  suffices (fun j => decide (0 < v u j)) = code i by rw [this,inv]
  funext j
  have h := bit hb bl (le_refl (-b)) (ne i hi one j)
  by_cases a : code i j = true
  · simp [a] at h ⊢
    exact h
  · simp [a] at h ⊢
    linarith

omit [Fintype α] in
theorem sound {X : Finset α} {code : α → γ → Bool} {f : α → β}
    {σ : Permutation α} {y : β → ℝ} {v : β → γ → ℝ}
    (valid : Valid X code f σ y v) (dec : (γ → Bool) → α) (inv : ∀ i, dec (code i) = i) :
    report dec y v ⊆ X := by
  intro i hi
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  have q := (pass valid u).mp (mem_filter.mp hu).2
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (group X f σ u).card by omega)
  rw [readLabel valid dec inv hj q]
  exact (mem_filter.mp hj).1

-- X is the set of active offsets at the last occupied level. f is the
-- coarsest admissible bucket map. Any pivot can choose a refinement g,
-- even depending on the permutation and previous errors.
theorem recover (X : Finset α) (t : α) (tx : t ∈ X)
    (code : α → γ → Bool) (dec : (γ → Bool) → α) (inv : ∀ i, dec (code i) = i)
    (f : α → β) (B : ℕ) (pos : 0 < B)
    (bal : ∀ z, (univ.filter (fun j => f j = z)).card*B ≤ Fintype.card α)
    (sparse : 4*(X.erase t).card ≤ B ∨ Function.Injective f) :
    ∃ bad : Finset (Permutation α), 4*bad.card ≤ Fintype.card (Permutation α) ∧
      ∀ σ ∉ bad, ∀ g : α → β, (∀ i j, g i = g j → f i = f j) →
        ∀ y v, Valid X code g σ y v → report dec y v ⊆ X ∧ t ∈ report dec y v := by
  let D := (X.erase t).biUnion (hits f t)
  refine ⟨D,?_,?_⟩
  · rcases sparse with h|h
    · exact (isolate (univ : Finset (Permutation α)) (X.erase t) (hits f t) B
        (fun i hi => by rw [card_univ]; exact balanced f (mem_erase.mp hi).1 B pos bal)
        h pos).trans (by simp)
    have em : D = ∅ := by
      apply eq_empty_of_forall_notMem
      intro σ hσ
      obtain ⟨i,hi,q⟩ := mem_biUnion.mp hσ
      exact (mem_erase.mp hi).1 (σ.injective (h (mem_filter.mp q).2)).symm
    simp [em]
  intro σ hs g ref y v valid
  refine ⟨sound valid dec inv,?_⟩
  let u := g (σ t)
  have tm : t ∈ group X g σ u := mem_filter.mpr ⟨tx,rfl⟩
  have eq : group X g σ u = {t} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr tm)
    intro j hj
    obtain ⟨jx,ju⟩ := mem_filter.mp hj
    apply mem_singleton.mpr
    by_contra bad
    exact hs (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨bad,jx⟩,
      mem_filter.mpr ⟨mem_univ σ,ref _ _ ju.symm⟩⟩)
  have one : (group X g σ u).card = 1 := by rw [eq,card_singleton]
  exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,(pass valid u).mpr one⟩,
    readLabel valid dec inv tm one⟩

#print axioms sound
#print axioms recover
end
end Latest.Hash

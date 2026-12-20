import Random
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
open Finset
namespace Latest.Hash
variable {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
def hits (f : α → β) (t i : α) :=
  univ.filter (fun σ : Equiv.Perm α => f (σ t) = f (σ i))

lemma swap_count (f : α → β) {t i j : α} (hi : i ≠ t) (hj : j ≠ t) :
    (hits f t i).card = (hits f t j).card := by
  let e := Equiv.swap i j
  have et : e t = t := Equiv.swap_apply_of_ne_of_ne hi.symm hj.symm
  have ej : e j = i := Equiv.swap_apply_right i j
  have ei : e i = j := Equiv.swap_apply_left i j
  apply card_bij' (fun σ _ => σ * e) (fun σ _ => σ * e)
  · intro σ h
    simp [hits, Equiv.Perm.mul_apply, et,ej] at h ⊢
    exact h
  · intro σ h
    simp [hits, Equiv.Perm.mul_apply, et,ei] at h ⊢
    exact h
  · intro σ _
    ext x
    simp [e]
  · intro σ _
    ext x
    simp [e]

-- A balanced bucket map on the permuted addresses.
theorem balanced (f : α → β) {t i : α} (hi : i ≠ t) (B : ℕ) (pos : 0 < B)
    (balance : ∀ z, (univ.filter (fun j => f j = z)).card*B ≤ Fintype.card α) :
    (hits f t i).card * B ≤ Fintype.card (Equiv.Perm α) := by
  let J := univ.erase t
  have jp : 0 < J.card := card_pos.mpr ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩⟩
  have jcard : J.card + 1 = Fintype.card α := by
    simpa [J] using card_erase_add_one (mem_univ t)
  have one (σ : Equiv.Perm α) :
      (J.filter (fun j => f (σ t) = f (σ j))).card * B ≤ J.card := by
    let Z := J.filter (fun j => f (σ t) = f (σ j))
    have nt : t ∉ Z := by simp [Z,J]
    have sub : (insert t Z).image σ ⊆ univ.filter (fun j => f j = f (σ t)) := by
      intro j hj
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rcases mem_insert.mp hu with eq|v
      · rw [eq]
      · exact (mem_filter.mp v).2.symm
    have card := (Nat.mul_le_mul_right B (card_le_card sub)).trans (balance _)
    rw [card_image_of_injective _ σ.injective,card_insert_of_notMem nt,Nat.add_mul,one_mul] at card
    change Z.card * B ≤ _
    omega
  apply Nat.le_of_mul_le_mul_left _ jp
  calc
    _ = (∑ j ∈ J, (hits f t j).card) * B := by
      rw [← Nat.mul_assoc]
      congr 1
      rw [← smul_eq_mul,← sum_const]
      exact sum_congr rfl (fun j hj => swap_count f hi (mem_erase.mp hj).1)
    _ = (∑ σ : Equiv.Perm α, (J.filter (fun j => f (σ t) = f (σ j))).card) * B := by
      simp only [hits,card_filter]
      rw [sum_comm]
    _ ≤ ∑ _σ : Equiv.Perm α, J.card := by
      rw [sum_mul]
      exact sum_le_sum fun σ _ => one σ
    _ = _ := by simp [Nat.mul_comm]
#print axioms balanced
end Latest.Hash

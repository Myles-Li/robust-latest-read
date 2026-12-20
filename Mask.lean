import Path
open Finset
namespace Latest
namespace Greedy
variable {H : ℕ}
def before (A : Finset ℕ) (j : ℕ) := A.filter fun i => i < j
def early (L : ℕ) (A : Finset ℕ) := A.filter fun j => (before A j).card < L
def late (L : ℕ) (A : Finset ℕ) := A.filter fun j => (A.filter fun i => j < i).card < L
lemma early_le (L) (A : Finset ℕ) : (early L A).card ≤ L := by
  rcases (early L A).eq_empty_or_nonempty with h|h
  · simp [h]
  let j := (early L A).max' h
  have jm : j ∈ early L A := max'_mem _ _
  have s : early L A ⊆ insert j (before A j) := by
    intro i hi
    have lt : i ≤ j := le_max' _ i hi
    exact mem_insert.mpr (or_iff_not_imp_left.mpr fun ne =>
      mem_filter.mpr ⟨(mem_filter.mp hi).1, lt_of_le_of_ne lt ne⟩)
  have a : (before A j).card < L := (mem_filter.mp jm).2
  exact (card_le_card s).trans ((card_insert_le _ _).trans a)
lemma late_le (L) (A : Finset ℕ) : (late L A).card ≤ L := by
  rcases (late L A).eq_empty_or_nonempty with h|h
  · simp [h]
  let j := (late L A).min' h
  have jm : j ∈ late L A := min'_mem _ _
  have s : late L A ⊆ insert j (A.filter fun i => j < i) := by
    intro i hi
    have lt : j ≤ i := min'_le _ i hi
    exact mem_insert.mpr (or_iff_not_imp_left.mpr fun ne =>
      mem_filter.mpr ⟨(mem_filter.mp hi).1, lt_of_le_of_ne lt (Ne.symm ne)⟩)
  have a : (A.filter fun i => j < i).card < L := (mem_filter.mp jm).2
  exact (card_le_card s).trans ((card_insert_le _ _).trans a)

variable (A : Fin H → Finset ℕ) (L t : ℕ)
def value (S : Finset ℕ) := ∑ h, min L (S ∩ A h).card
def live (S : Finset ℕ) (j : ℕ) :=
  univ.filter fun h => j ∈ A h ∧ ((before S j) ∩ A h).card < L

lemma gain (S : Finset ℕ) (j : ℕ) (low : ∀ i ∈ S, i < j) :
    value A L S + (live A L S j).card ≤ value A L (insert j S) := by
  have bs : before S j = S := filter_true_of_mem low
  unfold value live
  rw [bs,card_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro h _
  split
  · rename_i hh
    have id : insert j S ∩ A h = insert j (S ∩ A h) := by ext; simp; grind
    have nj : j ∉ S ∩ A h := fun q => (lt_irrefl j) (low j (mem_inter.mp q).1)
    rw [id,card_insert_of_notMem nj]
    omega
  · have s : S ∩ A h ⊆ insert j S ∩ A h := inter_subset_inter (subset_insert _ _) (Subset.refl _)
    simpa using min_le_min_left L (card_le_card s)

theorem scan (X : Finset ℕ) :
    ∃ S ⊆ X, S.card*t ≤ value A L S ∧ ∀ j ∈ X, j ∉ S → (live A L S j).card < t := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with em|ne
    · subst X
      exact ⟨∅,Subset.refl _,by simp,by simp⟩
    let j := X.max' ne
    have jm : j ∈ X := max'_mem _ _
    obtain ⟨S,ss,sz,h⟩ := ih (X.erase j) (erase_ssubset jm)
    have sub := ss.trans (erase_subset _ _)
    have low (i) (hi : i ∈ S) : i < j :=
      lt_of_le_of_ne (le_max' _ _ (sub hi)) (mem_erase.mp (ss hi)).1
    by_cases small : (live A L S j).card < t
    · refine ⟨S,sub,sz,?_⟩
      intro k hk kn
      by_cases eq : k = j
      · rwa [eq]
      exact h k (mem_erase.mpr ⟨eq,hk⟩) kn
    refine ⟨insert j S,insert_subset jm sub,?_,?_⟩
    · rw [card_insert_of_notMem (show j ∉ S from fun q => lt_irrefl j (low j q)), Nat.add_mul,one_mul]
      exact (Nat.add_le_add sz (le_of_not_gt small)).trans (gain A L S j low)
    intro k hk kn
    have kj : k ≠ j := fun q => kn (mem_insert.mpr (Or.inl q))
    have kj' : k < j := lt_of_le_of_ne (le_max' _ _ hk) kj
    have eq : before (insert j S) k = before S k := by ext; simp [before]; grind
    unfold live
    rw [eq]
    exact h k (mem_erase.mpr ⟨kj,hk⟩) (fun q => kn (mem_insert.mpr (Or.inr q)))

theorem mask (B : Fin H → Finset ℕ) (X : Finset ℕ) (tpos : 0 < t)
    (sub : ∀ h, A h ⊆ X)
    (size : H*L/t + H*L + H*L < X.card) :
    ∃ j ∈ X, ∃ R ⊆ before X j, R.card ≤ H*L/t + t*L ∧
      (∀ h, j ∈ A h → L ≤ (R ∩ A h).card) ∧
      (∀ h, j ∈ B h → L ≤ ((B h).filter fun i => j < i).card) := by
  classical
  obtain ⟨S,ss,sz,ok⟩ := scan A L t X
  have sc : S.card ≤ H*L/t := by
    apply (Nat.le_div_iff_mul_le tpos).mpr
    exact sz.trans ((sum_le_sum (s := univ) (fun h _ => min_le_left L (S ∩ A h).card)).trans
      (by simp))
  let E := univ.biUnion fun h => early L (A h)
  let F := univ.biUnion fun h => late L (B h)
  have ec : E.card ≤ H*L := card_biUnion_le.trans
    ((sum_le_sum fun h _ => early_le L (A h)).trans (by simp))
  have fc : F.card ≤ H*L := card_biUnion_le.trans
    ((sum_le_sum fun h _ => late_le L (B h)).trans (by simp))
  have nx : ¬ X ⊆ S ∪ E ∪ F := by
    intro h
    have u := (card_le_card h).trans (card_union_le (S ∪ E) F)
    have v := card_union_le S E
    omega
  obtain ⟨j,jx,nj⟩ := not_subset.mp nx
  simp only [mem_union,not_or] at nj
  let U := live A L S j
  have u : U.card < t := ok j jx nj.1.1
  have get (h) (hh : h ∈ U) : ∃ D ⊆ before (A h) j, D.card = L := by
    have m := (mem_filter.mp hh).2.1
    have l : L ≤ (before (A h) j).card :=
      le_of_not_gt (fun z => nj.1.2 (mem_biUnion.mpr ⟨h,mem_univ _,mem_filter.mpr ⟨m,z⟩⟩))
    exact Finset.exists_subset_card_eq l
  choose! D ds dc using get
  let R := before S j ∪ U.biUnion D
  refine ⟨j,jx,R,?_,?_,?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with a|a
    · exact mem_filter.mpr ⟨ss (mem_filter.mp a).1,(mem_filter.mp a).2⟩
    obtain ⟨h,hh,v⟩ := mem_biUnion.mp a
    obtain ⟨ii,ij⟩ := mem_filter.mp (ds h hh v)
    exact mem_filter.mpr ⟨sub h ii,ij⟩
  · have a : (before S j).card ≤ H*L/t := (card_filter_le _ _).trans sc
    have b : (U.biUnion D).card ≤ t*L := by
      apply card_biUnion_le.trans
      calc
        _ = ∑ _h ∈ U, L := sum_congr rfl dc
        _ = U.card*L := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ u.le
    exact (card_union_le _ _).trans (Nat.add_le_add a b)
  · intro h hm
    by_cases hU : h ∈ U
    · rw [← dc h hU]
      apply card_le_card
      intro i hi
      exact mem_inter.mpr ⟨mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨h,hU,hi⟩)),
        (mem_filter.mp (ds h hU hi)).1⟩
    have l : L ≤ (before S j ∩ A h).card :=
      le_of_not_gt (fun z => hU (mem_filter.mpr ⟨mem_univ _,hm,z⟩))
    exact l.trans (card_le_card (inter_subset_inter subset_union_left (Subset.refl _)))
  · intro h hm
    exact le_of_not_gt (fun z => nj.2 (mem_biUnion.mpr ⟨h,mem_univ _,mem_filter.mpr ⟨hm,z⟩⟩))
#print axioms mask
end Greedy
end Latest

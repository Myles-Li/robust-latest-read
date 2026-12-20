import Mask
import Local
import Budget
noncomputable section
namespace Latest.Local
open Finset
open Head Greedy
variable {d N H : ℕ} {C e : ℝ}

-- Second round accepts any fixed set of local heads. The history outside X
-- is absorbed into each head's background. Earlier matches will be chosen
-- from U. All other slots of X start inactive.
def heavy (U : Finset ℕ) (e : ℝ) (r : Head d C) (a : Bool) :=
  U.filter (fun j => e/2 < r.w a j)
def obs (b : Fin H → Head d C) (X S : Finset ℕ) : Reply H d :=
  fun h => (b h).read X S

lemma swamp (r : Head d C) (he : 0 < e) (S X U : Finset ℕ) (su : U ⊆ X)
    (a : Bool) {j L : ℕ} (hl : C ≤ (e/2)*((L:ℝ)*(e/2)))
    (live : j ∈ heavy U e r a → ∃ D ⊆ heavy U e r a, L ≤ D.card ∧ ∀ i ∈ D, key S i = a)
    (ju : j ∈ U) : r.w a j ≤ e/2 * r.den X S := by
  have ep : 0 < e/2 := by linarith
  by_cases h : e/2 < r.w a j
  · obtain ⟨D,ds,sz,st⟩ := live (mem_filter.mpr ⟨ju,h⟩)
    apply (r.mass a j).2.trans
    apply hl.trans
    apply mul_le_mul_of_nonneg_left _ ep.le
    calc
      _ ≤ D.card*(e/2) := mul_le_mul_of_nonneg_right (by exact_mod_cast sz) ep.le
      _ = ∑ _i ∈ D, e/2 := by simp
      _ ≤ ∑ i ∈ D, r.W S i := by
        apply sum_le_sum
        intro i hi
        unfold W
        rw [st i hi]
        exact (mem_filter.mp (ds hi)).2.le
      _ ≤ ∑ i ∈ X, r.W S i := sum_le_sum_of_subset_of_nonneg
        (fun _ hi => su (mem_filter.mp (ds hi)).1) (fun i _ _ => (r.mass _ i).1)
      _ ≤ _ := le_add_of_nonneg_left (by linarith [r.bgpos])
  · exact (le_of_not_gt h).trans (le_mul_of_one_le_right ep.le (r.bgpos.trans (r.positive X S)))

theorem second (b : Fin H → Head d C) (he : 0 < e) {X U : Finset ℕ} (su : U ⊆ X)
    (L t : ℕ) (ht : 0 < t) (hl : C ≤ (e/2)*((L:ℝ)*(e/2)))
    (sz : H*L/t + H*L + H*L < U.card) :
    ∃ j ∈ U, ∃ R ⊆ before U j, R.card ≤ H*L/t + t*L ∧
      Near (2*e) (obs b X (R ∪ {j})) (obs b X R) := by
  obtain ⟨j,ju,R,rs,rc,h1,h0⟩ := mask (fun h => heavy U e (b h) true) L t
    (fun h => heavy U e (b h) false) U ht (fun _ => filter_subset _ _) sz
  refine ⟨j,ju,R,rs,rc,?_⟩
  intro h k
  apply Head.masked
  · apply swamp _ he _ _ _ su _ hl _ ju
    intro hj
    refine ⟨R ∩ heavy U e (b h) true,inter_subset_right,h1 h hj,?_⟩
    intro i hi
    simp [key,(mem_inter.mp hi).1]
  · apply swamp _ he _ _ _ su _ hl _ ju
    intro hj
    refine ⟨(heavy U e (b h) false).filter (fun i => j < i),filter_subset _ _,h0 h hj,?_⟩
    intro i hi
    have ji : j < i := (mem_filter.mp hi).2
    have nr : i ∉ R := fun q => (not_lt.mpr ji.le) (mem_filter.mp (rs q)).2
    simp [key,nr,ne_of_gt ji]

def Correct (a : Fin H → Head d C) (b : Reply H d → Fin H → Head d C)
    (f : Reply H d → Reply H d → ℕ) (e : ℝ) (X S : Finset ℕ) :=
  ∀ x, Near e x (obs a X S) → ∀ z, Near e z (obs (b x) X S) → f x z = S.sup Nat.succ

theorem impossible (a : Fin H → Head d C) (b : Reply H d → Fin H → Head d C)
    (f : Reply H d → Reply H d → ℕ) (he : 0 < e) {X U : Finset ℕ} (su : U ⊆ X)
    (L t : ℕ) (ht : 0 < t) (hl : C ≤ (e/2)*((L:ℝ)*(e/2)))
    (sz : H*L/t + H*L + H*L < U.card)
    (hide : ∀ S ⊆ U, S.card ≤ H*L/t + t*L + 1 → Near e (obs a X ∅) (obs a X S)) :
    ¬ ∀ S ⊆ X, Correct a b f e X S := by
  let x := obs a X ∅
  obtain ⟨j,ju,R,rs,rc,hh⟩ := second (b x) he su L t ht hl sz
  have ru : R ⊆ U := rs.trans (filter_subset _ _)
  have uu : R ∪ {j} ⊆ U := union_subset ru (singleton_subset_iff.mpr ju)
  let y := obs (b x) X (R ∪ {j})
  let v := obs (b x) X R
  let z : Reply H d := fun h k => (y h k + v h k)/2
  have mid : Near e z y ∧ Near e z v := by
    constructor <;> intro h k <;> have g : |y h k - v h k| ≤ 2*e := hh h k <;>
      dsimp only [z] <;> rw [abs_le] <;> constructor <;> linarith [(abs_le.mp g).1,(abs_le.mp g).2]
  intro ok
  have cu : (R ∪ {j}).card ≤ H*L/t + t*L + 1 :=
    (card_union_le _ _).trans (by simpa using rc)
  have a1 := ok _ (uu.trans su) x (hide _ uu cu) z mid.1
  have a0 := ok _ (ru.trans su) x (hide _ ru (by omega)) z mid.2
  have p : R.sup Nat.succ ≤ j := Finset.sup_le fun i hi => (mem_filter.mp (rs hi)).2
  have q : j+1 ≤ (R ∪ {j}).sup Nat.succ := le_sup (f := Nat.succ) (by simp)
  omega

-- First-round isolation given a small total of exceptional coordinates.
def bad (X : Finset ℕ) (u : ℝ) (r : Head d C) :=
  X.filter (fun i => u*r.bg < r.w true i ∨ u*r.bg < r.w false i)
def good (X : Finset ℕ) (u : ℝ) (a : Fin H → Head d C) :=
  X \ (univ.biUnion (fun h => bad X u (a h)))

lemma hidden (a : Fin H → Head d C) {X S : Finset ℕ} {u : ℝ}
    (he : 0 < e) (s : S ⊆ good X u a) (small : 4*S.card*u ≤ e) :
    Near e (obs a X ∅) (obs a X S) := by
  intro h k
  let r := a h
  have b (t : Bool) : r.total t S ≤ S.card*(u*r.bg) := by
    calc
      _ ≤ ∑ _i ∈ S, u*r.bg := by
        apply sum_le_sum
        intro i hi
        obtain ⟨ix,ng⟩ := mem_sdiff.mp (s hi)
        have nh : i ∉ bad X u r := fun g => ng (mem_biUnion.mpr ⟨h,mem_univ _,g⟩)
        apply le_of_not_gt
        intro gt
        apply nh
        exact mem_filter.mpr ⟨ix,by cases t <;> simp [gt]⟩
      _ = _ := by simp
  have u1 := r.change X ∅ S k
  rw [empty_union] at u1
  change |r.read X ∅ k - r.read X S k| ≤ e
  rw [abs_sub_comm]
  apply le_of_mul_le_mul_right _ (by linarith [r.bgpos,r.positive X S] : 0 < r.den X S)
  linarith [b true,b false,mul_le_mul_of_nonneg_right small (by linarith [r.bgpos] : 0 ≤ r.bg),
    mul_le_mul_of_nonneg_left (r.positive X S) he.le]

#print axioms second
#print axioms impossible
#print axioms hidden
end Latest.Local

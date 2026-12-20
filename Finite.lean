import Std
namespace Latest.Finite
-- The common denominator of w_i is D. All inequalities are integral.
def D : Nat := 32^31
def w (i : Nat) := 250*25^(31-i)*32^i
def mass (j : Nat) : Nat := D + ((List.range (j+1)).map w).sum
def neg (j : Nat) : Nat :=
  (if 8 ≤ j then w (j-8) else 0) + (if 24 ≤ j then w (j-24) else 0)
def check (i : Nat) : Bool :=
  decide (D + 1025*w i ≤ 256*1024*D ∧
    53*mass i < 500*w i ∧
    (if i < 16 then 47 else 92)*mass i + 500*neg i < 500*w i ∧
    (16 ≤ i → 125*w (i-16) < 12*(D+w (i-16)+w (8*(i/8)))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem cyclic (i : Nat) (hi : i < 32) : check i = true := by
  have test : (List.range 32).all check = true := by decide +kernel
  exact List.all_eq_true.mp test i (List.mem_range.mpr hi)

-- The 63rd heavy hit would require 8^62 < 7^63 * 512.
theorem ceiling : 7^63 * 512 ≤ (8:Nat)^62 ∧ 8^61 < 7^62*512 ∧
    2*62*256 < 32768 := by decide +kernel
#print axioms cyclic
#print axioms ceiling
end Latest.Finite

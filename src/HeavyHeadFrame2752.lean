import HeavyGuardRates2752
import Uniform2752InteriorBandFrameTable

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BandSites Columns
namespace Late
structure View where
  t : Slot
  rev : Bool
  s : ℤ

namespace View
variable (f : View)

def offset (b : Site) := b.role.date - f.t.val
def residue (b : Site) := coord f.rev f.s (f.offset b) b
def Shows (a : Site) (x : Arc) :=
  a.role = .first f.t ⟨x.1.val,by omega⟩ ∧
  same (orient f.rev f.s a.point.val x.1.val) (1024+x.2.val)

def guard (b : Site) := decide (b.role = .guard)

def Window (b : Site) :=
  (if guard b then 9 else 10) ≤ f.offset b ∧ f.offset b ≤ 19

variable {f} {a b : Site} {x : Arc}

theorem Shows.edge (p : f.Shows a x) (nz : excess a b ≠ 0) :
    f.Window b ∧ Hit (f.offset b) (f.residue b) x ∧
      excess a b = (raw (f.offset b) x : ℚ) := by
  have own : a.role.root = some f.t := by rw [p.1,Role.root]
  obtain ⟨_,lo,hi⟩ := donor_window own nz
  have window : f.Window b := by
    simp only [Window,guard,decide_eq_true_eq,offset]
    omega
  have yes : Eligible a b := by
    by_contra bad
    exact nz (by rw [excess,if_neg bad])
  rw [excess,if_pos yes]
  obtain ⟨l,r,_,reach⟩ := yes
  have date : a.role.date = f.t.val + 1 + x.1.val := by rw [p.1,Role.date]
  have eq : b.role.date-a.role.date = f.offset b-1-x.1.val := by unfold offset; omega
  have lag : f.offset b ≤ x.1.val + 11 := by unfold offset; omega
  have pos : x.1.val + 2 ≤ f.offset b := by unfold offset; omega
  refine ⟨window,⟨lag,?_⟩,?_⟩
  · rw [eq] at reach
    have e := transfer p.2 reach
    rw [show x.1.val+(f.offset b-1-x.1.val) = f.offset b-1 by omega,
      show f.offset b-1-x.1.val = (f.offset b-2-x.1.val)+1 by omega] at e
    obtain ⟨z,h,k,g⟩ := lift e
    exact ⟨z,by unfold left; linarith,by unfold right; linarith,g⟩
  rw [show 11-(b.role.date-a.role.date) = 12+x.1.val-f.offset b by omega,raw,
    Nat.cast_sub (Nat.one_le_pow _ _ (by decide)),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
end View

end Late
#print axioms Late.View.Shows.edge
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct

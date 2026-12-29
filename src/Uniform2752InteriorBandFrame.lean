import Uniform2752InteriorBandTripleCaps
import Uniform2752InteriorBandPhysicalColumn

/-! A physical nonzero edge determines the interval used by the
direct table, and its numerator is the corresponding raw price. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

open BandSites Columns
noncomputable section

structure Frame where
  t : Slot
  early : t.val ≤ 27
  rev : Bool
  s : ℤ

namespace Frame

variable (f : Frame)

def offset (b : Site) := b.role.date - f.t.val
def residue (b : Site) := coord f.rev f.s (f.offset b) b
def Allowed (b : Site) := f.offset b = 10 → 1536 ≤ f.residue b

def Shows (a : Site) (x : Arc) :=
  a.role = .first f.t ⟨x.1.val,by omega⟩ ∧
  same (orient f.rev f.s a.point.val x.1.val) (1024+x.2.val)

variable {f} {a b : Site} {x : Arc}

theorem Shows.edge (p : f.Shows a x) (nz : excess a b ≠ 0) :
    10 ≤ f.offset b ∧ Hit (f.offset b) (f.residue b) x ∧
      excess a b = (raw (f.offset b) x : ℚ) := by
  have own : a.role.root = some f.t := by rw [p.1,Role.root]
  have lo : f.t.val + 10 ≤ b.role.date := by
    have e := (donor_window own nz).2.1
    split at e
    · rename_i guard
      rw [guard,Role.date]
      have := f.early
      omega
    exact e
  have ten : 10 ≤ f.offset b := by unfold offset; omega
  have yes : Eligible a b := by
    by_contra bad
    exact nz (by rw [excess,if_neg bad])
  rw [excess,if_pos yes]
  obtain ⟨l,r,_,reach⟩ := yes
  have date : a.role.date = f.t.val + 1 + x.1.val := by rw [p.1,Role.date]
  have eq : b.role.date-a.role.date = f.offset b-1-x.1.val := by unfold offset;omega
  have lag : f.offset b ≤ x.1.val + 11 := by unfold offset;omega
  refine ⟨ten,hit_of_reaches ten lag ?_,?_⟩
  · rw [eq] at reach
    have e := transfer p.2 reach
    rw [show x.1.val+(f.offset b-1-x.1.val) = f.offset b-1 by omega] at e
    exact e
  rw [show 11-(b.role.date-a.role.date) = 12+x.1.val-f.offset b by omega,raw,
    Nat.cast_sub (Nat.one_le_pow _ _ (by decide)),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]

theorem Allowed.range (h : f.Allowed b) (eq : f.offset b = 10) :
    1536 ≤ f.residue b ∧ f.residue b ≤ 2048 := by
  refine ⟨h eq,?_⟩
  unfold residue coord
  omega

#print axioms Shows.edge
end Frame
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct

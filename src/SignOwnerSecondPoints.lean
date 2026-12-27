import SignOwnerPair
import SignOwnerMenuStorage
import SignMenuPoints
import SignMenuSelectedHalf

/-! Statement and proofs; built by the lead before landing.

The two preserved quarter pointers of a half of the menu of owner `o` are kept by the steps that
follow the first return. The link word of the half lies in the menu range, below `0x101000`: the
increment of the second visit keeps it, and the owner menu call of another owner keeps it, since
its menu range is disjoint from the range of the owner it fills. -/
namespace Alias29.U2752.Signer.MenuMiss
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

theorem links_nat {o i k : Nat} (ho : o < 64) (hi : i < 2) (hk : k < 25) :
    (links o i k).toNat = menu o + 64 * (20 + 25 * i + k) + 48 := by
  have e48 : (w 48).toNat = 48 := by decide
  have hn : (half o i k).toNat = menu o + 64 * (20 + 25 * i + k) := by
    unfold half w
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    unfold menu
    omega
  rw [links, BitVec.toNat_add, e48, hn, Nat.mod_eq_of_lt]
  unfold menu
  omega

theorem Points.keep_away {o i k : Nat} {s t : MachineState} {x y : Word} (ho : o < 64)
    (hi : i < 2) (hk : k < 25) (p : Points o i k s x y)
    (away : ∀ z : Word, (z.toNat < 0x101000 ∨ 0x103000 ≤ z.toNat) → t.getMem z = s.getMem z) :
    Points o i k t x y := by
  have ln := links_nat ho hi hk
  have same := away (links o i k) (Or.inl (by unfold menu at ln; omega))
  unfold Points
  rw [same]
  exact p

#print axioms links_nat
#print axioms Points.keep_away
end Alias29.U2752.Signer.MenuMiss

namespace Alias29.U2752.Signer.OwnerMenu
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Scan Scan.Stores OwnerTip
set_option autoImplicit false

theorem Result.points_other {s u t : MachineState} {pc : Word} {f a n : Nat} {q : Hash}
    (r : Result q s u t pc f a n) (e : Entry s pc f a n) {o i k : Nat} {x y : Word}
    (ho : o < 64) (hi : i < 2) (hk : k < 25) (ne : o ≠ read s (f + 40))
    (p : MenuMiss.Points o i k s x y) : MenuMiss.Points o i k t x y := by
  have ln := MenuMiss.links_nat ho hi hk
  have same := r.other e ho ne (MenuMiss.links o i k)
    (by unfold MenuMiss.menu at ln ⊢; omega) (by unfold MenuMiss.menu at ln ⊢; omega)
  unfold MenuMiss.Points
  rw [same]
  exact p

#print axioms Result.points_other
end Alias29.U2752.Signer.OwnerMenu

namespace Alias29.U2752.Signer.Scan.Stores.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open OwnerTip
set_option autoImplicit false

theorem SecondVisit.points {h : Height} {s t : MachineState} (a : SecondVisit h s t)
    {o i k : Nat} {x y : Word} (ho : o < 64) (hi : i < 2) (hk : k < 25)
    (p : MenuMiss.Points o i k s x y) : MenuMiss.Points o i k t x y :=
  p.keep_away ho hi hk a.toIncrement.outside

theorem SecondVisit.points_after {h : Height} {q : Hash} {s t u w : MachineState}
    (a : SecondVisit h s t)
    (out : OwnerMenu.Result q t w u h.tip h.secondFrame h.secondList 0)
    {o i k : Nat} {x y : Word} (ho : o < 64) (hi : i < 2) (hk : k < 25)
    (ne : o ≠ read t (h.secondFrame + 40)) (p : MenuMiss.Points o i k s x y) :
    MenuMiss.Points o i k u x y :=
  out.points_other a.entry ho hi hk ne (a.points ho hi hk p)

#print axioms SecondVisit.points
#print axioms SecondVisit.points_after
end Alias29.U2752.Signer.Scan.Stores.Owner

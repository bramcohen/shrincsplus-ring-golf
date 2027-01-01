import SignLogCapChildCache2752
import SignLogCapChildPayload2752
import OwnerMenu2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Storage and the tip case". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.MenuChain (Triple load)
open Signer.Scan.Stores
open Signer.OwnerMenu (args reply)
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
set_option autoImplicit false

def tipWords (position owner : Word) (l r : Triple) : Nat → Word
  | 0 => (l.hi <<< (40 : Nat)) ||| (r.hi <<< (41 : Nat)) ||| 1280
  | 1 => position ||| (owner <<< (48 : Nat))
  | 2 => l.lo
  | 3 => l.mid
  | 4 => r.lo
  | 5 => r.mid
  | _ => 0

theorem words_eq (s : MachineState) (g : Cached.Args) (l r : Word) :
    Cached.words s g l r =
      tipWords (s.getMem 4320) g.owner (load s l) (load s r) := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | _+6 => rfl

def tipValue (q : Hash) (entry : MachineState) (o k₀ k₁ : Nat) :=
  decoded (q (mkQuery 1 (by decide) (tipWords (entry.getMem 4320) (BitVec.ofNat 64 o)
    (halfValue q entry o 0 k₀).1 (halfValue q entry o 1 k₁).1)))

theorem tip_eq {q : Hash} {entry s u : MachineState} {f a n o k₀ k₁ : Nat} {x y : Word}
    (pos : u.getMem 4320 = entry.getMem 4320) (owner : (args s f a n).owner = BitVec.ofNat 64 o)
    (left : Certified u (Cached.ptr (args s f a n) s 0) (halfValue q entry o 0 k₀) x)
    (right : Certified u (Cached.ptr (args s f a n) s 1) (halfValue q entry o 1 k₁) y) :
    decoded (reply q s u f a n) = tipValue q entry o k₀ k₁ := by
  unfold reply Signer.Scan.Stores.Menu.rootRequest Cached.query
  rw [words_eq,pos,owner,left.1,right.1]
  rfl

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert

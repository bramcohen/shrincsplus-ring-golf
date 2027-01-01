import MenuChainRun2752
import SignMenuMiss2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Storage and the tip case". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.MenuChain (Triple load walk absorb pairTag spec Ready Done Path)
open Signer.MenuMiss (row serial parent nonce header degree)
set_option autoImplicit false

def chain (q : Hash) (hdr : Word) (base d n : Nat) (x y : Triple) :=
  walk q hdr base d 7 (absorb q hdr (pairTag base n) x y)

def quarterValue (q : Hash) (entry : MachineState) (o b e k : Nat) :=
  chain q (header entry) (serial o b e) (degree entry 1) (nonce entry k e)
    (load entry (row o b e)) (load entry (row o b e + 32))

def halfValue (q : Hash) (entry : MachineState) (o b k : Nat) :=
  chain q (header entry) (parent o b) (degree entry 0) 0
    (quarterValue q entry o b 0 k).1 (quarterValue q entry o b 1 k).1

variable {s t entry : MachineState} {hdr dest : Word} {base d n : Nat}
  {x y : Triple} {q : Hash}

theorem spec_eq (left : load s (s.getReg .x6) = x) (right : load s (s.getReg .x7) = y) :
    spec q s hdr base d n = chain q hdr base d n x y := by
  rw [← left, ← right]
  rfl

theorem cold (r : Ready s hdr base d n dest)
    (left : load s (s.getReg .x6) = x) (right : load s (s.getReg .x7) = y) :
    ∃ u, Path q s 243 8 259 u ∧ Done s u hdr dest (chain q hdr base d n x y) := by
  rw [← spec_eq left right]
  exact Signer.MenuChain.run q r

theorem coldQuarter (o b e k : Nat)
    (r : Ready s (header entry) (serial o b e) (degree entry 1) (nonce entry k e) dest)
    (left : load s (s.getReg .x6) = load entry (row o b e))
    (right : load s (s.getReg .x7) = load entry (row o b e + 32)) :
    ∃ u, Path q s 243 8 259 u ∧ Done s u (header entry) dest (quarterValue q entry o b e k) :=
  cold r left right

theorem coldHalf (o b k : Nat)
    (r : Ready s (header entry) (parent o b) (degree entry 0) 0 dest)
    (left : load s (s.getReg .x6) = (quarterValue q entry o b 0 k).1)
    (right : load s (s.getReg .x7) = (quarterValue q entry o b 1 k).1) :
    ∃ u, Path q s 243 8 259 u ∧ Done s u (header entry) dest (halfValue q entry o b k) :=
  cold r left right

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert

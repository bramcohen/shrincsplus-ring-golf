import SignLogCapSeekSuspend2752
import MenuChainSpec2752

/-! Cache and record equations (without Trees) and the actual twin flags of the S11 owner
seek invariant: docs/reduction/SignLogSeekInvariant2752.md on bramcohen/astra-w18-seek (cf959cc9fa), verbatim. -/
set_option autoImplicit false

namespace Alias29.U2752.LogHeads.Bucket.Site.S11
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree)
open Signer.MenuChain (Triple load)
open ShrincsGolfCandidate.S2795.Wire (mkQuery)

def quarter (o b e a : Nat) := w (0x80000+8192*o+64*(5*(2*b+e)+a))
def half (o b k : Nat) := w (0x80000+8192*o+64*(20+25*b+k))
def chainVal (h : Hash) (u : M) (base d a : Nat) (x y : Triple) :=
  let z := (u.getMem 4320 <<< (8 : Nat)) ||| 231
  Signer.MenuChain.walk h z base d 7
    (Signer.MenuChain.absorb h z (Signer.MenuChain.pairTag base a) x y)
def qval (h : Hash) (u : M) (o b e a : Nat) :=
  let r := 4*o+2*b+e
  let x := w (0x44000+64*r)
  chainVal h u (2^26+256+r*2^14) (byteAt u 5121) a
    (load u x) (load u (x+32))
def hval (h : Hash) (u : M) (o b k : Nat) :=
  let q := fun e => (qval h u o b e (idx u k e)).1
  chainVal h u (256+o*2^15+b*2^14) (byteAt u 5120) 0 (q 0) (q 1)
def hot (s : M) (x : Word) := s.getMem (x+56) ≠ 0
def holdsVal (s : M) (x : Word) (v : Triple × Triple) :=
  load s x = v.1 ∧ load s (x+24) = v.2
def Cache (l : Tree) (h : Hash) (u s : M) :=
  ∀ o < 2^height l, ∀ b < 2,
    (∀ e < 2, ∀ a < 5, let x := quarter o b e a;
      hot s x → rd s (x+48) = w a ∧ holdsVal s x (qval h u o b e a)) ∧
    (∀ k < 25, let x := half o b k;
      hot s x → holdsVal s x (hval h u o b k) ∧
        ∀ e < 2, let y := quarter o b e (idx u k e);
          rd s (x+w (48+4*e)) = y ∧ hot s y)

def digest (h : Hash) (a b c d e f : Word) :=
  let z := h (mkQuery 1 le_rfl (fun (i : Nat) => match i with
    | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | _ => 0))
  z.toNat % 2^120 + 2^120 * ((z.extractLsb' 128 64).toNat % 131)
def valueAt (s : M) (x : Word) :=
  (s.getMem x).toNat + 2^64 * (s.getMem (x+8)).toNat
def tipEq (h : Hash) (u s : M) (o j : Nat) (x : Word) :=
  let v := fun b => (hval h u o b (idx u j b)).1
  let a := v 0
  let b := v 1
  (∀ c < 2, let y := half o c (idx u j c);
    rd s (x+w (16+4*c)) = y ∧ hot s y) ∧
  valueAt s x = digest h (0x500 ||| (a.hi <<< (40 : Nat)) ||| (b.hi <<< (41 : Nat)))
    (u.getMem 4320 ||| w (o*2^48)) a.lo a.mid b.lo b.mid
def joinEq (l : Tree) (h : Hash) (u s : M) (n : Counts) (i j : Nat) :=
  ∃ a < n (2*i), ∃ b < n (2*i+1),
    linked l s i j (a,b) ∧ agrees l s i (a,b) = true ∧
    let x := slot l (2*i) a
    let y := slot l (2*i+1) b
    valueAt s (slot l i j) = digest h (hdr l i) (u.getMem 4320)
      (s.getMem x) (s.getMem (x+8)) (s.getMem y) (s.getMem (y+8))
def duplicateAt (l : Tree) (s : M) (n : Counts) (i j : Nat) :=
  ∃ a < n i, a ≠ j ∧ valueAt s (slot l i a) = valueAt s (slot l i j)
def decideTwin (l : Tree) (s : M) (n : Counts) (i j : Nat) :=
  (List.range (n i)).any (fun a =>
    a != j && valueAt s (slot l i a) == valueAt s (slot l i j))
def Twins (l : Tree) (n : Counts) (s : M) :=
  (∀ i, node l i → ∀ j < n i,
    if i < 4 then ¬ duplicateAt l s n i j
    else rd s (slot l i j+28) =
      (if decideTwin l s n i j then 1 else 0)) ∧
  (s.getReg .x26 = 0 ∨ s.getReg .x26 = 1) ∧
  (s.getReg .x26 = 1 ↔ ∃ i, node l i ∧ 4 ≤ i ∧
    ∃ j < n i, duplicateAt l s n i j)

end Alias29.U2752.LogHeads.Bucket.Site.S11

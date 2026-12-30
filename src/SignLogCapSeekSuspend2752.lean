import SignLogCapSeekLayout2752

/-! Suspension on finite arrays, and the stack-hole predicates, of the S11 owner seek
invariant: docs/reduction/SignLogSeekInvariant2752.md on bramcohen/astra-w18-seek (cf959cc9fa), verbatim. -/
set_option autoImplicit false

namespace Alias29.U2752.LogHeads.Bucket.Site.S11
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree)

def tag (l : Tree) (s : M) (i j : Nat) := rd s (slot l i j+24)
def opp (i t : Nat) := 2*i+1-t%2
def widthAt (t : Nat) := (t+1)/2
def orient (t r : Nat) : Nat × Nat :=
  if t%2 = 0 then (t/2,r) else (r,t/2)
def agrees (l : Tree) (s : M) (i : Nat) (ab : Nat × Nat) :=
  tag l s (2*i) ab.1 == tag l s (2*i+1) ab.2
def batch (l : Tree) (s : M) (i t r : Nat) :=
  ((List.range r).map (orient t)).filter (agrees l s i)
def emitted (l : Tree) (s : M) (i t r : Nat) :=
  (List.range t).flatMap (fun a => batch l s i a (widthAt a)) ++
    batch l s i t r
def sizes (n : Counts) (i k : Nat) :=
  n (2*i) = (k+1)/2 ∧ n (2*i+1) = k/2
def linked (l : Tree) (s : M) (i j : Nat) (ab : Nat × Nat) :=
  rd s (slot l i j+16) = slot l (2*i) ab.1 ∧
  rd s (slot l i j+20) = slot l (2*i+1) ab.2
def matchesAt (l : Tree) (s : M) (n : Counts) (i t r : Nat) :=
  let es := emitted l s i t r
  es.length = n i ∧ ∀ j ab, es[j]? = some ab → linked l s i j ab
def parked (l : Tree) (s : M) (n : Counts) (i : Nat) :=
  (n i = 0 ∧ sizes n i 0 ∧ rd s (fr i+24) = 0 ∧ rd s (fr i+28) = 0) ∨
  ∃ t r : Nat, sizes n i (t+1) ∧ r < widthAt t ∧
    agrees l s i (orient t r) = true ∧
    rd s (fr i+24) = w t ∧ rd s (fr i+28) = slot l (opp i t) (r+1) ∧
    matchesAt l s n i t (r+1)
def Suspended (l : Tree) (n : Counts) (s : M) :=
  ∀ i, node l i → n i ≤ cap l i ∧ rd s (fr i+4) = slot l i (n i) ∧
    (i < 2^height l → parked l s n i)

def waiting (l : Tree) (s : M) (n : Counts) (i t : Nat) :=
  sizes n i t ∧ matchesAt l s n i t 0 ∧
  rd s (fr i+24) = w t ∧ rd s (fr i+28) = 0
def scanning (l : Tree) (s : M) (n : Counts) (i t r : Nat) :=
  sizes n i (t+1) ∧ matchesAt l s n i t r ∧ r ≤ widthAt t ∧
  rd s (fr i+24) = w t ∧
  s.getReg .x16 = slot l (opp i t) r ∧
  s.getReg .x20 = slot l (2*i+t%2) (t/2) ∧
  s.getReg .x22 = slot l (opp i t) (widthAt t)

def entries (l : Tree) (n : Counts) (i : Nat) :=
  (List.range (n i)).map (slot l i)
def chainAt (l : Tree) (s : M) (n : Counts) (i : Nat) (z : Word) :=
  (entries l n i).filter (fun q => rd s (q+24) == z)

end Alias29.U2752.LogHeads.Bucket.Site.S11

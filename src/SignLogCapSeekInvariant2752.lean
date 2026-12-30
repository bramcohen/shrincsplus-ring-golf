import SignLogCapSeekCache2752
import SignLogCapForest2752
import SignLogCapFixed2752
import SignLogCapTreeFrame2752
import SignLogCapTailWord2752
import SignLogCapBucket2752
import SignLogHeadChain2752
import SignLogCapTree2752
import MenuChainSpec2752
import SignOwnerFields
import SignReveal
import SignOwnerSources
import SignHT0Return
import SignLogOwnerOrdered2752

/-! The physical owner seek invariant J for S11: Ports, Installed, Choices, Suspended,
Banks, Cache, Trees and Twins (the address layout, suspension, cache and twin blocks are in SignLogCapSeekLayout2752, SignLogCapSeekSuspend2752 and SignLogCapSeekCache2752); the stack-hole predicates waiting and scanning; the move
propositions; and J, Offer and resume_move. Definitions only, transcribed verbatim
from the Lean blocks of docs/reduction/SignLogSeekInvariant2752.md on
bramcohen/astra-w18-seek (cf959cc9fa). The proofs of the move propositions come in
later modules. -/
set_option autoImplicit false

namespace Alias29.U2752.LogHeads.Bucket.Site.S11
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree regs count query)
open Signer.Scan.Stores.OwnerOffer.Callback (Done Resume)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Signer.MenuChain (Triple load)
open ShrincsGolfCandidate.S2795.Wire (mkQuery)

def Ports (s : M) : Prop :=
  s.getReg .x2 = 0x18d0 ∧ s.getReg .x27 = 131 ∧
  s.getReg .x5 = 0 ∧ s.getReg .x10 = 0x2000 ∧
  s.getReg .x11 = 64 ∧ s.getReg .x12 = 0x2040 ∧
  s.getMem 0x2008 = s.getMem 4320 ∧ s.getMem 0x100008 = s.getMem 4320

def Installed (l : Tree) (u s : M) : Prop :=
  Pool (area l) ∧ s.getMem 4320 = u.getMem 4320 ∧
  s.getMem 5120 = u.getMem 5120 ∧
  byteAt u 5120 ≤ 7 ∧ byteAt u 5121 ≤ 7 ∧
  (∀ j < 1233, byteAt u (0xffb400+j) < 25) ∧
  (∀ j < 25, ∀ b < 2, idx u j b < 5) ∧
  (∀ q : Word, (0x44000 ≤ q.toNat ∧ q.toNat < 0x48000) ∨
      (0xffb400 ≤ q.toNat ∧ q.toNat < 0xffb8d8) →
      s.getMem q = u.getMem q) ∧
  ∀ i, 1 ≤ i → i < 2^(height l+1) →
    rd s (fr i) = slot l i 0 ∧ rd s (fr i+8) = lim l i ∧
    rd s (fr i+12) = w (md l i) ∧ rd s (fr i+20) = fr (i/2) ∧
    (if i < 2^height l then
       rd s (fr i+16) = fr (2*i) ∧ s.getMem (fr i+32) = hdr l i
     else rd s (fr i+16) = 0 ∧ rd s (fr i+40) = w (i-2^height l))

open Signer.Scan
def Choices (s : M) : Prop :=
  ∀ j d, (OwnerCodec.bytes (Reveal.lowerValue s (OwnerFinish.bank j d))).toNat
    < 2^121 * 131

def entries (l : Tree) (n : Counts) (i : Nat) :=
  (List.range (n i)).map (slot l i)
def chainAt (l : Tree) (s : M) (n : Counts) (i : Nat) (z : Word) :=
  (entries l n i).filter (fun q => rd s (q+24) == z)
def Banks (l : Tree) (p : Place) (n : Counts) (k : Nat) (s : M) :=
  sizes n 1 k ∧ ∀ b : Bool,
    let i := if b then 2 else 3
    ∃ (xs : List RowLabel) (ds : Fin 128 → Word),
      List.Forall₂ (Record s) (entries l n i) xs ∧
      Planted (area l) l p s b xs (lim l i)
        (fun z => chainAt l s n i (w z.val)) ds ∧
      ∀ z : Fin 128, (chainAt l s n i (w z.val)).length ≤ 256

def Trees (l : Tree) (h : Hash) (u : M) (n : Counts) (s : M) :=
  ∀ i, node l i → ∀ j < n i,
    let x := slot l i j
    let d := height l - Nat.log2 i
    EntryTree s d x ∧ Allocated (area l) s d x ∧
    tag l s i j = w (valueAt s x % md l (i/2)) ∧
    (if i < 2^height l then joinEq l h u s n i j
     else tipEq h u s (i-2^height l) j x)

def Keep (s t : M) :=
  Fixed s t ∧
  (∀ q : Word, 0x101000 ≤ q.toNat → q ≠ 0x101058 → t.getMem q = s.getMem q) ∧
  (∀ q : Word, 0x44000 ≤ q.toNat → q.toNat < 0x48000 → t.getMem q = s.getMem q) ∧
  t.getMem 0x100008 = s.getMem 0x100008 ∧ t.getReg .x26 = s.getReg .x26

def ports_move (s t : M) : Prop :=
  Ports s → Keep s t →
  t.getReg .x2 = s.getReg .x2 → t.getReg .x27 = s.getReg .x27 →
  t.getReg .x5 = 0 → t.getReg .x10 = 0x2000 →
  t.getReg .x11 = 64 → t.getReg .x12 = 0x2040 →
  t.getMem 0x2008 = s.getMem 0x100008 → Ports t
def installed_move (l : Tree) (u s t : M) : Prop :=
  Installed l u s → Keep s t → Installed l u t
def suspended_move (l : Tree) (n : Counts) (s t : M) : Prop :=
  Suspended l n s → Keep s t → Suspended l n t
def banks_move (l : Tree) (p : Place) (n : Counts) (k : Nat) (s t : M) : Prop :=
  Pool (area l) → Banks l p n k s → Keep s t → Banks l p n k t
def cache_move (l : Tree) (h : Hash) (u s t : M) : Prop :=
  Cache l h u s → Keep s t → Cache l h u t
def trees_move (l : Tree) (h : Hash) (u : M) (n : Counts) (s t : M) : Prop :=
  Pool (area l) → Suspended l n s → Trees l h u n s → Keep s t → Trees l h u n t
def twins_move (l : Tree) (n : Counts) (s t : M) : Prop :=
  Suspended l n s → Twins l n s → Keep s t → Twins l n t

def supplier (l : Tree) (k : Nat) := slot l (2+k%2) (k/2)
def peers (l : Tree) (n : Counts) (k : Nat) (s : M) :=
  chainAt l s n (3-k%2) (rd s (supplier l k+24))
def consumed (l : Tree) (n : Counts) (k : Nat) (s : M) (q : Word) :=
  k < 24500 ∧ q ∈ peers l n k s ∧ rd s (fr 1+28) = q+28
def phase (l : Tree) (p : Place) (n : Counts) (k : Nat) (s : M) :=
  (k ≤ 24500 ∧ rd s (fr 1+28) = 0 ∧ Banks l p n k s) ∨
  (Banks l p n (k+1) s ∧ ∃ q, consumed l n k s q)
def core (l : Tree) (h : Hash) (u : M) (n : Counts) (k : Nat) (s : M) :=
  Ports s ∧ Installed l u s ∧ Choices s ∧ Suspended l n s ∧
  Cache l h u s ∧ Trees l h u n s ∧ Twins l n s ∧
  s.getReg .x4 = fr 1 ∧ s.getReg .x6 = fr 1 ∧ s.getReg .x7 = 0 ∧
  s.getReg .x3 = 0x100000 ∧ s.getMem 0x100000 = l.link ∧
  count s ≠ 0 ∧ Signer.OfferZero.Table s ∧ rd s (fr 1+24) = w k
def J (W : M → Prop) (l : Tree) (p : Place) (h : Hash) (u s : M) :=
  W s ∧ s.pc = l.seek ∧ ∃ n k, core l h u n k s ∧ phase l p n k s
def Offer (W : M → Prop) (l : Tree) (p : Place) (h : Hash) (u s : M) :=
  W s ∧ LogCap.OwnerPass.Ready l s ∧
  ∃ n k q, core l h u n k s ∧ Banks l p n (k+1) s ∧ consumed l n k s q ∧
    (s.getReg .x17,s.getReg .x18) =
      (if k%2 = 0 then (supplier l k,q) else (q,supplier l k))
def resume_move (W : M → Prop) (l : Tree) (p : Place) (h : Hash) (u s t : M) : Prop :=
  Offer W l p h u s → Done l s t (h (query s)) → Resume l s t →
  W t → J W l p h u t

end Alias29.U2752.LogHeads.Bucket.Site.S11

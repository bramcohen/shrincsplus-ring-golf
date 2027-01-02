import SignOwnerPath
import SignOpening
import SignPackValue

/-! Compute the field list from the successful owner return. The path
replaces two limbs per field. The opening replaces entire records and
one nonce limb, preserving every unused word in memory. -/
namespace Alias29.U2752.Signer.Scan.OwnerCodec
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3 (dst)
open OwnerPath (Height height top)
open Lower (Pairs)
open Reveal (atN atN_nat)
open Reveal.Opening (Row)
open PackValue (addr triple)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

def tip (r : Nat) (p : Pairs) (s : MachineState) :=
  s.setReg .x17 (OwnerPath.chosen r 0 p)

/-- The last path step supplies field 144, the first step supplies
field 143 + height. The unused third word is a real input. -/
def pathField (l : Height) (r : Nat) (p : Pairs) (s : MachineState) (i : Nat) : BitVec 192 :=
  if 144 ≤ i ∧ i < 144 + height l then
    let q := 143 + height l - i
    let v := OwnerPath.record l r q (top l - q) p s
    s.getMem (addr i + 16) ++ (v.2 ++ v.1)
  else triple s.mem i

def bytes (v : Reveal.Record) : BitVec 192 := v.third ++ (v.second ++ v.first)

/-- The opening writes these values, keeping the other fields intact. -/
def replacement (s : MachineState) (i : Nat) : Option (BitVec 192) :=
  if i = 2 then some (bytes (Reveal.Opening.record s (Row.half.sibling s (s.getReg .x17))))
  else if i = 3 then some (bytes (Reveal.Opening.record s
    (Row.quarter.sibling s (Reveal.Opening.half s))))
  else if i = 138 then some (s.getMem 0x70d00 ++ (s.getMem 0x70cf8 ++
    (s.getWord32 (Reveal.Opening.quarter s+48)).zeroExtend 64))
  else if 48 ≤ i ∧ i < 69 then
    some (bytes (Reveal.lowerValue s (Reveal.Zero.mark s (i-48))))
  else none

def fields (l : Height) (r : Nat) (p : Pairs) (s : MachineState) : List Nat :=
  (List.range 180).map fun i =>
    ((replacement (tip r p s) i).getD (pathField l r p s i)).toNat

variable {s t : MachineState} {r k i : Nat} {l : Height} {p : Pairs}

private theorem addr_nat (hi : i < 180) : (addr i).toNat = 0x70000 + 24*i :=
  atN_nat (by omega)

private theorem limb {a : Word} (hi : i < 180) (ha : a.toNat ≤ 16) :
    (addr i + a).toNat = 0x70000 + 24*i + a.toNat := by
  rw [BitVec.toNat_add, addr_nat hi, Nat.mod_eq_of_lt (by omega)]

private def cat (z : Word) (x : Word × Word) : BitVec 192 :=
  z ++ (x.2 ++ x.1)

private theorem read (s : MachineState) (i : Nat) :
    triple s.mem i = cat (s.getMem (addr i+16)) (s.getMem (addr i),s.getMem (addr i+8)) := rfl

private theorem outside {n : Nat} (room : k+n ≤ 38) (hi : i < 180) :
    OwnerPath.Untouched k n (addr i+16) := by
  intro j hj
  have c := limb (a := 16) hi (by decide)
  rw [show (16:Word).toNat = 16 from rfl] at c
  have pos := OwnerPath.dst_nat (k := k+j+1) (by omega)
  constructor
  · intro bad; rw [bad,pos] at c; clear bad pos; omega
  · have limit : 0x710e0 - 24*(k+j+1) + 8 < 2^64 := by omega
    intro bad
    rw [bad,BitVec.toNat_add,pos,show (8:Word).toNat = 8 from rfl,
      Nat.mod_eq_of_lt limit] at c
    clear bad pos
    omega

theorem pad (out : OwnerPath.Output l r k p s t) (room : k + height l ≤ 38)
    (hi : i < 180) : t.getMem (addr i+16) = s.getMem (addr i+16) := by
  apply out.frame _ _ (outside room hi)
  have a := limb (a := 16) hi (by decide)
  intro e
  rw [e,show (0x1908:Word).toNat = 0x1908 from rfl] at a
  clear e
  omega

private theorem old (out : OwnerPath.Output l r k p s t) (count : k + height l = 36)
    (hi : i < 180) (skip : ¬(144 ≤ i ∧ i < 144+height l)) (a : Word) (ha : a.toNat ≤ 8) :
    t.getMem (addr i+a) = s.getMem (addr i+a) := by
  have b := limb hi (show a.toNat ≤ 16 by omega)
  apply out.frame
  · intro e
    rw [e,show (0x1908:Word).toNat = 0x1908 from rfl] at b
    clear e
    omega
  apply OwnerPath.untouched_of_outside (by omega)
  rw [OwnerPath.dst_nat (by omega),OwnerPath.dst_nat (by omega),b]
  omega

private theorem slot (count : k + height l = 36) (inside : 144 ≤ i ∧ i < 144 + height l) :
    let q := 143+height l-i
    q ≤ top l ∧ dst (k+q+1) = addr i := by
  dsimp only
  constructor
  · unfold height at *
    omega
  · rw [← BitVec.toNat_inj,OwnerPath.dst_nat (by omega),addr_nat (by
      have hl := (OwnerPath.bound l).2
      unfold height at inside
      omega)]
    omega

theorem afterPath (out : OwnerPath.Output l r k p s t) (count : k + height l = 36)
    (hi : i < 180) : triple t.mem i = pathField l r p s i := by
  rw [read t,pad out (by omega) hi,pathField]
  split
  · rename_i inside
    obtain ⟨hq,eq⟩ := slot count inside
    have row := out.strip _ hq
    rw [eq,Nat.zero_add] at row
    exact congrArg (cat (s.getMem (addr i+16))) row
  · rename_i skip
    have low := old out count hi skip 0 (by decide)
    rw [show addr i + 0 = addr i from BitVec.add_zero _] at low
    rw [low,old out count hi skip 8 (by decide),read s]

private theorem written {v : Reveal.Record} (w : Reveal.Written t (0x70000+24*i) v) :
    triple t.mem i = bytes v := by
  rw [read t]
  rw [show addr i+16 = atN (0x70000+24*i+16) from Reveal.plus _ 16,
    show addr i+8 = atN (0x70000+24*i+8) from Reveal.plus _ 8,
    show addr i = atN (0x70000+24*i) from rfl,w.1,w.2.1,w.2.2]
  rfl

theorem afterOpening (out : Reveal.Opening.PackedInput s t) (hi : i < 180) :
    triple t.mem i = (replacement s i).getD (triple s.mem i) := by
  unfold replacement
  split
  · subst i; exact written out.siblingH
  split
  · subst i; exact written out.siblingQ
  split
  · subst i
    change cat (t.getMem 0x70d00) (t.getMem 0x70cf0,t.getMem 0x70cf8) = _
    rw [out.frame 0x70d00 (by decide) (by decide) (by decide),
      out.frame 0x70cf8 (by decide) (by decide) (by decide),out.nonce]
    rfl
  split
  · rename_i marks
    apply written
    rw [show 0x70000+24*i = 0x70480+24*(i-48) by omega]
    exact out.marks _ (by omega)
  · have same (z : Word) (h : z.toNat = 0 ∨ z.toNat = 8 ∨ z.toNat = 16) :
        t.getMem (addr i+z) = s.getMem (addr i+z) := by
      have a := limb (a := z) hi (by omega)
      refine out.frame _ (by omega) (by omega) ?_
      intro e
      have eq : (addr i+z).toNat = 0x70cf0 := congrArg BitVec.toNat e
      clear e
      omega
    have low : t.getMem (addr i) = s.getMem (addr i) := by
      simpa only [show addr i + 0 = addr i from BitVec.add_zero _] using same 0 (by decide)
    rw [read t]
    rw [same 16 (by decide),same 8 (by decide),low]
    rfl

end Alias29.U2752.Signer.Scan.OwnerCodec

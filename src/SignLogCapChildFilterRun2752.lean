import SignLogCapChildFilter2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket (Record)
open Alias29.U2752.LogHeads.Bucket.Site (Pool ChildReady ControlMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open TopSeek (loc word)
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {l : OwnerOffer.Tree} {entry s t u : MachineState} {j n k m i : Nat}
  {x y : RowLabel} {ys rest : List RowLabel} {P : Word → Prop} {hdr pos : Word}

theorem keepRecord {z : Word} (hi : j < 64)
    (mem : ∀ v, v ≠ framePtr j+24 → u.getMem v = s.getMem v)
    (held : Held P s i z) (recZ : Record s z x) : Record u z x := by
  have lo := held.1.basic.1.1
  have upper := held.1.basic.1.2.1
  have eq := frame_nat (j := j) (by omega)
  have small : (framePtr j+24).toNat < 0x104000 := by
    have off : (24 : Word).toNat = 24 := rfl
    rw [BitVec.toNat_add_of_lt (by omega)]
    omega
  have off : (8 : Word).toNat = 8 := rfl
  have high := BitVec.toNat_add_of_lt (show z.toNat + (8 : Word).toNat < 2^64 by omega)
  unfold Record
  rw [mem z (by intro e; rw [← e] at small; omega),
    mem (z+8) (by intro e; rw [← e] at small; omega)]
  exact recZ

theorem AtRow.filteredHit (a : AtRow (siteHeight l) s t j n k) (b : Row s j n k)
    (h : Hash) (deep : 1 < j) (tags : Tagged s j n k m x ys)
    (head : ys.filter (sameTag m x) = y :: rest)
    (pool : Pool P) (ready : ChildReady s) (fr : Frozen entry s) (cache : CacheOK h entry s)
    (header : s.getMem (framePtr j+32) = hdr) (position : s.getMem 0x2008 = pos)
    (draw : Held P s i (drawn s j n)) (active : Record s (drawn s j n) x)
    (peer : ∀ p (hp : p < ys.length), Held P s i (partner s j n (k+p)) ∧
      Record s (partner s j n (k+p)) ys[p]) :
    ∃ u r, r < ys.length ∧ (ys.drop (r+1)).filter (sameTag m x) = rest ∧
      Prefix SignerLog.image h ownerStop t u (4*r+22) ∧ u.pc = loc l.seek 90 ∧
      u.getReg .x4 = framePtr j ∧ word u (framePtr j) 24 = atByte n ∧
      word u (framePtr j) 28 = partner s j n (k+r+1) ∧
      ChildReady u ∧ Frozen entry u ∧ CacheOK h entry u ∧ ControlMemory s u ∧
      Held P u i (u.getReg .x17) ∧ Held P u i (u.getReg .x18) ∧
      (∀ z, z ≠ framePtr j+24 → u.getMem z = s.getMem z) ∧
      RegsPreserved (.x1 :: TopSeek.scratch) s u ∧
      Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.decoded (h (OwnerMatched.request u)) =
        joinValue h hdr pos (if n%2 = 0 then (x,y) else (y,x)) := by
  obtain ⟨r,hr,e,lt,skip,matchEq,tail⟩ := tags.hit head
  obtain ⟨other,data⟩ := peer r hr
  rw [e] at data
  obtain ⟨u,run,pc,node,step,cur,ru,fu,cu,ctrl,left,right,lo,hi,mem,regs⟩ :=
    a.logHit b h deep lt skip matchEq pool ready fr cache draw other
  have one := keepRecord b.high mem draw active
  have two := keepRecord b.high mem other data
  have hd : TopHash.header u = hdr := by
    rw [TopHash.header,node,mem _ (by intro eq; exact absurd (add_left_cancel eq) (by decide))]
    exact header
  have posEq : u.getMem 0x2008 = pos := by
    rw [mem _ (by
      intro eq
      have bound := b.high
      have addr := frame_nat (j := j) (by omega)
      have off : (24 : Word).toNat = 24 := rfl
      have val := congrArg BitVec.toNat eq
      rw [BitVec.toNat_add_of_lt (by omega)] at val
      change 0x2008 = _ at val
      omega)]
    exact position
  refine ⟨u,r,hr,tail,run,pc,node,step,cur,ru,fu,cu,ctrl,left,right,mem,regs,?_⟩
  split_ifs at lo hi ⊢
  · exact pairValue h hd posEq (by rw [lo]; exact one) (by rw [hi]; exact two)
  · exact pairValue h hd posEq (by rw [lo]; exact two) (by rw [hi]; exact one)

end Alias29.U2752.Signer.Scan.Stores.Owner.Lazy

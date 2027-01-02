import SignLogCapChildAfter2752
import SignLogCapChildTipHeld2752
import SignLogCapPairReload2752

namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 20000
set_option maxHeartbeats 1900000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Tree)
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open TopSeek (loc current label stateAddr)
variable {l : Tree} {s t u : MachineState} {n : Nat}

variable {P : Word → Prop} {entry : MachineState} {w : Word} {i : Nat}

theorem RowWrite.fixed (row : RowWrite s t w) (lo : 0x101000 ≤ (s.getReg .x4).toNat)
    (hi : (s.getReg .x4).toNat < 0x103000) : Fixed s t := by
  intro z hz
  apply row.keep
  intro eq
  have off : (24 : Word).toNat = 24 := rfl
  unfold fixedAddr at hz
  rw [eq,stateAddr,BitVec.toNat_add_of_lt (by omega)] at hz
  omega

theorem RowWrite.stable (row : RowWrite s t w) (lo : 0x101000 ≤ (s.getReg .x4).toNat)
    (hi : (s.getReg .x4).toNat < 0x103000) (fr : Frozen entry s) :
    Frozen entry t ∧ ControlMemory s t := by
  have keep (z : Word) (hz : z.toNat ≤ 0x100010 ∨ 0x104000 ≤ z.toNat) : t.getMem z = s.getMem z := by
    apply row.keep
    intro eq
    have off : (24 : Word).toNat = 24 := rfl
    rw [eq,stateAddr,BitVec.toNat_add_of_lt (by omega)] at hz
    omega
  exact ⟨fun z hz => (keep z (by omega)).trans (fr z hz),
    fun z hz => keep z (by rcases hz with h|h|h|h|rfl|rfl <;> first | decide | omega)⟩

theorem RowStart.hitHeld (r : RowStart l s) (h : Hash)
    (no : Bypassed s n) (p : Available s n)
    (eq : label s (current s) = label s (TopSeek.slot s n))
    (lo : 0x101000 ≤ (s.getReg .x4).toNat) (hi : (s.getReg .x4).toNat < 0x103000)
    (pool : Pool P) (ready : ChildReady s) (fr : Frozen entry s) (cache : CacheOK h entry s)
    (draw : Held P s i (current s)) (peer : Held P s i (TopSeek.slot s n)) :
    ∃ t, Prefix image h ownerStop s t (4*n+22) ∧ t.pc = loc l.seek 90 ∧
      RowWrite s t (replaceWord32 (s.getMem (stateAddr s)) 1 ((TopSeek.slot s n+32).truncate 32)) ∧
      ChildReady t ∧ Frozen entry t ∧ CacheOK h entry t ∧ ControlMemory s t ∧
      Held P t i (t.getReg .x17) ∧ Held P t i (t.getReg .x18) ∧
      t.getReg .x17 = (if s.getReg .x14 != 0 then TopSeek.slot s n else current s) ∧
      t.getReg .x18 = (if s.getReg .x14 != 0 then current s else TopSeek.slot s n) := by
  obtain ⟨t,path,pc,row,left,right⟩ := r.hit h no p eq
  have keep := (row.fixed lo hi).framePool pool
  obtain ⟨ft,ctrl⟩ := row.stable lo hi fr
  have d := frameHeld keep draw
  have e := frameHeld keep peer
  refine ⟨t,path,pc,row,row.ready ready lo (by omega),ft,(frameSilent keep).cache cache,
    ctrl,?_,?_,left,right⟩
  · rw [left]; split <;> assumption
  · rw [right]; split <;> assumption
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores.OwnerOffer (Tree)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair (reloadParent)
open TopSeek (current first loc Span word)
variable {l : Tree} {s t entry : MachineState} {i n : Nat} {P : Word → Prop} {h : Hash}

def returnedDraw (s : MachineState) :=
  first s (s.getReg .x4) + ((word s (TopSeek.field s 20) 24 >>> (1 : Nat)) <<< (5 : Nat))

def returnedPeer (s : MachineState) (n : Nat) :=
  first s (s.getReg .x4 ^^^ 64) + BitVec.ofNat 64 (32*n)

theorem reloadHeld (pc : s.pc = loc l.seek 18)
    (child : Span (s.getReg .x4) 64) (par : Span (TopSeek.field s 20) 64)
    (sibling : Span (s.getReg .x4 ^^^ 64) 64) (deep : TopSeek.field s 20 ≠ s.getReg .x6)
    (pool : Pool P) (ready : ChildReady s) (mode : s.getReg .x7 = 0)
    (fr : Frozen entry s) (cache : CacheOK h entry s)
    (draw : Held P s i (returnedDraw s)) (peer : Held P s i (returnedPeer s n)) :
    ∃ t, Prefix SignerLog.image h ownerStop s t 6 ∧ RowStart l t ∧
      TopSeek.Kept s t ∧ ChildReady t ∧ Frozen entry t ∧ CacheOK h entry t ∧
      t.getReg .x4 = TopSeek.field s 20 ∧ t.getReg .x14 = TopSeek.side (word s (TopSeek.field s 20) 24) ∧
      Held P t i (current t) ∧ Held P t i (TopSeek.slot t n) := by
  obtain ⟨t,path,next,keep,node,x9,x8,x13,x14,x16⟩ := reloadParent pc child par sibling
  have same (z : Word) : t.getMem z = s.getMem z := congrFun keep.mem z
  have fixed : Fixed s t := fun z _ => same z
  have trees := fixed.framePool pool
  have addr : current t = returnedDraw s := by
    rw [current,TopSeek.startAt,x9,TopSeek.displacement,x13,first,same]
    rfl
  have mate : TopSeek.slot t n = returnedPeer s n := by rw [TopSeek.slot,x16]; rfl
  have valid := draw.1.basic.1
  refine ⟨t,(path.sound h).1,⟨next,?_,?_,?_,?_,?_,?_⟩,keep,?_,?_,
    (frameSilent trees).cache cache,node,x14,?_,?_⟩
  · exact (keep.regs .x7 (by decide)).trans mode
  · rw [node,keep.regs .x6 (by decide)]; exact deep
  · rw [x8]; exact sibling
  · rw [x9]; exact child
  · rw [addr]
    exact ⟨valid.2.2,le_trans valid.2.1 (by decide)⟩
  · rw [node]; exact par
  · apply readyStep ready _ (fun z _ => same z)
    intro r hr
    exact keep.regs r (fun bad => hr (List.mem_cons_of_mem _ bad))
  · exact fun z hz => (same z).trans (fr z hz)
  · rw [addr]; exact frameHeld trees draw
  · rw [mate]; exact frameHeld trees peer
end

section
open Signer.OwnerTip (w)
open TopSeek (first word)
variable {s t : MachineState} {H i r j n : Nat} {L : Layout H} {P : Word → Prop}

theorem drawAddress {a : Word} (start : first t (t.getReg .x4) = a)
    (step : (word t (TopSeek.field t 20) 24).toNat / 2 = j) :
    returnedDraw t = a + BitVec.ofNat 64 (32*j) := by
  rw [returnedDraw,start]
  apply congrArg (a + ·)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq,BitVec.toNat_ofNat]
  simp only [show 2^1 = (2 : Nat) by decide,step,show 2^5 = (32 : Nat) by decide,Nat.mul_comm j]

theorem tipDraw (start : first t (t.getReg .x4) = w (L.base r))
    (step : (word t (TopSeek.field t 20) 24).toNat / 2 = j)
    (tip : Held P t 0 (w (L.slot r j))) : Held P t 0 (returnedDraw t) := by
  rw [drawAddress start step,← BitVec.ofNat_add]
  exact tip

theorem deepDraw (start : TopHash.start t = TopHash.start s)
    (step : (word t (TopSeek.field t 20) 24).toNat / 2 = j)
    (table : HT3.Matched.Table s j n)
    (child : Held P t i (TopHash.slot s)) : Held P t i (returnedDraw t) := by
  have firstEq : first t (t.getReg .x4) = TopHash.start s := start
  have eq : TopHash.start s + BitVec.ofNat 64 (32*j) = TopHash.slot s := by
    have count := table.count
    have bound := (TopHash.slot s).isLt
    have fit : (BitVec.ofNat 64 (32*j)).toNat = 32*j := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add_of_lt (by omega),fit,count]
  rw [drawAddress firstEq step,eq]
  exact child

theorem peerDraw (start : first t (t.getReg .x4 ^^^ 64) = w (L.base r))
    (peer : Held P t i (w (L.slot r n))) : Held P t i (returnedPeer t n) := by
  rw [returnedPeer,start,← BitVec.ofNat_add]
  exact peer
end

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert

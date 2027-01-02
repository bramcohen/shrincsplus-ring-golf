import SignLogA5OwnerCuts2752
import SignLogPacketClass2752
import SignLogRingTwinCalls2752
import SignLogCapFrame2752
import SignStoreRingLoop

/-! See SignLogA5Rows2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (query_word)
open Alias29.U2752.SignerLog
open Alias29.U2752.SignerLog.Scan (retryExtra packed_pos)

open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge short_run window verified)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (good goodTrans goodHash checkedRing drySteps goodRefl)
open Uniform2752.Digest (Place)
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {s t u : MachineState} {h : Hash} {b c d o n : ℕ}

def RowHeader (s : MachineState) (p : Place) : Prop :=
  (s.getMem 4096).toNat = 256 * _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Packets.pos p + 231

structure Stamped (h : Hash) (s t : MachineState) (b o : ℕ) : Prop where
  bill : Charge h s t b o
  frame : Frame s t
  trace : ∀ p, RowHeader s p → ∃ i, good h ownerStop (.leaf p) s t i ∧ i ≤ b+o

theorem Stamped.trans (a : Stamped h s t b o) (z : Stamped h t u c d) :
    Stamped h s u (b+c) (o+d) := by
  refine ⟨a.bill.trans z.bill,a.frame.trans z.frame,?_⟩
  intro p hdr
  have next : RowHeader t p := by rw [RowHeader,a.frame 4096 (by decide)]; exact hdr
  obtain ⟨i,x,ix⟩ := a.trace p hdr
  obtain ⟨j,y,jy⟩ := z.trace p next
  exact ⟨_,goodTrans _ _ _ _ _ _ _ _ x y,by omega⟩

theorem Stamped.weaken (a : Stamped h s t b o) (more : o ≤ d) : Stamped h s t b d := by
  refine ⟨a.bill.weaken more,a.frame,?_⟩
  intro p hdr
  obtain ⟨i,x,le⟩ := a.trace p hdr
  exact ⟨i,x,by omega⟩

theorem Stamped.refl (h : Hash) (s : MachineState) : Stamped h s s 0 0 :=
  ⟨⟨fun _ ok => .next ok,0,Prefix.refl,le_rfl⟩,fun _ _ => rfl,fun _ _ => ⟨0,goodRefl,le_rfl⟩⟩

theorem Stamped.ordinary (h : Hash) (run : Steps Signer.image s n c t)
    (low : 0x6a8c ≤ s.pc.toNat) (high : s.pc.toNat ≤ 0x6cf8) (lim : n ≤ 40) (le : n ≤ c)
    (fr : Frame s t) : Stamped h s t 0 c := by
  obtain ⟨path,pre⟩ := short_run h run low (by omega) lim
  exact ⟨Charge.ordinary h run low high lim le,fr,
    fun _ _ => ⟨n,⟨pre,[],(drySteps pre path).2,by simp⟩,by omega⟩⟩

theorem Stamped.steps (h : Hash) (run : Steps Signer.image s n n t)
    (low : 0x6a8c ≤ s.pc.toNat) (high : s.pc.toNat ≤ 0x6cf8) (lim : n ≤ 40)
    (fr : Frame s t) : Stamped h s t 0 n :=
  Stamped.ordinary h run low high lim le_rfl fr

theorem Stamped.hash (h : Hash) (op : fetch Signer.image s = some (.base .ECALL))
    (port : Port s) (here : SignerLog.Direct.inside window s.pc) :
    Stamped h s (answer h s) 1 0 := by
  refine ⟨Charge.hash h op port here,answer_frame port h,?_⟩
  intro p hdr
  have same := (SignerLog.Direct.fetched verified here op).1
  have go : ¬ ownerStop s := by
    rintro (e|e) <;> rw [e] at here <;> exact absurd here (by decide)
  have valid : hashArgumentsValid s = true := by
    rw [hashArgumentsValid,port.input,port.len,port.output]
    decide
  refine ⟨1,goodHash go same port.mode valid ?_,le_rfl⟩
  let words := fun i => s.getMem (4096 + w (8*i))
  have packet := hashInput_eq_mkQuery s 4096 1 le_rfl words port.input port.len
    (by decide) (by decide) (fun _ _ => rfl)
  rw [packet]
  refine checkedRing (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Packets.ring_permitted p rfl ?_ ?_) ?_
  all_goals
    simp only [_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Packets.w0,query_word 1 le_rfl words (by decide)]
    have eq : (words 0).toNat = 256 * _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Packets.pos p + 231 := hdr
    rw [eq]
    omega

theorem installedHeader {p : Place} (hdr : Stores.RingMeta.Ordinary s t)
    (pos : (s.getMem 4320).toNat = _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Packets.pos p) : RowHeader t p := by
  have lim := _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Packets.pos_lt p
  rw [RowHeader,hdr.head,Stores.RingMeta.header,BitVec.toNat_or,
    BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,pos,Nat.mod_eq_of_lt (by omega)]
  change (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Packets.pos p * 2^8 ||| 231) = _
  rw [← Nat.shiftLeft_eq,← Nat.shiftLeft_add_eq_or_of_lt (show 231 < 2^8 by decide),
    Nat.shiftLeft_eq]
  omega

theorem ringPosition {old dec : MachineState} {p : Place} {k : ℕ}
    (ring : Attached.Route.Ring retryExtra old dec p n k s) :
    (s.getMem 4320).toNat = _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Packets.pos p := by
  rw [ring.fields 4320 (.inl (by decide)),packed_pos ring.coords,SignerLog.Keys.pos,_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Packets.pos]
  omega

private theorem Stamped.callRun {q t : MachineState} {i1 n1 n2 c2 : ℕ}
    (hp : s.pc = pc i1) (p : Port s) (h : Hash)
    (a : Steps Signer.image s n1 n1 q) (ec : fetch Signer.image q = some (.base .ECALL))
    (hi : SignerLog.Direct.inside window q.pc)
    (hq : q.getReg .x5 = s.getReg .x5 ∧ q.getReg .x10 = s.getReg .x10 ∧
      q.getReg .x11 = s.getReg .x11 ∧ q.getReg .x12 = s.getReg .x12)
    (c : Steps Signer.image (answer h q) n2 c2 t) (f : Frame s q)
    (b1 : 0x6a8c ≤ (pc i1).toNat ∧ (pc i1).toNat ≤ 0x6cf8 ∧ n1 ≤ 40)
    (b2 : 0x6a8c ≤ (answer h q).pc.toNat ∧ (answer h q).pc.toNat ≤ 0x6cf8 ∧ n2 ≤ 40 ∧ n2 ≤ c2) :
    Stamped h s t 1 (n1 + 0 + c2) :=
  ((Stamped.ordinary h a (by rw [hp]; exact b1.1) (by rw [hp]; exact b1.2.1) b1.2.2 le_rfl f).trans
    (Stamped.hash h ec ⟨hq.1.trans p.mode,hq.2.1.trans p.input,hq.2.2.1.trans p.len,hq.2.2.2.trans p.output⟩ hi)).trans
    (Stamped.ordinary h c b2.1 b2.2.1 b2.2.2.1 b2.2.2.2 (fun _ _ => rfl))

theorem Stamped.seedRun (hp : s.pc = pc 94) (p : Port s) (h : Hash) :
    let t := readSeed.res.toState (answer h (seed.res.toState s))
    Stamped h s t 1 24 := by
  dsimp only
  have ok : seed.res.obligs s := by
    simp only [Result.obligs,seed.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,p.input]; decide
  let q := seed.res.toState s
  have e : (answer h q).getReg .x12 = 4160 := p.output
  refine Stamped.callRun hp p h (symRun_sound seed (here 94 20 (by decide)) s hp ok)
    (symRun_ecall seed (here 94 20 (by decide)) s ok rfl)
    (by change SignerLog.Direct.inside window (pc 113) = true; decide) ⟨rfl,rfl,rfl,rfl⟩
    (symRun_sound readSeed (here 114 5 (by decide)) (answer h q) rfl (by
      simp only [Result.obligs,readSeed.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,e]; decide))
    (fun z hz => by
      apply memEval_frame; simp only [seed.res,List.mem_cons,List.not_mem_nil,or_false]
      rintro x (rfl|rfl|rfl|rfl|rfl|rfl) <;> rintro rfl <;>
        simp only [Addr.eval,E.eval,p.input] at hz <;> exact absurd hz (by decide))
    (by decide) ⟨by change 0x6a8c ≤ (pc 114).toNat; decide,by change (pc 114).toNat ≤ 0x6cf8; decide,by decide,by decide⟩

theorem Stamped.pairRun (hp : s.pc = pc 136) (p : Port s) (h : Hash) :
    let t := readPair.res.toState (answer h (pair.res.toState s))
    Stamped h s t 1 34 := by
  dsimp only
  have ok : pair.res.obligs s := by
    simp only [Result.obligs,pair.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,p.input]; decide
  let q := pair.res.toState s
  have e : (answer h q).getReg .x12 = 4160 := p.output
  refine Stamped.callRun hp p h (symRun_sound pair (here 136 22 (by decide)) s hp ok)
    (symRun_ecall pair (here 136 22 (by decide)) s ok rfl)
    (by change SignerLog.Direct.inside window (pc 157) = true; decide) ⟨rfl,rfl,rfl,rfl⟩
    (symRun_sound readPair (here 158 10 (by decide)) (answer h q) rfl (by
      simp only [Result.obligs,readPair.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,e]; decide))
    (fun z hz => by
      apply memEval_frame; simp only [pair.res,List.mem_cons,List.not_mem_nil,or_false]
      rintro x (rfl|rfl|rfl|rfl|rfl|rfl) <;> rintro rfl <;>
        simp only [Addr.eval,E.eval,p.input] at hz <;> exact absurd hz (by decide))
    (by decide) ⟨by change 0x6a8c ≤ (pc 158).toNat; decide,by change (pc 158).toNat ≤ 0x6cf8; decide,by decide,by decide⟩

theorem Stamped.linkRun (hp : s.pc = pc 168) (p : Port s) (h : Hash) :
    let t := readLink.res.toState (answer h (link.res.toState s))
    Stamped h s t 1 27 := by
  dsimp only
  have ok : link.res.obligs s := by
    simp only [Result.obligs,link.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,p.input]; decide
  let q := link.res.toState s
  have e : (answer h q).getReg .x12 = 4160 := p.output
  refine Stamped.callRun hp p h (symRun_sound link (here 168 15 (by decide)) s hp ok)
    (symRun_ecall link (here 168 15 (by decide)) s ok rfl)
    (by change SignerLog.Direct.inside window (pc 182) = true; decide) ⟨rfl,rfl,rfl,rfl⟩
    (symRun_sound readLink (here 183 10 (by decide)) (answer h q) rfl (by
      simp only [Result.obligs,readLink.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,e]; decide))
    (fun z hz => by
      apply memEval_frame; simp only [link.res,List.mem_cons,List.not_mem_nil,or_false]
      rintro x (rfl|rfl|rfl|rfl|rfl|rfl) <;> rintro rfl <;>
        simp only [Addr.eval,E.eval,p.input] at hz <;> exact absurd hz (by decide))
    (by decide) ⟨by change 0x6a8c ≤ (pc 183).toNat; decide,by change (pc 183).toNat ≤ 0x6cf8; decide,by decide,by decide⟩

#print axioms Stamped.trans
#print axioms Stamped.weaken
#print axioms Stamped.refl
#print axioms Stamped.ordinary
#print axioms Stamped.steps
#print axioms Stamped.hash
#print axioms installedHeader
#print axioms ringPosition
#print axioms Stamped.seedRun
#print axioms Stamped.pairRun
#print axioms Stamped.linkRun
end Alias29.U2752.Signer.Scan.RingRows

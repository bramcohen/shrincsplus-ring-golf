import SignLogRingReadClear2752
import SignLogTraceReplay2752
import SignLogOfferCost2752
import SignLogInstalledOwner2752

/-! See SignLogOwnerDeepReplay2752.md. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages (Metadata metadata_run RingFields)
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Quiet drySteps)
open Alias29.U2752.SignerLog.Scan (Seeded)
open Stores.RingMeta (SameInputs digitAt)
open LogCharge (ExtraFrame AtClear rowsTracedWithCopy blocks_price allowance)
open Uniform2752.Digest (Place)
open Alias29.U2752.InstalledRows (raw mask)
open Alias29.Contest (extend)
open Alias29.Shortage (Ans)
open Uniform2752.GiveUp
attribute [local irreducible] price

variable {s t v u : MachineState} {h : Hash} {d k : ℕ}

theorem installedOutside {D : Finset Query} {p : Place} (u : D → Ans)
    (v : LogRows.R D 0 p → Ans) :
    OutsideEq (mask p (extend D ∅ u)) (mask p (raw (i := 0) (p := p) u v)) := by
  intro q out
  unfold mask Uniform2752.Asked.projected
  split
  · symm
    apply LogRows.extend_out u v
    intro j e
    subst q
    exact Option.noConfusion (out.symm.trans j.property.2.1)
  · rfl

theorem fixedCharge {p : Place} (lo : 4 ≤ d) (hi : d ≤ 6) (pre : Metadata h s v k)
    (hdr : RowHeader v p) (rows : FixedStamp h v u (price d 44) (allowance 44 (price d 44)))
    (here : u.pc = pc 218) (out : Start d 1 u) (frame : Frame v u)
    (copy : Quiet h u t (457+80*2^d)) (g : Hash) (eq : OutsideEq h g) :
    Charge g s t (price d 44) 32853187 := by
  have dry := drySteps pre.prefixRun pre.steps
  have path := SignerLog.Scan.TargetStages.Issue.replay (h₂ := g) dry.1 dry.2 (by simp)
  have next : Metadata g s v k := ⟨pre.steps,path.1,pre.bound,pre.data⟩
  obtain ⟨z,cost,_,_,_,_,other⟩ :=
    rowsTracedWithCopy g lo hi next hdr (rows.replay g eq p hdr) here out frame
  obtain ⟨_,first⟩ := SignerLog.Scan.Offers.recover copy.dry.1 copy.dry.2
  obtain ⟨_,last⟩ := SignerLog.Scan.Offers.recover other.dry.1 other.dry.2
  rw [Row2.LogCharge.same_end first last]
  exact cost

theorem fixedClear (h : Hash) {p : Place} (pos : (s.getMem 4320).toNat = Alias29.U2752.SignerLog.Scan.TargetStages.Packets.pos p)
    (l : Entry d s) (lo : 4 ≤ d) (hi : d ≤ 6) (legal : Legal d s)
    (digit : (s.getByte (digitAt 45)).toNat ≤ 13) :
    ∃ u, AtClear d s u ∧ ExtraFrame s u ∧ (∀ k, RingFields k u) ∧ CopiedLog h d s u ∧
      ∀ g, OutsideEq h g → Charge g s u (price d 44) 32853187 := by
  obtain ⟨a,i,first⟩ := metadata_run l.pc h
  have start := LogCharge.initial first.data l.state l.height lo hi
  have same : SameInputs s s := ⟨rfl,rfl,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  have seed : Seeded s s := fun _ _ => rfl
  have common := Common.start same rfl seed seed first.data first.data
  obtain ⟨x,y,rows,left,_,bounds,steps⟩ :=
    descendFixed h 44 (by decide) start start first.data.entry first.data.entry
      common (fun ne => (ne rfl).elim)
  rw [blocks_price first.data l.caps 44 le_rfl] at left
  have hdr := installedHeader first.data pos
  obtain ⟨u,_,cu,ou,extra,_,copy⟩ :=
    rowsTracedWithCopy h lo hi first hdr left.original rows.pc rows.l rows.frame
  have ok := coverage legal hi l.caps first.data
  have input : RowInput d 45 a := ⟨ok,lastDigit digit first.data,fun ne => (ne rfl).elim⟩
  exact ⟨u,cu,extra,fun k => (bounds input).copy.fields k ou.field ou.sibling,
    ⟨a,x,first.data,input,steps,rows.l,ou⟩,fixedCharge lo hi first hdr left rows.pc rows.l rows.frame copy⟩

#print axioms installedOutside
#print axioms fixedCharge
#print axioms fixedClear
end Alias29.U2752.Signer.Scan.RingRows.Twin
end

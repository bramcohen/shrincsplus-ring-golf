import R9aPaymentRow2752
import SignLogCapIssueRingFrame2752

/-! See docs/reduction/R9aPaymentSearch2752.md. -/
namespace Alias29.U2752.SignerLog.CapIssue.Payment
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Attached (Layer Handoff)
open Attached.Route (Request Report Following SameSalt Ring)
open SignerLog.Scan.Offers (SearchAfter)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open LogCap (HasCounts)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {z tree old d u s t v T : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place} {l : Layer}
open Alias29.Contest
attribute [local irreducible] SaltWire.index SaltWire.hide

/-- The actual decoding and entry to the first search. -/
structure Launch (z : MachineState) (h : Hash) (old u d : MachineState)
    (p : Place) (i j : ℕ) (s : MachineState) : Prop where
  entry : AttachedEntry z h old d (2^25-(i+1)) (26-(j+1)) (h (SaltWire.index z h i)) p
  arrived : Arrived u h s
  request : Request LogCap.extra old d p (2^25-(i+1)) (26-(j+1)) .ht2 s
  counts : HasCounts s
  salt : SameSalt d s

/-- Every earlier layer has handed off at the specific next request. -/
inductive Before (z : MachineState) (h : Hash) (old u d : MachineState)
    (p : Place) (i j : ℕ) : Layer → MachineState → Prop where
  | start {s : MachineState} : Launch z h old u d p i j s → Before z h old u d p i j .ht2 s
  | middle {s v : MachineState} : Before z h old u d p i j .ht2 s →
      Advance h old d p i j .ht2 s v → Before z h old u d p i j .ht1 v
  | bottom {s v : MachineState} : Before z h old u d p i j .ht1 s →
      Advance h old d p i j .ht1 s v → Before z h old u d p i j .ht0 v

theorem Before.facts (b : Before z h old u d p i j l s) :
    Arrived u h s ∧ SameSalt d s ∧ HasCounts s ∧
      Request LogCap.extra old d p (2^25-(i+1)) (26-(j+1)) l s := by
  induction b with
  | start r => exact ⟨r.arrived,r.salt,r.counts,r.request⟩
  | middle _ a ih => exact ⟨join ih.1 a.arrived,ih.2.1.trans a.salt,a.counts,a.following⟩
  | bottom _ a ih => exact ⟨join ih.1 a.arrived,ih.2.1.trans a.salt,a.counts,a.following⟩

def ToOwner (z : MachineState) (h : Hash) (old u d : MachineState)
    (p : Place) (i j : ℕ) (v : MachineState) : Prop :=
  ∃ s, Before z h old u d p i j .ht0 s ∧ Advance h old d p i j .ht0 s v

theorem ToOwner.facts (b : ToOwner z h old u d p i j v)
    (a : LogCap.ScanAt z tree h mark fs i j old) :
    Arrived u h v ∧ SameSalt d v ∧ HasCounts v ∧
      Ring LogCap.extra old d p (2^25-(i+1)) (26-(j+1)) v ∧
      LogCap.OwnerFrame z tree h mark fs i j p v := by
  obtain ⟨s,pre,r⟩ := b
  have f := pre.facts
  exact ⟨join f.1 r.arrived,f.2.1.trans r.salt,r.counts,r.following,
    LogCap.ring_frame a r.following r.counts⟩

def Stopped (z : MachineState) (h : Hash) (old u d : MachineState)
    (p : Place) (i j : ℕ) (l : Layer) (t : MachineState) : Prop :=
  ∃ s, Before z h old u d p i j l s ∧ Miss h old d p i j l s t

theorem Stopped.facts (b : Stopped z h old u d p i j l t)
    (a : LogCap.ScanAt z tree h mark fs i j old) :
    Arrived u h t ∧ LogCap.Back z tree h mark fs i j p (LogCap.lowerRow l) t ∧
      t.getReg .x10 = 0 := by
  obtain ⟨s,pre,r,zero⟩ := b
  exact ⟨join pre.facts.1 r.arrived,LogCap.lower_back a r.request r.report r.counts,zero⟩

def Searches (z : MachineState) (h : Hash) (old u T : MachineState)
    (p : Place) (i j : ℕ) : Prop :=
  ∀ d l s, Before z h old u d p i j l s → Arrived s h T → SearchAfter h p l s

theorem route (x : ShrincsGolf.Input SignerLog.sub.sizes .sign)
    (init : z = initialState SignerLog.sub .sign x)
    (a : LogCap.ScanAt z tree h mark fs i j old)
    (sel : Uniform2752.GiveUp.Phys.selectPhys mark fs (h (SaltWire.index z h i)) = some p)
    (pay : Paying old u i (h (SaltWire.index z h i)) p)
    (run : Arrived u h T) (halt : Issued.Halt SignerLog.History.im T)
    (search : Searches z h old u T p i j) :
    (∃ d l t, Stopped z h old u d p i j l t ∧ Arrived t h T) ∨
      ∃ d v, ToOwner z h old u d p i j v ∧ Arrived v h T := by
  obtain ⟨d,s,entry,arr,here,req,tab,salt⟩ := launch_arrive x init a sel pay run halt
  have b2 : Before z h old u d p i j .ht2 s := .start ⟨entry,arr,req,tab,salt⟩
  rcases splitRow a here halt req tab (search _ _ _ b2 here) with
    ⟨t,miss,tail⟩|⟨s1,r2,here1⟩
  · exact .inl ⟨d,.ht2,t,⟨s,b2,miss⟩,tail⟩
  have b1 := Before.middle b2 r2
  rcases splitRow a here1 halt b1.facts.2.2.2 r2.counts (search _ _ _ b1 here1) with
    ⟨t,miss,tail⟩|⟨s0,r1,here0⟩
  · exact .inl ⟨d,.ht1,t,⟨s1,b1,miss⟩,tail⟩
  have b0 := Before.bottom b1 r1
  rcases splitRow a here0 halt b0.facts.2.2.2 r1.counts (search _ _ _ b0 here0) with
    ⟨t,miss,tail⟩|⟨v,r0,last⟩
  · exact .inl ⟨d,.ht0,t,⟨s0,b0,miss⟩,tail⟩
  exact .inr ⟨d,v,⟨s0,b0,r0⟩,last⟩

#print axioms Before.facts
#print axioms ToOwner.facts
#print axioms Stopped.facts
#print axioms route
end Alias29.U2752.SignerLog.CapIssue.Payment

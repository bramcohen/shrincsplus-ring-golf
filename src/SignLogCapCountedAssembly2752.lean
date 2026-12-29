import SignLogCapCountRows2752
import SignLogOfferReveal2752
import SignLogCapComplete2752

/-! Sufficient local conditions for full rows when search needs the decoder tables. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Contest
open SignerLog (image sub)
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route (Request)
open SignerLog.Scan.Offers (SearchAfter counted_report)
open Uniform2752.Digest (Mark)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {z tree : MachineState} {h : Hash} {mark : Mark} {i j : ℕ} {l : Layer}

def AfterBuilder (z tree : MachineState) (h : Hash) (mark : Mark) (i j : ℕ) (l : Layer) : Prop :=
  ∀ s fs old decoded p, ScanAt z tree h mark fs i j old →
    Uniform2752.GiveUp.Phys.selectPhys mark fs (h (SaltWire.index z h i)) = some p →
    Request extra old decoded p (2^25-(i+1)) (26-(j+1)) l s → Tables s → SearchAfter h p l s

theorem AfterBuilder.supply (work : AfterBuilder z tree h mark i j l) :
    CountedSupply z tree h mark i j l := by
  intro s fs old decoded p d sel req tab
  exact counted_report req tab (work s fs old decoded p d sel req tab)

theorem ring_tables {t : MachineState} (a : Leave z tree h mark i j .ht0 t) :
    AtRing z tree h mark i j t ∧ Tables t := by
  obtain ⟨fs,old,decoded,p,d,sel,ring,tab⟩ := a
  exact ⟨⟨fs,old,decoded,p,d,sel,ring⟩,tab⟩

structure CountedPaths (z tree : MachineState) (h : Hash) (mark : Mark) : Prop where
  launch : ∀ i j t, Pay z tree h mark i j t →
    FixedSegment image h (Enter z tree h mark i j .ht2) t 0 3075642
  search : ∀ i j l, AfterBuilder z tree h mark i j l
  owner : ∀ i j s, AtRing z tree h mark i j s → Tables s →
    FixedSegment image h (Cut (Ready z tree h mark) (i+1) (j+1)) s 2746229 688266438

theorem CountedPaths.rows (a : CountedPaths z tree h mark) {t : MachineState}
    (pay : Pay z tree h mark i j t) :
    Rows image h (Cut (Ready z tree h mark) (i+1) (j+1)) t := by
  refine counted_rows (a.launch i j t pay) (fun r => (a.search i j r).supply) ?_
  intro s last
  obtain ⟨ring,tab⟩ := ring_tables last
  exact a.owner i j s ring tab

theorem counted_assembly {x : ShrincsGolf.Input sub.sizes .sign}
    (top : FixedSegment image h (PackedTopBack (initialState sub .sign x) tree mark)
      (Signer.Entry.treeState (initialState sub .sign x)) 609051 4288985052)
    (a : CountedPaths (initialState sub .sign x) tree h mark) : Assembly h x :=
  ⟨tree,mark,entry (x := x) top,fun _ _ _ pay => a.rows pay⟩

end Alias29.U2752.LogCap

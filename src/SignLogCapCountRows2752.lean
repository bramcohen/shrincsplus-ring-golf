import SignLogCapLowerRows2752
import SignRouteOfferStep

/-! Carry the count table on the same state as each successful handoff. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Contest
open SignerLog (image)
open Signer.Scan (CountCell Retained allCounts)
open Signer.Scan.Attached (Layer Handoff)
open Signer.Scan.Attached.Route (Request Report Following Frame)
open Signer.Scan.Attached.Route.LowerCall (Preserved)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

abbrev Tables (s : MachineState) := allCounts (Signer.Scan.Bitmap.mem s)

variable {entry tree old decoded s t : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place} {l : Layer}

theorem handoff_tables {k r : ℕ} {pairs : Signer.Scan.Lower.Pairs}
    (step : Handoff l r k pairs s t) (tab : Tables s) : Tables t := by
  have ok (x : Word) (hx : CountCell x) : Retained x := by
    have b := hx.bounds
    exact .inl ⟨b.1,by omega⟩
  have keep := Frame.handoff ok step
  exact allCounts.preserve tab fun x hx => keep x (.inr (.inr (.inl hx)))

def CountedSupply (entry tree : MachineState) (h : Hash) (mark : Mark)
    (i j : ℕ) (l : Layer) : Prop :=
  ∀ s fs old decoded p, ScanAt entry tree h mark fs i j old →
    Uniform2752.GiveUp.Phys.selectPhys mark fs (h (SaltWire.index entry h i)) = some p →
    Request extra old decoded p (2^25-(i+1)) (26-(j+1)) l s → Tables s →
    ∃ t, Report extra p l s t ∧ Preserved s t ∧ Tables t ∧
      FixedSegment image h (Eq t) s (rowCost l).1 ((rowCost l).2 - 3082492)

def handoffCost : Layer → ℕ
  | .ht2 => 6850
  | .ht1 => 7388
  | .ht0 => 6705

theorem handoff_cost (l : Layer) (r : Nat) :
    Signer.Scan.Attached.cycleBound l r ≤ handoffCost l := by
  cases l
  · exact le_rfl
  · exact hit_cycles .ht1 r
  · exact le_rfl

theorem counted_exit (d : ScanAt entry tree h mark fs i j old)
    (req : Request extra old decoded p (2^25-(i+1)) (26-(j+1)) l s)
    (rep : Report extra p l s t) (tab : Tables t) :
    FixedSegment image h (fun u =>
      (Following extra old decoded p (2^25-(i+1)) (26-(j+1)) l u ∧ Tables u) ∨
      Cut (Ready entry tree h mark) (i+1) (j+1) u) t 0 (handoffCost l) := by
  rcases rep.tag with one|miss
  · obtain ⟨u,k,c,_,run,_,cost,path,next,_⟩ := SignerLog.Scan.PathWindow.report req rep one
    refine FixedSegment.weaken (.steps run (.next (.inl ⟨next,handoff_tables path tab⟩))) le_rfl ?_
    exact cost.trans (handoff_cost _ _)
  · have tail := (lower_back d req rep tab).exit installed miss
    have slack : handoffCost l = 54 + (handoffCost l - 54) := by cases l <;> decide
    rw [slack]
    exact tail.bind (b' := 0) (o' := handoffCost l - 54) fun _ done =>
      (FixedSegment.next (Or.inr done)).weaken le_rfl (Nat.zero_le _)

def Enter (entry tree : MachineState) (h : Hash) (mark : Mark) (i j : ℕ)
    (l : Layer) (s : MachineState) : Prop :=
  ∃ fs old decoded p, ScanAt entry tree h mark fs i j old ∧
    Uniform2752.GiveUp.Phys.selectPhys mark fs (h (SaltWire.index entry h i)) = some p ∧
    Request extra old decoded p (2^25-(i+1)) (26-(j+1)) l s ∧ Tables s

def Leave (entry tree : MachineState) (h : Hash) (mark : Mark) (i j : ℕ)
    (l : Layer) (s : MachineState) : Prop :=
  ∃ fs old decoded p, ScanAt entry tree h mark fs i j old ∧
    Uniform2752.GiveUp.Phys.selectPhys mark fs (h (SaltWire.index entry h i)) = some p ∧
    Following extra old decoded p (2^25-(i+1)) (26-(j+1)) l s ∧ Tables s

theorem counted_row (start : Enter entry tree h mark i j l s)
    (body : CountedSupply entry tree h mark i j l) :
    FixedSegment image h (fun u => Leave entry tree h mark i j l u ∨
      Cut (Ready entry tree h mark) (i+1) (j+1) u) s (rowCost l).1 ((rowCost l).2 - 3082492 + handoffCost l) := by
  obtain ⟨fs,old,decoded,p,d,sel,req,tab⟩ := start
  obtain ⟨t,rep,_,table,run⟩ := body _ _ _ _ _ d sel req tab
  refine run.bind (b' := 0) (o' := handoffCost l) ?_
  intro u eq
  cases eq
  refine (counted_exit d req rep table).bind (b' := 0) (o' := 0) ?_
  rintro v (next|done)
  · exact .next (.inl ⟨fs,old,decoded,p,d,sel,next⟩)
  · exact .next (.inr done)

theorem counted_rows
    (prefixRun : FixedSegment image h (Enter entry tree h mark i j .ht2) t 0 3075642)
    (parts : ∀ l, CountedSupply entry tree h mark i j l)
    (owner : ∀ v, Leave entry tree h mark i j .ht0 v →
      FixedSegment image h (Cut (Ready entry tree h mark) (i+1) (j+1)) v 2746229 688266438) :
    Rows image h (Cut (Ready entry tree h mark) (i+1) (j+1)) t := by
  refine ⟨Enter entry tree h mark i j .ht1,Enter entry tree h mark i j .ht0,
    Leave entry tree h mark i j .ht0,?_,?_,?_,owner⟩
  · exact prefixRun.bind (b' := 2100738) (o' := 715253559) fun _ a => counted_row a (parts .ht2)
  · intro u start
    exact (counted_row start (parts .ht1)).weaken le_rfl (by decide)
  · intro u start
    exact (counted_row start (parts .ht0)).weaken le_rfl (by decide)

end Alias29.U2752.LogCap

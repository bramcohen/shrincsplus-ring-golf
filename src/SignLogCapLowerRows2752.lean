import SignLogCapHT2Row2752
import SignLogPathReport2752
import SignLogCapRows2752
import SignLogCapFrame2752

namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Contest
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

section
open SignerLog (image)
open Signer.Scan.Attached.Route (Request)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
variable {entry tree old decoded s t : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place}

theorem hit_ht2 (h : Hash)
    (req : Request extra old decoded p (2^25-(i+1)) (26-(j+1)) .ht2 s) :
    HitHT2 h old decoded p i j s := by
  intro t rep tab one
  obtain ⟨u,k,c,_,run,_,cost,path,next,_⟩ := SignerLog.Scan.PathWindow.report req rep one
  have bound : c ≤ 6850 := cost
  have go : NextHT1 old decoded p i j u := ⟨next,carry_handoff path tab⟩
  exact (FixedSegment.steps run (FixedSegment.next go)).weaken le_rfl bound

theorem ht2 (d : ScanAt entry tree h mark fs i j old)
    (req : Request extra old decoded p (2^25-(i+1)) (26-(j+1)) .ht2 s)
    (body : CountedRun h extra p .ht2 s) :
    FixedSegment image h (fun u => NextHT1 old decoded p i j u ∨
      Cut (Ready entry tree h mark) (i+1) (j+1) u) s 2100738 715253559 :=
  launch_ht2 d req body (hit_ht2 h req)

theorem ht2_row {entry tree t : MachineState} {h : Hash} {mark : Mark} {i j : ℕ}
    (prefixRun : FixedSegment image h (LaunchHT2 entry tree h mark i j) t 0 3075642)
    (parts : ∀ s fs old decoded p, ScanAt entry tree h mark fs i j old →
      Uniform2752.GiveUp.Phys.selectPhys mark fs (h (SaltWire.index entry h i)) = some p →
      Request extra old decoded p (2^25-(i+1)) (26-(j+1)) .ht2 s → HasCounts s →
      CountedRun h extra p .ht2 s) :
    FixedSegment image h (fun u => AtHT1 entry tree h mark i j u ∨
      Cut (Ready entry tree h mark) (i+1) (j+1) u) t 2100738 718329201 :=
  row_ht2 prefixRun fun s fs old decoded p d sel req tab =>
    ⟨parts s fs old decoded p d sel req tab,hit_ht2 h req⟩
end

section
open SignerLog (image)
open SignerLog.Refusal (Row)
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route (Request Report Following Ring)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
variable {entry tree old decoded s t : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place} {l : Layer}

def lowerRow : Layer → Row
  | .ht2 => .ht2
  | .ht1 => .ht1
  | .ht0 => .ht0

theorem lower_back (d : ScanAt entry tree h mark fs i j old)
    (req : Request extra old decoded p (2^25-(i+1)) (26-(j+1)) l s)
    (rep : Report extra p l s t) (tab : HasCounts t) : Back entry tree h mark fs i j p (lowerRow l) t := by
  have a := req.toSaved.move rep.frame rep.base
  have live := d.live
  unfold Active at live
  refine ⟨by cases l <;> exact rep.back,rep.base,d.live,d.order,?_,?_,d.length,?_,?_,?_⟩
  · have ix := a.index (by omega)
    rw [show 2^25 - (2^25-(i+1)) = i+1 by omega] at ix
    exact ix
  · have count := a.paid
    omega
  · apply d.both.frame
    rintro x (row|pair|log)
    · exact a.keep x (.inr (.inl row))
    · exact a.keep x (.inr (.inr pair))
    · exact a.extra x (.inr log)
  · apply d.carry.of_counts tab
    rintro x (retry|other)
    · exact a.keep x (.inl retry)
    · exact a.extra x (.inl other)
  · cases l
    · exact a.row
    · exact And.intro a.pair a.bit
    · have word := a.fields 4320 (.inl (by decide))
      exact (congrArg BitVec.toNat word).trans (SignerLog.Scan.packed_pos a.coords)

theorem hit_cycles (l : Layer) (r : ℕ) : Signer.Scan.Attached.cycleBound l r ≤ 7388 := by
  cases l
  · exact Nat.le_of_lt (show 6850 < 7388 from by decide)
  · change 699 * (if r < 960 then 9 else 8) + 688 + 405 + 4 ≤ 7388
    split <;> decide
  · exact Nat.le_of_lt (show 6705 < 7388 from by decide)

theorem lower_exit (d : ScanAt entry tree h mark fs i j old)
    (req : Request extra old decoded p (2^25-(i+1)) (26-(j+1)) l s)
    (rep : Report extra p l s t) (tab : HasCounts t) :
    FixedSegment image h (fun u => (Following extra old decoded p (2^25-(i+1)) (26-(j+1)) l u ∧ HasCounts u) ∨
      Cut (Ready entry tree h mark) (i+1) (j+1) u) t 0 7388 := by
  rcases rep.tag with one|miss
  · obtain ⟨u,k,c,_,run,_,cost,path,next,_⟩ := SignerLog.Scan.PathWindow.report req rep one
    exact (FixedSegment.steps run (FixedSegment.next (Or.inl ⟨next,carry_handoff path tab⟩))).weaken le_rfl
      (cost.trans (hit_cycles _ _))
  · have tail := (lower_back d req rep tab).exit installed miss
    exact tail.bind (b' := 0) (o' := 7334) fun _ done =>
      (FixedSegment.next (Or.inr done)).weaken le_rfl (by decide)

def AtHT0 (entry tree : MachineState) (h : Hash) (mark : Mark) : Index :=
  fun i j u => ∃ fs old decoded p, ScanAt entry tree h mark fs i j old ∧
    Uniform2752.GiveUp.Phys.selectPhys mark fs (h (SaltWire.index entry h i)) = some p ∧
    Request extra old decoded p (2^25-(i+1)) (26-(j+1)) .ht0 u ∧ HasCounts u

def AtRing (entry tree : MachineState) (h : Hash) (mark : Mark) : Index :=
  fun i j u => ∃ fs old decoded p, ScanAt entry tree h mark fs i j old ∧
    Uniform2752.GiveUp.Phys.selectPhys mark fs (h (SaltWire.index entry h i)) = some p ∧
    Ring extra old decoded p (2^25-(i+1)) (26-(j+1)) u

def Supply (entry tree : MachineState) (h : Hash) (mark : Mark) (i j : ℕ) (l : Layer) : Prop :=
  ∀ s fs old decoded p, ScanAt entry tree h mark fs i j old →
    Uniform2752.GiveUp.Phys.selectPhys mark fs (h (SaltWire.index entry h i)) = some p →
    Request extra old decoded p (2^25-(i+1)) (26-(j+1)) l s → HasCounts s →
    CountedRun h extra p l s

theorem ht1_row (start : AtHT1 entry tree h mark i j s) (body : Supply entry tree h mark i j .ht1) :
    FixedSegment image h (fun u => AtHT0 entry tree h mark i j u ∨
      Cut (Ready entry tree h mark) (i+1) (j+1) u) s 2210764 695328043 := by
  obtain ⟨fs,old,decoded,p,d,sel,req,tab⟩ := start
  obtain ⟨t,rep,counts,run⟩ := body _ _ _ _ _ d sel req tab
  refine run.bind (b' := 0) (o' := 3082492) ?_
  intro u eq
  cases eq
  refine (lower_exit d req rep counts).bind (b' := 0) (o' := 3075104) ?_
  rintro v (next|done)
  · exact (FixedSegment.next (Or.inl (show AtHT0 entry tree h mark i j v from
      ⟨fs,old,decoded,p,d,sel,next⟩))).weaken le_rfl (by decide)
  · exact (FixedSegment.next (Or.inr done)).weaken le_rfl (by decide)

theorem ht0_row (start : AtHT0 entry tree h mark i j s) (body : Supply entry tree h mark i j .ht0) :
    FixedSegment image h (fun u => AtRing entry tree h mark i j u ∨
      Cut (Ready entry tree h mark) (i+1) (j+1) u) s 1866859 671974160 := by
  obtain ⟨fs,old,decoded,p,d,sel,req,tab⟩ := start
  obtain ⟨t,rep,counts,run⟩ := body _ _ _ _ _ d sel req tab
  refine run.bind (b' := 0) (o' := 3082492) ?_
  intro u eq
  cases eq
  refine (lower_exit d req rep counts).bind (b' := 0) (o' := 3075104) ?_
  rintro v (next|done)
  · exact (FixedSegment.next (Or.inl (show AtRing entry tree h mark i j v from
      ⟨fs,old,decoded,p,d,sel,next.1⟩))).weaken le_rfl (by decide)
  · exact (FixedSegment.next (Or.inr done)).weaken le_rfl (by decide)

theorem lower_rows
    (prefixRun : FixedSegment image h (LaunchHT2 entry tree h mark i j) t 0 3075642)
    (parts : ∀ l, Supply entry tree h mark i j l)
    (owner : ∀ v, AtRing entry tree h mark i j v →
      FixedSegment image h (Cut (Ready entry tree h mark) (i+1) (j+1)) v 2746229 688266438) :
    Rows image h (Cut (Ready entry tree h mark) (i+1) (j+1)) t :=
  ⟨AtHT1 entry tree h mark i j,AtHT0 entry tree h mark i j,AtRing entry tree h mark i j,
    ht2_row prefixRun (parts .ht2),fun _ a => ht1_row a (parts .ht1),
    fun _ a => ht0_row a (parts .ht0),owner⟩
end

end Alias29.U2752.LogCap

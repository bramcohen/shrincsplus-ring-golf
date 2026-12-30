import SignLogCapDirectory2752
import SignLogCapFresh2752

/-! See docs/reduction/SignLogCapAppend2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix)
open SignerLog.Scan.PathWindow (slice slice_at slice_run)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.U2752.LogHeads.Append (Chain Pending Accept Outcome bucket)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2500000

variable {z : Site} {s t : MachineState} {d : Word} {ps : List Word}

def insertPC : Site → Word
  | .lower l => appendPC l
  | .owner l => l.seek+528

private def insertOp : Site → BitVec 32
  | .lower .ht0 => 0x0cc000ef
  | .lower .ht1 => 0xdb8ff0ef
  | .lower .ht2 => 0xab5fe0ef
  | .owner .four => 0xaacfc0ef
  | .owner .five => 0xac9fb0ef
  | .owner .six => 0xa64fb0ef

def inserting (z : Site) (s : MachineState) :=
  (s.setReg .x1 (z.insertPC+4)).setPC 0x3c54

private theorem insert_call (h : Hash) (pc : s.pc = z.insertPC) :
    Prefix image h z.cut s (z.inserting s) 1 := by
  have site : CodeAt image z.insertPC [z.insertOp] := by
    cases z with
    | lower l => cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
    | owner l => cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have no : ¬ z.cut s := by
    cases z with
    | lower l => rintro (e|e) <;> rw [pc] at e <;> cases l <;> exact absurd e (by decide)
    | owner l => rintro (e|e) <;> rw [pc] at e <;> cases l <;> exact absurd e (by decide)
  refine step (m := .jal .x1 (0x3c54 - z.insertPC)) no
    (CodeAt.fetch_at site 0 _ rfl s (by rw [pc]; exact (BitVec.add_zero _).symm)) ?_ ?_
  · cases z with
    | lower l => cases l <;> rfl
    | owner l => cases l <;> rfl
  · rw [Micro.exec,pc]
    cases z with
    | lower l => cases l <;> rfl
    | owner l => cases l <;> rfl

private def helper := Append.entryWords ++ Append.words

structure Inserted (z : Site) (s t : MachineState) (d : Word) : Prop where
  pc : t.pc = z.insertPC + 48
  regs : RegsPreserved [.x1,.x9,.x16,.x17,.x18,.x19] s t
  mem : t.mem = (s.setWord32 d ((s.getReg .x8).truncate 32)).mem

theorem insert (h : Hash) (pc : s.pc = z.insertPC)
    (span : TopSeek.Span (s.getReg .x4) 64)
    (near : Append.parent s = s.getReg .x6)
    (chain : Chain s (bucket s) ps d) (ok : Accept s ps 256) :
    ∃ t n, Prefix image h z.cut s t n ∧ n ≤ 2568 ∧ Inserted z s t d ∧
      Outcome (Append.loaded (z.inserting s)) t d ps 256 := by
  have site : CodeAt image 0x3c54 helper :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  let im := slice 0x3c54 helper
  have block : CodeAt im 0x3c54 helper := slice_at (by decide) (by decide) (by decide)
  have clear : ∀ u : MachineState, (0x3c54 : Word).toNat ≤ u.pc.toNat →
      u.pc.toNat < (0x3c54 : Word).toNat + 4 * helper.length → ¬ z.cut u := by
    intro u lo hi
    have band := And.intro lo hi
    cases z with
    | lower l => rintro (e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
    | owner l => rintro (e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  have entry : Append.Entry im := CodeAt.sub block 0 9 (by decide)
  have loop : Append.Site im := CodeAt.sub block 9 13 (by decide)
  obtain ⟨u,n,run,limit,out⟩ := Append.indexed (s := z.inserting s) entry loop rfl
    (span.load 20 (by decide) (by decide)) (span.load 8 (by decide) (by decide))
    near (chain.keep rfl)
  have pre := ((slice_run site clear run).2.sound h).1
  obtain ⟨next,mem⟩ := out.saved ok
  refine ⟨u,1+n,(insert_call h pc).trans pre,by omega,⟨?_,?_,mem⟩,out⟩
  · rw [next]
    change (z.insertPC + 4 + 44) &&& ~~~1#64 = z.insertPC + 48
    cases z with
    | lower l => cases l <;> rfl
    | owner l => cases l <;> rfl
  · intro r hr
    have clean : r ∉ Append.clobber := by
      cases r <;> first | exact absurd hr (by decide) | decide
    have keep := out.regs r clean
    cases r <;> first | exact absurd hr (by decide) | exact keep

variable {head ends : Fin 128 → Word} {slots : Fin 128 → List Word}
    {tag : RowLabel → Fin 128} {xs : List RowLabel} {x : RowLabel} {k : Fin 128}

theorem extend (h : Hash) (pc : s.pc = z.insertPC)
    (span : TopSeek.Span (s.getReg .x4) 64) (near : Append.parent s = s.getReg .x6)
    (dir : Directory s head tag slots ends xs) (ptr : bucket s = head k)
    (key : k = tag x) (newLabel : x ∉ xs)
    (cap : (group tag k (xs ++ [x])).length ≤ 256)
    (reg : Encodes x (s.getReg .x13) (s.getReg .x15))
    (pend : Pending s (ends k) (s.getReg .x8)) (record : Record s (s.getReg .x8) x)
    (space : ∀ i, ends i ≠ s.getReg .x8+28)
    (apart : ∀ i, ∀ w ∈ slots i ++ [s.getReg .x8], Separate (ends k) w) :
    ∃ t n, Prefix image h z.cut s t n ∧ n ≤ 2568 ∧ Inserted z s t (ends k) ∧
      Directory t head tag (fun i => if i = k then slots k ++ [s.getReg .x8] else slots i)
        (fun i => if i = k then s.getReg .x8+28 else ends i) (xs ++ [x]) := by
  have chain := (dir.contents k).chain
  rw [← ptr] at chain
  obtain ⟨u,n,pre,limit,result,out⟩ := insert h pc span near chain (dir.accept key newLabel cap reg)
  let a := Append.loaded (z.inserting s)
  have data : Directory a head tag slots ends xs :=
    ⟨fun i => contents_mem (dir.contents i) rfl,dir.apart⟩
  have pending : Pending a (ends k) (a.getReg .x8) :=
    ⟨pend.node,pend.fits,pend.apart,pend.zero⟩
  exact ⟨u,n,pre,limit,result,data.insert key newLabel cap reg pending record space apart out⟩

end Alias29.U2752.LogHeads.Bucket.Site

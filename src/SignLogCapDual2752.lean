import SignLogCapBankBase2752
import SignLogCapReturnChild2752

/-! See docs/reduction/SignLogCapDual2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.Owner.LogRows (untouched)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix)
open Append (Pending bucket)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {s t : MachineState} {z : Site} {base alt : Word} {tag : RowLabel → Fin 128}
    {ps qs : Fin 128 → List Word} {ends other : Fin 128 → Word} {xs ys : List RowLabel}
    {k : Fin 128} {x : RowLabel} {d : Word}

theorem Bank.untouched (a : Bank z s alt tag qs other ys)
    (valid : accessValid d 4 = true) (zero : Append.pointer s d = 0)
    (different : ∀ i, d ≠ other i) (apart : ∀ i, ∀ w ∈ qs i, Separate d w)
    (result : Inserted z s t d) : Bank z t alt tag qs other ys := by
  refine ⟨⟨?_,a.dir.apart⟩,a.high,a.room⟩
  intro i
  have data := a.dir.contents i
  have keep := Signer.Scan.Stores.Owner.LogRows.untouched data.chain valid zero (different i)
    ((s.getReg .x8).truncate 32)
  exact ⟨keep.keep result.mem,transport data.labels (apart i) result.mem⟩

theorem Bank.returned (a : Bank z t base tag ps ends xs)
    (lo : (alignToDword (t.getReg .x4 + 4)).toNat < z.floorAddr) :
    Bank z (z.returned t) base tag ps ends xs := by
  apply a.move
  intro q high
  have ne : q ≠ alignToDword (t.getReg .x4 + 4) := by
    intro eq
    rw [eq] at high
    omega
  unfold Site.returned
  change ((t.setReg .x16 (t.getReg .x8+32)).setWord32
    (t.getReg .x4+4) ((t.getReg .x8+32).truncate 32)).getMem q = _
  exact MachineState.getMem_setMem_ne ne

def added (ps : Fin 128 → List Word) (k : Fin 128) (p : Word) (i : Fin 128) :=
  if i = k then ps k ++ [p] else ps i

def moved (ends : Fin 128 → Word) (k : Fin 128) (p : Word) (i : Fin 128) :=
  if i = k then p+28 else ends i

theorem Bank.dual (a : Bank z s base tag ps ends xs) (opp : Bank z s alt tag qs other ys)
    (h : Hash) (pc : s.pc = z.insertPC) (span : TopSeek.Span (s.getReg .x4) 64)
    (near : Append.parent s = s.getReg .x6) (lazy : s.getReg .x7 = 0)
    (lo : (alignToDword (s.getReg .x4 + 4)).toNat < z.floorAddr)
    (ptr : bucket s = head base k) (key : k = tag x) (newLabel : x ∉ xs)
    (cap : (group tag k (xs ++ [x])).length ≤ 256)
    (reg : Encodes x (s.getReg .x13) (s.getReg .x15))
    (pend : Pending s (ends k) (s.getReg .x8)) (record : Record s (s.getReg .x8) x)
    (room : Room z.floorAddr (s.getReg .x8))
    (space : ∀ i, ends i ≠ s.getReg .x8+28)
    (apart : ∀ i, ∀ w ∈ ps i ++ [s.getReg .x8], Separate (ends k) w)
    (distinct : ∀ i, ends k ≠ other i) (away : ∀ i, ∀ w ∈ qs i, Separate (ends k) w) :
    ∃ t n, Prefix image h z.cut s (z.returned t) n ∧ n ≤ 2571 ∧
      Inserted z s t (ends k) ∧
      Bank z (z.returned t) base tag (added ps k (s.getReg .x8))
        (moved ends k (s.getReg .x8)) (xs ++ [x]) ∧
      Bank z (z.returned t) alt tag qs other ys := by
  obtain ⟨v,n,path,limit,result,dir⟩ := extend h pc span near a.dir ptr key newLabel cap
    reg pend record space apart
  have last := (a.dir.contents k).chain.terminal
  have keep := opp.untouched last.1 last.2 distinct away result
  have low : (alignToDword (v.getReg .x4 + 4)).toNat < z.floorAddr := by
    rw [result.regs .x4 (by decide)]
    exact lo
  refine ⟨v,n+3,path.trans (result.child h span lazy).1,by omega,result,?_,keep.returned low⟩
  apply Bank.returned _ low
  refine ⟨dir,a.high,?_⟩
  intro i w hw
  unfold added at hw
  split at hw
  · rcases List.mem_append.mp hw with old|new
    · exact a.room k w old
    · rw [List.mem_singleton.mp new]
      exact room
  · exact a.room i w hw

end Alias29.U2752.LogHeads.Bucket.Site

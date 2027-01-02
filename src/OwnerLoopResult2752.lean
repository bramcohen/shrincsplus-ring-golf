import OwnerLoopTrace2752
import HT3LoopOrder2752

/-! The pre-filter list contains fresh pointers in allocation order.
Filtering uses their final flags, and END advances once per block. -/

namespace Alias29.U2752.OwnerLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc)
open OwnerMatched (Site shift)
open HT3.Loop (Bounds Fields Keep Live ordinary refresh)
open TopBatch (Items w read small)
open TopBatch.Next (Cursor Ready turns clob)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {b : Word} {r : Nat} {s t u : MachineState} {g : HT3.Loop.Layout}
variable {p m n i j k fuel : Nat} {xs ys zs : Items}

open TopBatch (filterCost survivors)
open HT3.Loop (changed Current final_flags freshPtrs addresses old refresh_pointers refresh_length)
variable {q : Hash} {blocks cycles : Nat}

/-- The comparison allowance includes the guard at equal labels.
One insertion costs 60 ordinary cycles, at most 7*n+2 scanning,
six in dispatch and at most seven for the pointer append. -/
def price (g : HT3.Loop.Layout) (fuel blocks : Nat) :=
  (7*g.r+17)*fuel + (7*(g.r+g.cap)+75)*blocks + (8*g.cap+10)

theorem History.order (tr : History q b r g p m n fuel s xs t ys blocks cycles) (lo : g.r ≤ n) :
    freshPtrs g ys = freshPtrs g xs ++ addresses g n blocks := by
  induction tr with
  | finish => simp [addresses]
  | turn _ _ _ act _ _ _ _ ih => simpa only [old act] using ih lo
  | @insert n fuel i j k blocks cycles s u t xs ys _ _ _ _ _ _ _ _ ih =>
    have eq : freshPtrs g (refresh u xs (g.a+32*n)) = freshPtrs g xs ++ [g.a+32*n] := by
      have ge : g.a+32*g.r ≤ g.a+32*n := by omega
      simp only [freshPtrs,refresh_pointers,List.filter_append]
      simp [ge]
    rw [ih (by omega),eq]
    simp only [addresses,List.append_assoc,List.cons_append,List.nil_append]

structure Result (b : Word) (r : Nat) (g : HT3.Loop.Layout) (n : Nat)
    (t : MachineState) (ys : Items) (blocks : Nat) : Prop where
  pc : t.pc = (if w (g.f-64) = t.getReg .x6 then loc b (r+79) else b)
  cursor : t.getReg .x4 = w (g.f-64)
  mode : t.getReg .x7 = (if w (g.f-64) = t.getReg .x6 then 2 else 1)
  used : read t (g.f+52) = g.d+4*(survivors ys).length
  output : TopBatch.Output t g.d (survivors ys)
  size : ys.length ≤ g.cap
  current : Current g t ys
  endEq : read t (g.f+4) = g.a+32*(n+blocks)

structure Post (b : Word) (r : Nat) (g : HT3.Loop.Layout) (n fuel : Nat)
    (s : MachineState) (xs : Items) (t : MachineState) (ys : Items) (blocks cycles : Nat) :
    Prop extends Result b r g n t ys blocks where
  regs : RegsPreserved changed s t
  kept : Kept g s t
  count : blocks ≤ g.cap-xs.length
  bound : cycles ≤ price g fuel blocks

theorem History.post (tr : History q b r g p m n fuel s xs t ys blocks cycles)
    (h : Bounds g p m) : Post b r g n fuel s xs t ys blocks cycles := by
  induction tr with
  | @finish n fuel s t xs _ ready fields run done =>
    have := g.frame.2.1
    have := g.frame.2.2
    have := g.children.2
    have := g.slots.2
    have := g.array.2
    have len := ready.size
    have survive := TopBatch.survivors_length xs
    have frame : TopBatch.Next.Frame g s t :=
      fun z v ne away => done.words z v ne (by omega)
    have x6 := done.regs .x6 (by decide)
    have reg : RegsPreserved changed s t :=
      fun a ne => done.regs a (fun e => ne
        ((by decide : ∀ x ∈ [Reg.x4,.x7,.x8,.x9,.x13,.x14,.x15],x ∈ changed) _ e))
    refine ⟨⟨by rw [done.pc,x6],done.cursor,by rw [done.mode,ready.ctl.mode,x6],
      done.used,done.data,len,?_,?_⟩,reg,keep h frame,Nat.zero_le _,?_⟩
    · exact final_flags ready.output (fun z ok l hi => done.words z ok (by omega) (.inl hi))
    · exact (frame _ ⟨by omega,by omega⟩ (by omega) (by omega)).trans fields.endEq
    · have bound := OwnerBatch.filter_bound s g.f xs
      unfold filterCost price
      omega
  | @turn n fuel i j k blocks cycles s u t xs ys zs _ _ _ act le regs frame _ ih =>
    have count := ih.count
    have size := act.extendsList.length_le
    have bound := ih.bound
    have guard : guardCost g s j ≤ 1 := by unfold guardCost; split <;> decide
    refine ⟨ih.toResult,regs.trans ih.regs (by decide) (fun _ e => e),
      frame.trans ih.kept,by omega,?_⟩
    unfold price at bound ⊢
    rw [Nat.mul_succ]
    omega
  | @insert n fuel i j k blocks cycles s u t xs ys _ live _ _ saved frame le _ ih =>
    have count := ih.count
    rw [refresh_length] at count
    have size := live.cur.room
    have limit := live.limit
    have bound := ih.bound
    have cost : HT3.Matched.writeCost s ≤ 7 := by unfold HT3.Matched.writeCost; split <;> decide
    refine ⟨⟨ih.pc,ih.cursor,ih.mode,ih.used,ih.output,ih.size,ih.current,?_⟩,
      saved.regs.trans ih.regs (by decide) (fun _ e => e),frame.trans ih.kept,by omega,?_⟩
    · rw [ih.endEq]; omega
    · unfold price at bound ⊢
      rw [Nat.mul_succ]
      omega

end Alias29.U2752.OwnerLoop

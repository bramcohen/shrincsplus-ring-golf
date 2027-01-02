import VerifierPairCode

/-! Run the actual writer, keeping the endpoint and slot cursors.
Neither the unused endpoint on even rows nor the right endpoint
of the padded slot on odd rows is read. -/
namespace Alias29.U2752.Verifier.Pairs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row
open PairWrite
open LayerDraw (partAt)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

variable {u : MachineState} {l : Fin 4} {tree : Nat} {ys : Ends}

private theorem six (pc : u.pc = 9212) (input : Bank u tree ys (layer l.val).plain) :
    ∃ t, Steps image u 95 95 t ∧ t.pc = 9592 ∧ Frame u t 0 6 ∧
      Cursor t (used (oddRow l) 6) 6 ∧ ∀ j < 6, Filled t tree ys (oddRow l) j := by
  have code : CodeAt image u.pc setup := by rw [pc]; exact partAt 259 5 (by decide)
  obtain ⟨a,start,f,init,after⟩ := boot code
  have cap : (layer l.val).plain ≤ 20 := (active l 0).2.1
  have enough : used (oddRow l) (0+6) ≤ (layer l.val).plain := by
    rcases shape l with ⟨h,_,odd⟩|⟨h,_,odd⟩ <;> rw [h,odd] <;> decide
  have body : CodeAt image a.pc (blocks (oddRow l) 0 6) := by
    rw [after,pc]; exact sixAt _
  have cur : Cursor a (used (oddRow l) 0) 0 := by simpa [used] using init
  obtain ⟨t,run,out⟩ := span body (f.bank (by decide) input cap) cap (by decide) enough cur
  have len : (blocks (oddRow l) 0 6).length = 90 := by cases oddRow l <;> rfl
  rw [len] at run
  refine ⟨t,start.trans run,?_,f.join out.frame le_rfl (by decide),out.cursor,
    fun j hj => out.written j (Nat.zero_le _) hj⟩
  rw [out.pc,len,after,pc]
  rfl

/-- Complete a partially written prefix. The first group still needs
the conditional slot, later groups need one or two full slots. Keep
the cursors as well as the completed prefix for the next group. -/
theorem complete {p n : Nat} {i : Fin 9} (stop : p+n = slots l i)
    (hc : CodeAt image u.pc (blocks (oddRow l) p n))
    (input : Bank u tree ys (need l i)) (cur : Cursor u (used (oddRow l) p) p)
    (prior : ∀ j < p, Filled u tree ys (oddRow l) j) :
    let len := (blocks (oddRow l) p n).length
    ∃ z, Steps image u len len z ∧ z.pc = bump u.pc len ∧ Frame u z p (slots l i) ∧
      Bank z tree ys (need l i) ∧ Cursor z (need l i) (slots l i) ∧ Prefix z tree ys l i := by
  obtain ⟨limit,cap,enough,_⟩ := active l i
  obtain ⟨z,run,out⟩ := span hc input cap (by rwa [stop]) (by rw [stop,enough]) cur
  have fr := out.frame
  rw [stop] at fr
  have pos := out.cursor
  rw [stop,enough] at pos
  refine ⟨z,run,out.pc,fr,fr.bank limit input cap,pos,?_⟩
  intro j hj
  by_cases old : j < p
  · exact fr.earlier limit old (prior j old) (by omega)
  · exact out.written j (by omega) (by omega)

def scratch := .x5 :: PairWrite.clobber

structure Written (u t : MachineState) (tree : Nat) (ys : Ends) (l : Fin 4) : Prop where
  pc : t.pc = 9652
  bank : Bank t tree ys (layer l.val).plain
  pairs : Prefix t tree ys l 0
  cursor : Cursor t (layer l.val).plain (layer l.val).pairs
  regs : RegsPreserved scratch u t
  mem : ∀ w, (∀ p < (layer l.val).pairs, ∀ off ∈ PairWrite.fixed, w ≠ dst p off) →
    t.getMem w = u.getMem w

theorem write (pc : u.pc = 9212) (input : Bank u tree ys (layer l.val).plain)
    (count : u.getReg .x3 = BitVec.ofNat 64 (layer l.val).plain) :
    ∃ z, Steps image u (cost l) (cost l) z ∧ Written u z tree ys l := by
  obtain ⟨t,first,endPc,fr,cursor,prior⟩ := six pc input
  obtain ⟨test,whereTo,keep⟩ := branch endPc ((fr.regs .x3 (by decide)).trans count)
  obtain ⟨eq,bill,exit⟩ := layout l
  let a := parity.res.toState t
  have bank := fr.bank (by decide) input (active l 0).2.1
  have live : Bank a tree ys (need l 0) := ⟨bank.treeWord,bank.lo,bank.mid,bank.bit⟩
  have cur : Cursor a (used (oddRow l) 6) 6 := ⟨cursor.fromPtr,cursor.toPtr,cursor.mask⟩
  have tail : CodeAt image a.pc (blocks (oddRow l) 6 (extra l)) := by
    rw [show a.pc = _ from whereTo]; exact paddedAt l
  have earlier : ∀ j < 6, Filled a tree ys (oddRow l) j :=
    fun j hj d hd => prior j hj d hd
  obtain ⟨z,last,endAt,fin,kept,pos,pairs⟩ := complete eq tail live cur earlier
  have regs : RegsPreserved scratch u a := fr.regs.trans keep (by decide) (by decide)
  refine ⟨z,?_,⟨?_,kept,pairs,pos,regs.trans fin.regs (fun _ h => h) (by decide),?_⟩⟩
  · rw [← bill]
    exact (first.trans test).trans last
  · rw [endAt,show a.pc = _ from whereTo,exit]
  · intro w untouched
    have h : ∀ p < slots l 0, ∀ off ∈ PairWrite.fixed, w ≠ dst p off := untouched
    exact (fin.mem w (fun j _ hj => h j hj)).trans
      (fr.mem w (fun j _ hj => h j (by omega)))

end Alias29.U2752.Verifier.Pairs

import SignLogCapMeterUse2752
import Top2752ScanUseLookup

/-! One hit and its exact contribution to the growing list. Reuse appends
one output without a HASH. Absence appends a fresh entry and one output,
issuing one HASH block. Both continue on the next column or finish full. -/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.TopBatch.Next (clob)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

variable {im : Image} {b : Word} {T : Leaves} {P : Nat} {F le re : List Ent}
  {lx ly : Nat → Ent → Nat × Nat} {cx cy : Nat} {Lu Ru : List Nat}
  {m t : MachineState} {es : List Ent} {out : List Nat} {i j : Nat}

/-- Split off one pair without changing the search prefix of the tail. -/
theorem useB_cons_bind (P : Nat) (le re F : List Ent) (p : Nat × Nat)
    (ps : List (Nat × Nat)) (es : List Ent) (out : List Nat) :
    useB P le re F (p :: ps) es out =
      (useB P le re F [p] es out >>= fun z => useB P le re F ps z.1 z.2) := by
  cases found : F.findIdx? (fun e => e.li == p.1 && e.ri == p.2) with
  | none =>
    rw [useB_new (p := p) found, useB_new (p := p) found, bind_assoc]
    simp only [useB_nil, pure_bind]
  | some l => rw [useB_reuse (p := p) found, useB_reuse (p := p) found, useB_nil, pure_bind]

private theorem reuse_away (hP : P < 412) (room : out.length < HT3.Frames.capacity P)
    {l : Nat}
    (mem : t.mem = (TopBatch.put (TopBatch.put m (outAt P + 4 * out.length) (ptrP P l))
      (0x92000 + 64 * P + 52) (outAt P + 4 * out.length + 4)).mem) :
    ∀ p, Away P p → t.getMem p = m.getMem p := by
  obtain ⟨-, al, -, hi, -⟩ := out_facts P (by omega)
  have pos : TopBatch.Valid (outAt P + 4 * out.length) := ⟨by omega, by omega⟩
  have used : TopBatch.Valid (0x92000 + 64 * P + 52) := ⟨by omega, by omega⟩
  rintro p ⟨-, fr, arr⟩
  rw [getMem_of_mem mem, TopBatch.mem_other _ _ used p (by omega),
    TopBatch.mem_other _ _ pos p (by omega)]

/-- Execute exactly the first matching pair of usable children. The
length of the output grows by one in either case. Only an insertion
increases the entry count, and that increase equals the block count. -/
theorem CombAt.one_hit (code : HT3.Matched.Blocks im b) (hP : 2 ≤ P) (hP2 : P < 412)
    (h : CombAt T P F le re lx ly cx cy Lu Ru m es out) (pc : m.pc = TopCombine.loc b 324)
    (room : out.length < HT3.Frames.capacity P) (bound : es.length ≤ F.length + out.length)
    (hi : i < Lu.length) (hj : j < Ru.length)
    (x29 : m.getReg .x29 = TopBatch.w (outAt (2 * P) + 4 * i))
    (x31 : m.getReg .x31 = TopBatch.w (outAt (2 * P + 1) + 4 * j))
    (hit : TopCombine.label m .x29 = TopCombine.label m .x31) :
    SimRun im m (useB P le re F [(Lu[i], Ru[j])] es out)
      (7 * F.length + 16 + (43 + (7 * es.length + 8) + 7))
      (fun t z cost => CombAt T P F le re lx ly cx cy Lu Ru t z.1 z.2 ∧
        z.2.length = out.length + 1 ∧ es.length + cost.blocks = z.1.length ∧
        cost.blocks ≤ 1 ∧ Fair cost ∧ RegsPreserved (tipRegs ++ clob) m t ∧
        (∀ p, Away P p → t.getMem p = m.getMem p) ∧
        ((t.pc = TopCombine.loc b 324 ∧ out.length + 1 < HT3.Frames.capacity P ∧
            t.getReg .x29 = TopBatch.w (outAt (2 * P) + 4 * i) ∧
            t.getReg .x31 = TopBatch.w (outAt (2 * P + 1) + 4 * (j+1))) ∨
          (t.pc = TopCombine.loc b 351 ∧ out.length + 1 = HT3.Frames.capacity P))) := by
  obtain ⟨_,t,k,step,limit,regs,result⟩ := h.hit_lookup code.batch hP hP2 pc room hi hj x29 x31 hit
  rcases result with ⟨miss,atNew,mem,kept,left,right,row,col⟩ | ⟨l,found,_,kept,mem,exit⟩
  · rw [useB_new (p := (Lu[i],Ru[j])) miss]
    have fresh : es.length < 2 * HT3.Frames.capacity P := by have := h.fcap; omega
    have turn := Meter.fresh_turn1 code hP hP2 kept atNew room fresh hi hj left right row col
    let pack := fun e : Ent => (es ++ [e], out ++ [es.length])
    have got := SimRun.map pack turn
    rw [map_eq_bind_pure_comp] at got
    refine (SimRun.steps_then step got).conseq (by omega) ?_
    rintro u z cost ⟨fee,⟨e,⟨after,_,_,r29,r31,keptR,away,pc',fair,blocks⟩,rfl⟩,_,rfl⟩ _
    refine ⟨after, by simp [pack], by simp [pack, ExecCost.add, blocks],
      by simp [ExecCost.add, blocks], Fair.add (fair_steps step) fair.fair,
      regs.trans keptR (by decide) (by decide),
      fun p hp => (away p hp).trans (getMem_of_mem mem p), ?_⟩
    rcases pc' with ⟨loc,space⟩ | full
    · exact .inl ⟨loc,space,r29.trans row,r31.trans col⟩
    · exact .inr full
  · rw [useB_reuse (p := (Lu[i],Ru[j])) found, useB_nil]
    refine (SimRun.of_steps_val (es, out ++ [l]) step).conseq (by omega) ?_
    rintro u z cost ⟨rfl,rfl,rfl⟩ _
    exact ⟨kept, by simp, rfl, Nat.zero_le 1, fair_steps step,
      regs.mono (by decide),
      reuse_away hP2 room mem,exit⟩

#print axioms useB_cons_bind
#print axioms CombAt.one_hit
end Alias29.U2752.Top.Mem

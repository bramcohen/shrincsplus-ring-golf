import SignLogHT3BatchPayload2752

/-! See SignLogHT3BatchOccupied2752.md. The setup endpoint is
identified by determinism as in HT3LoopBatchLinks2752. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open Alias29.U2752.HT3
open Alias29.U2752.HT3.Loop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read Valid w small)
open TopCombine (loc)
open TopHash (start slot)
open Uniform2752.JoinLabel
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1650000

variable {im : Image} {b : Word} {s t u v : MachineState} {g : HT3.Loop.Layout}
variable {p m n i j k : Nat} {xs ys : Items} {c : ExecCost} {a : BitVec 256}


theorem batchPayloads (code : Matched.Blocks im b) (pc : s.pc = loc b 300)
    (input : HT3.Loop.Input g p m s) (batch : HT3.Loop.Batch im b g p m s t ys c) :
    Payloads g s t (g.r+c.blocks) := by
  obtain ⟨u,_,st,tr,rfl⟩ := batch.trace
  obtain ⟨v,init,_,mem,_⟩ := begin_batch code pc input
  have same : u = v := by
    have e := congrArg (evalWithAnswerFn (fun _ => 0)) ((st.execute 0).symm.trans (init.execute 0))
    rw [show Riscv.execute im 0 u = pure _ from rfl,show Riscv.execute im 0 v = pure _ from rfl,
      map_pure,map_pure] at e
    exact congrArg Execution.state e
  subst v
  have := g.frame.2.1
  have := g.frame.2.2
  have := g.children.2
  have := g.slots.2
  have := g.array.2
  simp only [ExecCost.add,Nat.zero_add]
  refine payloadHistory tr code input.toBounds ⟨⟨le_rfl,by omega⟩,?_,fun _ lo lt => by omega⟩
  intro k lt d hd
  obtain ⟨pos,_,_⟩ := wordBounds (k := k) input.toBounds (by omega) hd
  refine (congrFun mem _).trans ?_
  exact TopBatch.mem_other _ _ (n := g.f+44) ⟨by omega,by omega⟩ _ (by omega)

private theorem ptrOfRead {v : Word} {j z : Nat}
    (eq : extractWord32 v j = (w (read s z)).truncate 32) :
    Signer.SaveTop.ptr v j = w (read s z) := by
  have bound : read s z < 2^32 := (s.getWord32 (w z)).isLt
  have pos : (w (read s z)).toNat = read s z := by
    rw [TopBatch.w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [Signer.SaveTop.ptr,eq,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),
    BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,pos,Nat.mod_eq_of_lt bound]

theorem batchOccupied {cc : ExecCost} (code : HT3.Matched.Blocks im b)
    (pc : s.pc = TopCombine.loc b 300) (input : HT3.Loop.Input g p m s)
    (batch : HT3.Loop.Batch im b g p m s t ys cc) (i : Nat) (hi : i < g.r+cc.blocks) :
    let x := TopBatch.w (g.a+32*i)
    (i < g.r → ∀ k : Word, k = 0 ∨ k = 8 ∨ k = 16 →
      t.getMem (x+k) = s.getMem (x+k)) ∧
    (g.r ≤ i → ∃ l < g.m, ∃ r < g.n,
      (Signer.TopTokens.child (t.getMem x) (t.getMem (x+8))).toNat < 131 * 2^120 ∧
      Signer.SaveTop.ptr (t.getMem (x+16)) 0 = TopBatch.w (TopBatch.read s (g.row l)) ∧
      Signer.SaveTop.ptr (t.getMem (x+16)) 1 = TopBatch.w (TopBatch.read s (g.col r))) := by
  have r := batchPayloads code pc input batch
  refine ⟨r.old i,?_⟩
  intro lo
  have links := ((batch.linked code pc input).links i hi).resolve_left
    (fun old => Nat.not_lt_of_le lo old.1)
  obtain ⟨⟨l,hl,left⟩,⟨j,hj,right⟩⟩ := links
  exact ⟨l,hl,j,hj,r.fresh i lo hi,ptrOfRead left,ptrOfRead right⟩

#print axioms batchPayloads
#print axioms batchOccupied
end Alias29.U2752.SignerLog.HT3Walk

import SignStoreOwnerTree
import WordMem

/-! Read back the first frame on each row. Later frames in the row
and later rows cannot overwrite any byte of an earlier frame. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

variable {s t u : MachineState} {i n : Nat} {leaf : Bool}

def rd (s : MachineState) (i : Nat) (k : Word) (half : Nat) : BitVec 32 :=
  extractWord32 (s.getMem (framePtr i+k)) half

def child (i : Nat) (leaf : Bool) :=
  if leaf then 0 else (atByte i <<< (7 : Nat)) + 0x101000

structure Face (i : Nat) (leaf : Bool) (a b owner : Word) (s : MachineState) : Prop where
  start : rd s i 0#64 0 = a.truncate 32
  finish : rd s i 0#64 1 = a.truncate 32
  limit : rd s i 8#64 0 = (a+b).truncate 32
  left : rd s i 16#64 0 = (child i leaf).truncate 32
  step : s.getMem (framePtr i + 24#64) = 0
  number : leaf = true → rd s i 40#64 0 = owner.truncate 32

def Prior (i : Nat) (s t : MachineState) :=
  ∀ a : Word, a.toNat < 0x101000 + 64*i → t.getMem a = s.getMem a

theorem Prior.trans {j : Nat} (f : Prior i s t) (g : Prior j t u) (h : i ≤ j) : Prior i s u :=
  fun a ha => (g a (by omega)).trans (f a ha)

theorem Prior.face {a b o : Word} {j : Nat} (g : Prior j s t)
    (h : i < j) (f : Face i leaf a b o s) : Face i leaf a b o t := by
  have eq (off : Word) (lt : off.toNat < 64) :
      t.getMem (framePtr i+off) = s.getMem (framePtr i+off) := by
    apply g
    rw [BitVec.toNat_add,framePtr,atByte,BitVec.toNat_ofNat]
    exact lt_of_le_of_lt (Nat.mod_le _ _)
      (lt_of_le_of_lt (Nat.add_le_add_right (Nat.mod_le _ _) _) (by omega))
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [rd,eq _ (by decide)]; exact f.start
  · rw [rd,eq _ (by decide)]; exact f.finish
  · rw [rd,eq _ (by decide)]; exact f.limit
  · rw [rd,eq _ (by decide)]; exact f.left
  · rw [eq _ (by decide)]; exact f.step
  · intro e
    rw [rd,eq _ (by decide)]; exact f.number e

private theorem low (old x : Word) :
    extractWord32 (StoreKind.w.merge old 0 x) 0 = x.truncate 32 :=
  (extractWord32_replaceWord32_same old _).1

private theorem high (old x : Word) :
    extractWord32 (StoreKind.w.merge old 4 x) 1 = x.truncate 32 :=
  (extractWord32_replaceWord32_same old _).2

private theorem other (old x : Word) :
    extractWord32 (StoreKind.w.merge old 4 x) 0 = extractWord32 old 0 :=
  (extractWord32_replaceWord32_other old _).2

theorem Effect.face (store : Effect (body leaf) s t) (c : Cursor i s)
    (heap : s.getReg .x13 = 0x101000) :
    Face i leaf (s.getReg .x9) (s.getReg .x16) (s.getReg .x14) t := by
  obtain ⟨r,run,eq⟩ := store
  cases leaf
  · have same : r = inner.res := Option.some.inj (run.symm.trans inner)
    rw [same] at eq
    rw [eq]
    constructor
    case number => intro h; cases h
    all_goals
      simp +decide only [rd,SymState.toState_getMem,inner.res,memEval_cons,memEval_nil,Addr.eval,
        E.eval,BinOp.eval,c.ptr,c.reg,heap,BitVec.add_right_inj,child,if_false,if_true,low,high,other]
      try rfl
  · have same : r = lastRow.res := Option.some.inj (run.symm.trans lastRow)
    rw [same] at eq
    rw [eq]
    constructor
    all_goals
      simp +decide only [rd,SymState.toState_getMem,lastRow.res,memEval_cons,memEval_nil,Addr.eval,
        E.eval,BinOp.eval,c.ptr,c.reg,heap,BitVec.add_right_inj,child,if_false,if_true,low,high,other]
      try rfl

def advance (a b d : Word) := a + b + b + d + d

structure Moving (i : Nat) (leaf : Bool) (s t : MachineState) : Prop where
  prior : Prior i s t
  keep : ports t = ports s
  base : t.getReg .x13 = s.getReg .x13
  number : leaf = false → t.getReg .x14 = s.getReg .x14
  records : t.getReg .x16 = s.getReg .x16
  tags : t.getReg .x17 = s.getReg .x17

theorem Effect.move (store : Effect (body leaf) s t) (c : Cursor i s) (lt : i < 128) :
    Moving i leaf s t ∧
    t.getReg .x9 = advance (s.getReg .x9) (s.getReg .x16) (s.getReg .x17) := by
  have away (a : Word) (ha : a.toNat < 0x101000 + 64*i) (k : Word)
      (small : k.toNat ≤ 56) : a ≠ s.getReg .x4 + k := by
    rintro rfl
    rw [BitVec.toNat_add,c.ptr_nat lt,Nat.mod_eq_of_lt (by omega)] at ha
    omega
  obtain ⟨r,run,eq⟩ := store
  cases leaf
  · have same : r = inner.res := Option.some.inj (run.symm.trans inner)
    rw [same] at eq
    rw [eq]
    refine ⟨⟨?_,rfl,rfl,fun _ => rfl,rfl,rfl⟩,rfl⟩
    intro a ha
    apply memEval_frame
    simp only [inner.res,List.mem_cons,List.not_mem_nil,or_false]
    rintro x (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp only [Addr.eval,E.eval] <;>
      exact away _ ha _ (by decide)
  · have same : r = lastRow.res := Option.some.inj (run.symm.trans lastRow)
    rw [same] at eq
    rw [eq]
    refine ⟨⟨?_,rfl,rfl,by simp,rfl,rfl⟩,rfl⟩
    intro a ha
    apply memEval_frame
    simp only [lastRow.res,List.mem_cons,List.not_mem_nil,or_false]
    rintro x (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp only [Addr.eval,E.eval] <;>
      exact away _ ha _ (by decide)

end Alias29.U2752.Signer.Scan.Stores.Owner

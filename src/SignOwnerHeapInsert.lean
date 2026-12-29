import SignOwnerHeapSeek

/-! A first-pass hit at a nonroot parent executes one pair request
and an insertion, including a possibly nonempty twin scan. Preserve
the saved cursor and all list lengths except the parent's. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Heap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (word Span loc Kept)
open Uniform2752.JoinLabel (divisor)
open Lazy (frame_nat frame_span)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {h : Height} {s t u : MachineState} {i j k n m r cap : Nat} {c : Nat → Nat}
open OracleComp OracleSpec TopHash
open Attached.Route (WalkFrame OwnerInputs Counter)
open Lazy (source peer count)

private theorem insertRun {b : Word} (q : Hash) (site : OwnerMatched.Site b i)
    (pc : s.pc = loc b i) (pair : PairReady s) (tab : HT3.Matched.Table s n m)
    (mode : s.getReg .x7 = 0) :
    ∃ t cost, cost ≤ 7*n+65 ∧ (n = 0 → cost = 64) ∧ OwnerLoop.Run q s t 1 cost ∧
      OwnerMatched.Inserted b i s t (q (OwnerMatched.request s)) n m := by
  by_cases empty : n = 0
  · subst n
    obtain ⟨t,run,out⟩ := OwnerMatched.insert_empty q site pc pair tab mode
    exact ⟨_,64,by decide,fun _ => rfl,run,out⟩
  have call := pair.call_shared site.pair (pc.trans OwnerMatched.at_entry.symm)
  let y := pairState s (OwnerMatched.origin b i)
  obtain ⟨t,k,bound,st,out⟩ := OwnerMatched.after_hash site pc pair tab (q (OwnerMatched.request s))
  rw [mode,show TopTwins.charge 0 = 3 by decide] at st
  have one : (hashInput y).blocks = 1 := by rw [show hashInput y = _ from call.input]; rfl
  have tail : FixedSegment image q (Eq t) y 1 (47+(k+3)+0) := by
    rw [← one,← Nat.add_zero (hashInput y).blocks]
    refine .hash call.op call.ports.mode call.valid ?_
    rw [show hashInput y = _ from call.input]
    exact .steps st (.next rfl)
  refine ⟨t,60+(k+3),by omega,by omega,⟨?_,by omega,?_,?_⟩,out⟩
  · rw [show 60+(k+3) = 13+(47+(k+3)+0) by omega]
    exact .steps call.prep tail
  · intro fuel
    rw [show fuel+(60+(k+3)-17*1) = fuel+(29+(k+3))+1+13 by omega,
      call.prep.execute,evalWithAnswerFn_map,execute_hash _ call.op call.ports.mode call.valid,
      evalWithAnswerFn_bind,evalWithAnswerFn_map,call.input]
    change ((evalWithAnswerFn q (Riscv.execute image (fuel+(29+(k+3)))
      (writeHash y (q (OwnerMatched.request s))))).charge 130 1).charge 13 0 = _
    rw [st.execute,evalWithAnswerFn_map]
    simp only [charge_charge]
    congr 1
    omega
  · intro R steps hash join
    have asked := hash call.op call.ports.mode call.valid one
    rw [call.input] at asked
    exact join (steps call.prep) (join asked (steps st))

theorem Inventory.available (v : Inventory h s c) (hi : j < h.count)
    (b : Lazy.Row s j n k) : Available c j n := by
  have len (i : Nat) (lo : 1 ≤ i) (lt : i < 2*h.count) (r : Nat) (a : Lazy.Records s i r) :
      r ≤ c i := by
    have bound : beginAt s i + 32*r ≤ endAt s i := a.formed
    have := (v.cells i lo lt).count
    omega
  have := b.low
  exact ⟨len _ (by unfold source; omega) (by unfold source; omega) _ b.input,
    len _ (by unfold peer; omega) (by unfold peer; omega) _ b.others⟩

def Outside (s t : MachineState) :=
  ∀ x : Word, x.toNat < 0x2000 ∨ (0x2060 ≤ x.toNat ∧ x.toNat < 0x101000) ∨ 0x800000 ≤ x.toNat →
    t.getMem x = s.getMem x

theorem Outside.inputs (k : Outside s t) : OwnerInputs s t := fun x hx => k x (by omega)

theorem Outside.walk (k : Outside s t) {A : Word → Prop}
    (support : ∀ x, A x → Retained x) (base : t.getReg .x2 = s.getReg .x2)
    (ctrl : t.getReg .x3 = s.getReg .x3) : WalkFrame A s t := by
  refine ⟨base,ctrl,k _ (by decide),k _ (by decide),?_⟩
  intro x hx
  apply k
  rcases hx with (retry|high)|history|extra|counter|fields
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at retry
    rcases retry with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · omega
  · unfold Bitmap.Region at history; omega
  · have := support x extra
    unfold Retained at this; omega
  · simp only [Counter,List.mem_cons,List.not_mem_nil,or_false] at counter
    rcases counter with rfl|rfl|rfl|rfl|rfl <;> decide
  · rcases fields with data|data|rfl
    · omega
    · omega
    · decide

structure Appended (h : Height) (q : Hash) (s t : MachineState) (c : Nat → Nat)
    (j n k cost : Nat) : Prop where
  bound : cost ≤ 7*c j+65
  empty : c j = 0 → cost = 64
  path : OwnerLoop.Run q s t 1 cost
  result : ∃ m, HT3.Matched.Table s (c j) m ∧
    OwnerMatched.Inserted h.seek 90 s t (q (OwnerMatched.request s)) (c j) m
  pc : t.pc = loc h.seek 18
  ptr : t.getReg .x4 = framePtr j
  active : Active h t (bump c j 1)
  next : Lazy.Row t j n k
  saved : word t (framePtr j) 28 = Lazy.partner t j n k
  update : Update s t j 1
  outside : Outside s t

theorem Appended.walk {q : Hash} {A : Word → Prop} (x : Appended h q s t c j n k r)
    (support : ∀ x, A x → Retained x) : WalkFrame A s t := by
  obtain ⟨_,_,out⟩ := x.result
  exact x.outside.walk support (out.regs _ (by decide)) (out.regs _ (by decide))

theorem Active.insert (v : Active h s c) (lo : 1 < j) (hi : j < h.count)
    (room : endAt s j < limitAt s j) (b : Lazy.Row s j n k) (a : Lazy.Hit h s t j n k r)
    (q : Hash) : ∃ u cost, Appended h q t u c j n (k+r+1) cost := by
  have small := b.high
  have near : j < 128 := by omega
  have vt := v.changed (by omega) (by omega) a.toChange
  have room' : endAt t j < limitAt t j := by
    have z := (a.openAt near (.inr (by rw [BitVec.ult,decide_eq_true_eq]; exact room))).resolve_left
      (by omega)
    rw [BitVec.ult,decide_eq_true_eq] at z
    exact z
  obtain ⟨m,tab⟩ := vt.toInventory.table lo hi a.ptr room'
  have ready := a.ready b lo v.ports
  obtain ⟨u,cost,bound,empty,run,out⟩ := insertRun q (.owner h.site) a.pc ready tab vt.pass
  have update := insert_update vt.toInventory (by omega) (by omega) a.ptr room' tab out
  have keep := insert_keep vt.toInventory (by omega) (by omega) a.ptr room' tab out
  have vu : Active h u (bump c j 1) :=
    ⟨vt.toInventory.append update (by omega) (by omega) room',
      (out.regs _ (by decide)).trans vt.base,(out.regs _ (by decide)).trans vt.root,
      (out.regs _ (by decide)).trans vt.pass,out.receipt.toAnswer.toPorts⟩
  have same : u.getMem (framePtr j+24) = t.getMem (framePtr j+24) := by
    apply keep
    · have frame := frame_nat near
      have d : (24 : Word).toNat = 24 := rfl
      rw [BitVec.toNat_add_of_lt (by omega)]; omega
    · simp
  have saved := a.saved b
  have avail : Available (bump c j 1) j n := by
    have ok := v.toInventory.available hi b
    unfold Available at ok ⊢
    simp only [bump]
    split <;> split <;> omega
  refine ⟨u,cost,bound,empty,run,⟨m,tab,out⟩,?_,(out.regs _ (by decide)).trans a.ptr,vu,
    vu.row (by omega) hi ?_ avail a.bound,?_,update,?_⟩
  · rw [out.pc,OwnerMatched.destination,vt.pass,if_pos rfl]
  · rw [word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,same]
    exact saved.1.step
  · rw [word,show alignToDword (BitVec.ofNat 64 28) = 24 from rfl,same,Lazy.partner,Lazy.record,
      update.first (by unfold peer; omega)]
    exact saved.2
  · intro x hx
    apply keep x (by omega)
    intro eq
    rw [eq,frame_nat near] at hx
    omega

#print axioms Active.insert
#print axioms Outside.walk
end Alias29.U2752.Signer.Scan.Stores.Owner.Heap

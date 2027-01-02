import SignOwnerSecond

/-! The first two tips each append one fresh label. The second call
preserves the parent cursor and the entire first list record. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {h : Height} {s t u v w : MachineState} {q : Hash}

theorem Increment.clear (inc : Increment h s t) {o : Nat} (ho : o < 64)
    (before : Menu.Clear o s) : Menu.Clear o t := by
  intro j hj
  apply Eq.trans _ (before j hj)
  apply inc.outside
  left
  rw [Menu.flag,Menu.ptr,atByte,BitVec.toNat_add,BitVec.toNat_ofNat,
    show (56 : Word).toNat = 56 from rfl,Nat.mod_eq_of_lt
    (show 0x80000 + 64*(128*o+j) < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem SecondVisit.price (a : SecondVisit h s t) (empty : Menu.Clear 1 s) :
    Menu.price (OwnerMenu.args t h.secondFrame h.secondList 0) t = 49 := by
  apply Menu.Clear.price _ a.entry.valid a.params
  simp only [OwnerMenu.args,a.adjacent.number]
  exact a.toIncrement.clear (by decide) empty

structure RightReturn (h : Height) (s t : MachineState) : Prop where
  pc : t.pc = TopSeek.loc h.seek 18
  node : t.getReg .x4 = h.secondPtr
  root : t.getReg .x6 = 0x101040
  pass : t.getReg .x7 = 0
  twin : t.getReg .x26 = 0
  radix : t.getReg .x27 = 131
  parent : TopSeek.word t h.secondPtr 20 = h.parentPtr
  step : t.getMem (h.parentPtr+24) = 1
  first : OwnerTip.read t h.firstFrame = h.firstList
  firstEnd : OwnerTip.read t (h.firstFrame+4) = h.firstList+32
  firstFresh : OwnerTip.read t (h.firstList+28) = 0
  left : ∀ x : Word, h.firstList ≤ x.toNat → x.toNat < h.firstList + 32 → t.getMem x = s.getMem x
  second : OwnerTip.read t h.secondFrame = h.secondList
  secondEnd : OwnerTip.read t (h.secondFrame+4) = h.secondList+32
  secondFresh : OwnerTip.read t (h.secondList+28) = 0

theorem SecondVisit.resume (a : SecondVisit h s t) (prior : Resumed h q v s)
    (out : OwnerMenu.Result q t w u h.tip h.secondFrame h.secondList 0) :
    RightReturn h s u := by
  have keep (x : Word) (range : 0x101000 ≤ x.toNat ∧ x.toNat < h.secondList ∧
      x.toNat ≠ h.secondFrame) : u.getMem x = t.getMem x :=
    out.frame x (a.entry.outside x (by omega)) range.2.2 (.inl (by omega))
      (fun i eq => by cases eq)
  have old (x : Word) (range : 0x101000 ≤ x.toNat ∧ x.toNat < h.secondList ∧
      x.toNat ≠ h.secondFrame) (ne : x ≠ h.parentPtr+24) : u.getMem x = s.getMem x :=
    (keep x range).trans (a.mem x ne)
  have unchanged (f : Nat) (range : 0x101000 ≤ (alignToDword (OwnerTip.w f)).toNat ∧
      (alignToDword (OwnerTip.w f)).toNat < h.secondList ∧
      (alignToDword (OwnerTip.w f)).toNat ≠ h.secondFrame)
      (ne : alignToDword (OwnerTip.w f) ≠ h.parentPtr+24) : OwnerTip.read u f = OwnerTip.read s f := by
    rw [OwnerTip.read,OwnerTip.read,getWord32_eq,getWord32_eq,old _ range ne]
  refine ⟨?_,(out.saved _ (by decide)).trans a.entry.ptr,(out.saved _ (by decide)).trans a.root,
    (out.saved _ (by decide)).trans a.pass,?_,out.divisor.trans a.radix,?_,?_,?_,?_,?_,?_,
    out.start,?_,?_⟩
  · rw [out.pc,OwnerTip.dispatch,if_pos a.pass]; cases h <;> rfl
  · exact out.twins.trans a.twin
  · rw [TopSeek.word,keep _ (by cases h <;> decide)]; exact a.adjacent.rightParent
  · exact (keep _ (by cases h <;> decide)).trans a.stored
  · exact (unchanged _ (by cases h <;> decide) (by cases h <;> decide)).trans prior.start
  · exact (unchanged _ (by cases h <;> decide) (by cases h <;> decide)).trans prior.finish
  · exact (unchanged _ (by cases h <;> decide) (by cases h <;> decide)).trans prior.fresh
  · intro x lo hi
    have sep : 0x101000 ≤ h.firstList ∧ h.secondFrame < h.firstList ∧
        h.firstList + 32 ≤ h.secondList ∧ (h.parentPtr+24).toNat < h.firstList := by
      cases h <;> decide
    exact old _ (by omega) (by intro eq; rw [eq] at lo; omega)
  · simpa only [Nat.mul_zero,Nat.add_zero] using out.last
  · simpa only [Nat.mul_zero,Nat.add_zero,OwnerMenu.plan,OwnerTip.search,
      Option.isSome_none,Bool.false_eq_true,if_false] using out.twin

end Alias29.U2752.Signer.Scan.Stores.Owner

import SignLogOwnerRows2752

/-! The two straight-line parts of the installed owner finish, on either
side of the shared clear. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Heap (Inventory headPtr)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def front (h : Height) := h.seek - 24
def resume (h : Height) := h.seek - 12

private def enter (h : Height) : Result :=
  (symRun {} ((finish h).take 3) (front h) 3).get (by cases h <;> decide +kernel)

private theorem enter_ok (h : Height) :
    symRun {} ((finish h).take 3) (front h) 3 = some (enter h) := (Option.some_get _).symm

private def leave (h : Height) : Result :=
  (symRun {} ((finish h).drop 3) (resume h) 3).get (by cases h <;> decide +kernel)

private theorem leave_ok (h : Height) :
    symRun {} ((finish h).drop 3) (resume h) 3 = some (leave h) := (Option.some_get _).symm

variable {h : Height} {s t : MachineState} {c : Nat → Nat}

private theorem call_layout (inv : Inventory h s c) (root : s.getReg .x6 = 0x101040)
    (same : t.getReg .x6 = s.getReg .x6) (mem : t.mem = s.mem) :
    LogHeads.Layout t (headPtr s 2) (headPtr s 3) := by
  have a := inv.head_layout root
  have eq (p x : Word) : LogHeads.field t p x = LogHeads.field s p x := by
    unfold LogHeads.field
    rw [show t.getMem (p+x) = s.getMem (p+x) from congrFun mem _]
  constructor <;> try simp only [same,eq]
  · exact a.root
  · exact a.child
  · exact a.aligned
  · exact a.first
  · exact a.second
  · exact a.left
  · exact a.right
  · exact a.leftValid
  · exact a.rightValid

theorem finish_run (pc : s.pc = front h) (ctrl : s.getReg .x3 = 0x100000)
    (root : s.getReg .x6 = 0x101040) (inv : Inventory h s c) :
    ∃ t, Steps SignerLog.image s 396 396 t ∧ Seeking h t ∧ t.getReg .x2 = s.getReg .x2 ∧
      ports t = ports s ∧ LogHeads.Cleared (headPtr s 2) (headPtr s 3) 64 s t ∧
      Inventory h t c ∧ Attached.Route.OwnerInputs s t := by
  have start : CodeAt SignerLog.image (front h) ((finish h).take 3) := by
    cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have stop : CodeAt SignerLog.image (resume h) ((finish h).drop 3) := by
    cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  let u := (enter h).toState s
  have first : Steps SignerLog.image s 3 3 u := by
    cases h
    · exact symRun_sound (enter_ok .four) start s pc True.intro
    · exact symRun_sound (enter_ok .five) start s pc True.intro
    · exact symRun_sound (enter_ok .six) start s pc True.intro
  have keep : u.mem = s.mem := by cases h <;> rfl
  have f : u.getReg .x6 = s.getReg .x6 := by cases h <;> rfl
  have ra : u.getReg .x1 = resume h := by cases h <;> rfl
  have link : u.getReg .x1 &&& ~~~1#64 = resume h := by
    rw [ra]
    cases h <;> decide
  have callpc : u.pc = 0x3be8 := by cases h <;> rfl
  obtain ⟨v,middle,out,regs,flag,back,_⟩ :=
    LogHeads.clear heads_at callpc (call_layout inv root f keep)
  let t := (leave h).toState v
  have last : Steps SignerLog.image v 3 3 t := by
    cases h
    · exact symRun_sound (leave_ok .four) stop v (back.trans link) True.intro
    · exact symRun_sound (leave_ok .five) stop v (back.trans link) True.intro
    · exact symRun_sound (leave_ok .six) stop v (back.trans link) True.intro
  have mem : t.mem = v.mem := by cases h <;> rfl
  have cleared : LogHeads.Cleared (headPtr s 2) (headPtr s 3) 64 s t := by
    exact ⟨fun j hj x e => (congrFun mem x).trans (out.zero j hj x e),
      fun x hx => (congrFun mem x).trans ((out.other x hx).trans (congrFun keep x))⟩
  have same (x : Reg) (hx : x ∈ [.x2,.x3,.x4,.x5,.x6,.x7,.x10,.x11,.x12]) :
      t.getReg x = u.getReg x := by
    have saved : v.getReg x = u.getReg x := by
      apply regs x
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [← saved]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    have free : x ∉ LogHeads.changed := by
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    refine Eq.trans ?_ (regs x free)
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases h <;> rfl
  refine ⟨t,(first.trans middle).trans last,?_,?_,?_,cleared,inv.after_clear cleared⟩
  · refine ⟨?_,(same .x3 (by decide)).trans ?_,(same .x4 (by decide)).trans ?_,
      (same .x6 (by decide)).trans (f.trans root),(same .x7 (by decide)).trans ?_,?_,?_,?_⟩
    all_goals cases h <;> first | rfl | exact ctrl | exact root | exact flag
  · exact (same .x2 (by decide)).trans (by cases h <;> rfl)
  · rw [ports, same .x5 (by decide), same .x10 (by decide), same .x11 (by decide),
      same .x12 (by decide)]
    cases h <;> rfl

#print axioms enter_ok
#print axioms leave_ok
#print axioms call_layout
#print axioms finish_run
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows

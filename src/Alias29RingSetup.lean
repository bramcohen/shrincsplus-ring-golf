import Alias29RingRoute
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 210000
set_option maxRecDepth 4200

open FieldTree (stk)
open Dp (MemEqOutside)
open FieldTree.Sr (StackMS MS_TAB_END)
def stack (s : MachineState) := spill.res.toState s
def beginAt (s : MachineState) := init.res.toState (stack s)
def startClob := [Reg.x2,.x5,.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x23,.x24,.x25]
def back (x : Word) : Prop := 2^64-112 ≤ x.toNat ∧ x.toNat%8=0
theorem off {s : MachineState} (hs : StackMS s 112) (x : Word) (h : back x) :
    accessValid (s.getReg .x2 + x) 8 = true ∧
    (s.getReg .x2).toNat-112 ≤ (s.getReg .x2 + x).toNat ∧
    (s.getReg .x2 + x).toNat < (s.getReg .x2).toNat := by
  simp only [StackMS,MS_TAB_END,MEMORY_BYTES] at hs
  unfold back at h
  have := x.isLt
  rw [BitVec.toNat_add]
  refine ⟨accessValid_of_nat _ _ ?_ ?_,?_,?_⟩ <;> (try simp only [BitVec.toNat_add,MEMORY_BYTES]) <;> omega

theorem nohit {s : MachineState} (hs : StackMS s 112) (x : Word) (h : back x)
    (z : Word) (g : (∀ rng ∈ [stk s 112], z.toNat < rng.1 ∨ rng.2 ≤ z.toNat)) :
    z ≠ s.getReg .x2 + x := by
  rintro rfl
  have a := g _ List.mem_cons_self
  have b := (off hs x h).2
  simp only [stk] at a;omega
theorem pushed (s : MachineState) (hp : s.pc = pc 0) (hs : StackMS s 112) :
    Steps Sign.image s 15 15 (stack s) ∧ MemEqOutside [stk s 112] s (stack s) := by
  constructor
  · apply run 0 15 spill (by decide) s hp
    simp only [Result.obligs,spill.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' apply And.intro
    all_goals exact (off hs _ (by unfold back;decide)).1
  · apply Pk.SymState.memEqOutside
    intro kv h
    simp only [spill.res,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [Addr.eval,E.eval]
    all_goals exact nohit hs _ (by unfold back;decide)

def header (x : Word) := (x <<< (8:Nat)) ||| 231#64
theorem head6 (z : MachineState) : (init.res.toState z).getReg .x6 = z.getMem 4368#64 := rfl
theorem head7 (z : MachineState) : (init.res.toState z).getReg .x7 = z.getMem 4360#64 := rfl
theorem word0 (z : MachineState) : (init.res.toState z).getMem 4096#64 = header (z.getMem 4320#64) := rfl
theorem entry (s : MachineState) (hp : s.pc = Sign.PC_CODE_bgs_sign) (hs : StackMS s 112) :
    Steps Sign.image s 34 34 (beginAt s) ∧ (beginAt s).pc = pc 34 ∧ ready (beginAt s) 0 ∧
    (beginAt s).getReg .x23 = 2049#64 ∧ (beginAt s).getReg .x6 = s.getMem 4368#64 ∧
    (beginAt s).getReg .x7 = s.getMem 4360#64 ∧ (beginAt s).getReg .x5 = 0#64 ∧
    (beginAt s).getReg .x11 = 64#64 ∧ (beginAt s).getReg .x12 = 4160#64 ∧
    (beginAt s).getMem 4096#64 = header (s.getMem 4320#64) ∧ (beginAt s).getMem 4112#64 = 0#64 ∧
    RegsPreserved startClob s (beginAt s) ∧ MemEqOutside [(4096,4120),stk s 112] s (beginAt s) := by
  obtain ⟨p,m⟩ := pushed s hp hs
  have h := run 15 19 init (by decide) (stack s) rfl (by simp [Result.obligs,init.res,Oblig.all])
  have u := hs.2.1
  unfold MS_TAB_END at u
  have f (x : Word) (hx : x.toNat < MS_TAB_END) : (stack s).getMem x = s.getMem x := by
    apply m
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stk]
    unfold MS_TAB_END at hx
    omega
  refine ⟨p.trans h,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,(head6 _).trans (f 4368#64 (by decide)),(head7 _).trans (f 4360#64 (by decide)),rfl,rfl,rfl,?_,rfl,?_,?_⟩
  · exact (word0 _).trans (congrArg header (f 4320#64 (by decide)))
  · intro r hr
    cases r <;> first | exact False.elim (hr (by decide)) | rfl
  · intro z hz
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at hz
    have g : z ≠ 4096#64 := by rintro rfl;exact absurd hz.1 (by decide)
    have j : z ≠ 4112#64 := by rintro rfl;exact absurd hz.1 (by decide)
    change (if z=4112#64 then 0#64 else if z=4096#64 then header ((stack s).getMem 4320#64) else (stack s).getMem z) = _
    rw [if_neg j,if_neg g]
    exact m z (by simpa only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] using hz.2)

#print axioms entry
end Alias29.Images.Ring

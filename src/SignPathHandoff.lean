import SymIrAbbrev2752
import SignPathDispatch

namespace Alias29.U2752.Signer.Scan.Attached
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
set_option autoImplicit false
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {l : Layer} {r k i : Nat} {p : Lower.Pairs} {s t u : MachineState}

set_option maxHeartbeats 1400000
set_option maxRecDepth 13000

def advanceCost : Layer → Nat
  | .ht2 | .ht1 => 4
  | .ht0 => 1

def TreeCall (l : Layer) (shift : Nat) (s t : MachineState) :=
  t.pc = treePC l ∧ t.getReg .x1 = resultPC l ∧
  t.getReg .x11 = s.getMem 4320 >>> shift ∧ t.getMem 0x18f8 = 0

def Next (l : Layer) (s t : MachineState) :=
  match l with
  | .ht2 => TreeCall .ht1 19 s t
  | .ht1 => TreeCall .ht0 9 s t
  | .ht0 => t.pc = 0x69cc

def args1 : List (BitVec 32) := [0x02013423,0x81013583,0x0135d593]
def args0 : List (BitVec 32) := [0x02013423,0x81013583,0x0095d593]

abbrev next1.res : Result :=
  ⟨⟨{ RegFile.init with r11 := (bR (.ld (bA (eR .x2) (eC 0xfffffffffffff810))) (eC 19)) }, [((mA .x2 40), (eC 0))], [.valid (mA .x2 0xfffffffffffff810) 8, .valid (mA .x2 40) 8]⟩, (eC 0x1e0c), .fuel, 3, 3⟩
theorem next1 : (symRun {} args1 0x1e00 3) = some next1.res := by rfl
abbrev next0.res : Result :=
  ⟨⟨{ RegFile.init with r11 := (bR (.ld (bA (eR .x2) (eC 0xfffffffffffff810))) (eC 9)) }, [((mA .x2 40), (eC 0))], [.valid (mA .x2 0xfffffffffffff810) 8, .valid (mA .x2 40) 8]⟩, (eC 0x1f70), .fuel, 3, 3⟩
theorem next0 : (symRun {} args0 0x1f64 3) = some next0.res := by rfl
abbrev toRing.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.c 0x69cc#64), .jump, 1, 1⟩
theorem toRing : (symRun {} [0x1210406f] 0x20ac 1) = some toRing.res := by rfl

theorem advance (pc : s.pc = afterReveal l) (base : s.getReg .x2 = 0x18d0) :
    ∃ t, Steps image s (advanceCost l) (advanceCost l) t ∧ Next l s t ∧
      t.getReg .x2 = 0x18d0 ∧ ∀ x, x ≠ 0x18f8 → t.getMem x = s.getMem x := by
  cases l
  · have code : CodeAt image 0x1e00 args1 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
    have go := symRun_sound next1 code s pc (by
      simp only [Result.obligs,next1.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]; decide)
    have run := call (s := next1.res.toState s) (l := .ht1) rfl
    refine ⟨_,go.trans run,⟨rfl,rfl,?_,?_⟩,base,?_⟩
    · change s.getMem (s.getReg .x2 + 0xfffffffffffff810#64) >>> (19 : Nat) = _
      rw [base]; rfl
    · change (next1.res.toState s).getMem 0x18f8 = _
      simp only [Result.toState_getMem,next1.res,memEval,Addr.eval,E.eval,base]
      rfl
    · intro x hx
      change (next1.res.toState s).getMem x = _
      apply Result.toState_getMem_frame
      simp only [next1.res,List.mem_singleton]
      rintro y rfl
      simp only [Addr.eval,E.eval,base]
      exact hx
  · have code : CodeAt image 0x1f64 args0 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
    have go := symRun_sound next0 code s pc (by
      simp only [Result.obligs,next0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]; decide)
    have run := call (s := next0.res.toState s) (l := .ht0) rfl
    refine ⟨_,go.trans run,⟨rfl,rfl,?_,?_⟩,base,?_⟩
    · change s.getMem (s.getReg .x2 + 0xfffffffffffff810#64) >>> (9 : Nat) = _
      rw [base]; rfl
    · change (next0.res.toState s).getMem 0x18f8 = _
      simp only [Result.toState_getMem,next0.res,memEval,Addr.eval,E.eval,base]
      rfl
    · intro x hx
      change (next0.res.toState s).getMem x = _
      apply Result.toState_getMem_frame
      simp only [next0.res,List.mem_singleton]
      rintro y rfl
      simp only [Addr.eval,E.eval,base]
      exact hx
  · have code : CodeAt image 0x20ac [0x1210406f] :=
      CodeAt.of_take (by decide) (by decide) (by decide) rfl
    exact ⟨_,symRun_sound toRing code s pc True.intro,rfl,base,fun _ _ => rfl⟩

theorem Next.shift (next : Next l u t) (same : u.getMem 4320 = s.getMem 4320) : Next l s t := by
  cases l with
  | ht2 | ht1 =>
    obtain ⟨pc,link,arg,pad⟩ := next
    exact ⟨pc,link,by rw [arg,same],pad⟩
  | ht0 => exact next

theorem mark_bounds (l : Layer) :
    0x70678 ≤ markBase l ∧ markBase l + 24*count l ≤ 0x70c90 := by
  cases l <;> decide

theorem revealed.keep (marks : revealed l s u)
    (frame : ∀ x, x ≠ 0x18f8 → t.getMem x = u.getMem x) : revealed l s t := by
  intro i hi
  have bound := mark_bounds l
  have saved (j : Nat) (hj : j ≤ 16) :
      t.getMem (Reveal.atN (markBase l+24*i+j)) = u.getMem (Reveal.atN (markBase l+24*i+j)) := by
    apply frame
    intro e
    have size : 0x70678 ≤ (Reveal.atN (markBase l+24*i+j)).toNat := by
      rw [Reveal.atN_nat (by omega)]; omega
    rw [e] at size; exact absurd size (by decide)
  obtain ⟨a,b,c⟩ := marks i hi
  exact ⟨(saved 0 (by decide)).trans a,(saved 8 (by decide)).trans b,(saved 16 (by decide)).trans c⟩

def unchanged (l : Layer) (k : Nat) (x : Word) : Prop :=
  Lower.Protected (lower l) k x ∧ x ≠ 0x18f8 ∧
    (x.toNat < markBase l ∨ markBase l + 24*count l ≤ x.toNat)

structure Handoff (l : Layer) (r k : Nat) (p : Lower.Pairs) (s t : MachineState) : Prop where
  base : t.getReg .x2 = 0x18d0
  next : Next l s t
  strip : Lower.Strip (lower l) r 0 k (Lower.depth (lower l) r) p s t
  lo : t.getMem (Lower.carrySlot (lower l)) =
    HT3.low (Lower.label (lower l) r p s / Lower.divisor (lower l))
  hi : t.getMem (Lower.carrySlot (lower l)+8) =
    HT3.high (Lower.label (lower l) r p s / Lower.divisor (lower l))
  target : t.getMem 0x18f0 = HT3.word (Lower.label (lower l) r p s % Lower.divisor (lower l))
  nonce : t.getMem (Lower.nonceSlot (lower l)) = Lower.nonce s (Lower.chosen (lower l) r 0 p)
  cursor : t.getMem 0x1908 = HT3.dst (k + Lower.depth (lower l) r)
  marks : revealed l s t
  frame : ∀ x, unchanged l k x → t.getMem x = s.getMem x
  keep : ∀ x, RetryWord x ∨ Bitmap.Region x → t.getMem x = s.getMem x

theorem Handoff.counters (out : Handoff l r k p s t) (x : Word)
    (hx : x ∈ [0x18d0,0x18d8,0x1910,0x1918,0x1920]) : t.getMem x = s.getMem x := by
  apply out.frame
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl <;> cases l <;>
    exact ⟨⟨.inl (by decide),by decide⟩,by decide,.inl (by decide)⟩

theorem assemble {v : MachineState} (a : Inputs l r k p s)
    (path : Lower.Output (lower l) r k p s u)
    (frame : Reveal.Frame u v (markBase l) (markBase l+24*count l)) (marks : revealed l s v)
    (jump : Next l v t) (base : t.getReg .x2 = 0x18d0)
    (pad : ∀ x, x ≠ 0x18f8 → t.getMem x = v.getMem x) : Handoff l r k p s t := by
  have bounds := mark_bounds l
  have room := a.room
  have outside (x : Word) (hx : 0x70c90 ≤ x.toNat) : t.getMem x = u.getMem x := by
    refine (pad _ ?_).trans (frame x (.inr (by omega)))
    intro e; rw [e] at hx; exact absurd hx (by decide)
  have same : v.getMem 4320 = s.getMem 4320 :=
    (frame 4320 (.inl (by cases l <;> decide))).trans
      (path.frame 4320 ⟨.inl (by decide),by cases l <;> decide⟩)
  refine ⟨base,jump.shift same,?_,(outside (Lower.carrySlot (lower l)) (by cases l <;> decide)).trans path.lo,
    (outside (Lower.carrySlot (lower l)+8) (by cases l <;> decide)).trans path.hi,?_,
    (outside (Lower.nonceSlot (lower l)) (by cases l <;> decide)).trans path.leafNonce,?_,marks.keep pad,?_,?_⟩
  · intro q hq
    have size := Lower.dst_nat (k := k+q+1) (by omega)
    have high : 0x70c90 ≤ (HT3.dst (k+q+1)+8).toNat := by
      rw [BitVec.toNat_add,show (8 : Word).toNat = 8 from rfl,Nat.mod_eq_of_lt (by omega)]
      omega
    rw [outside (HT3.dst (k+q+1)) (by omega),outside _ high]
    exact path.strip q hq
  · exact (pad 0x18f0 (by decide)).trans
      ((frame 0x18f0 (.inl (by cases l <;> decide))).trans path.target)
  · exact (pad 0x1908 (by decide)).trans
      ((frame 0x1908 (.inl (by cases l <;> decide))).trans path.path)
  · rintro x ⟨lowerFrame,notPad,outsideMarks⟩
    exact (pad x notPad).trans ((frame x outsideMarks).trans (path.frame x lowerFrame))
  · intro x hx
    have notPad : x ≠ 0x18f8 := by
      rintro rfl
      exact absurd hx (by unfold RetryWord Bitmap.Region; decide)
    have saved := frame.saved (by omega) (by omega)
    exact (pad x notPad).trans ((saved.1 x hx).trans (path.keep (by omega) x hx))

def stepBound (l : Layer) (r : Nat) :=
  684*Lower.depth (lower l) r + 682 + revealSteps l + advanceCost l
def cycleBound (l : Layer) (r : Nat) :=
  699*Lower.depth (lower l) r + 688 + revealCycles l + advanceCost l

/-- The bound starts at the result PC. For HT2 and HT1 it includes
the call instruction and ends before the next tree's first instruction. -/
theorem Inputs.handoff (a : Inputs l r k p s) (pc : s.pc = resultPC l)
    (hit : s.getReg .x10 = 1) :
    ∃ t n c, Steps image s n c t ∧ n ≤ stepBound l r ∧ c ≤ cycleBound l r ∧ Handoff l r k p s t := by
  obtain ⟨u,n,c,go,cap,cc,path⟩ := a.after_dispatch pc hit
  obtain ⟨v,copy,here,x2,frame,marks⟩ := a.reveal path
  obtain ⟨t,call,jump,base,pad⟩ := advance here x2
  unfold stepBound cycleBound
  exact ⟨_,_,_,(go.trans copy).trans call,by omega,by omega,assemble a path frame marks jump base pad⟩

end Alias29.U2752.Signer.Scan.Attached

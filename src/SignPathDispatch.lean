import SignAttachedLink
import SignLowerPath
import SignRevealTop

/-! From a successful tree result through the lower path and the mark
reveal. Digit bounds and all input pointers refer to the result state. -/
namespace Alias29.U2752.Signer.Scan.Attached
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 1400000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {l : Layer} {r k i : Nat} {p : Lower.Pairs} {s t u : MachineState}

def lower : Layer → Lower.Layer
  | .ht2 => .ht2
  | .ht1 => .ht1
  | .ht0 => .ht0

def count : Layer → Nat
  | .ht2 => 22
  | .ht1 => 21
  | .ht0 => 22

def width : Layer → Nat → Nat
  | .ht2 => Reveal.Top.width
  | .ht1 => fun _ => 54
  | .ht0 => fun _ => 43

def markBase : Layer → Nat
  | .ht2 => 0x70a80
  | .ht1 => 0x70888
  | .ht0 => 0x70678

def markValue (l : Layer) (s : MachineState) (i : Nat) : Reveal.Record :=
  match l with
  | .ht2 => Reveal.Top.value (s.getMem 0x1100).toNat i s
  | .ht1 => Reveal.lowerValue s (Reveal.Lower.source .two s i)
  | .ht0 => Reveal.lowerValue s (Reveal.Lower.source .one s i)

def revealed (l : Layer) (s t : MachineState) :=
  ∀ i, i < count l → Reveal.Written t (markBase l + 24*i) (markValue l s i)

def afterReveal : Layer → Word
  | .ht2 => 0x1e00
  | .ht1 => 0x1f64
  | .ht0 => 0x20ac

def revealSteps : Layer → Nat
  | .ht2 => 563
  | .ht1 => 342
  | .ht0 => 358

def revealCycles : Layer → Nat
  | .ht2 => 566
  | .ht1 => 405
  | .ht0 => 424

structure Inputs (l : Layer) (r k : Nat) (p : Lower.Pairs) (s : MachineState) : Prop where
  base : s.getReg .x2 = 0x18d0
  bound : r < Lower.limit (lower l)
  row : s.getMem (Lower.rowSlot (lower l)) = HT3.word r
  cursor : s.getMem 0x1908 = HT3.dst k
  room : k + Lower.depth (lower l) r ≤ 32
  left : s.getReg .x17 = (p (Lower.depth (lower l) r)).1
  right : s.getReg .x18 = (p (Lower.depth (lower l) r)).2
  trail : Lower.Trail (lower l) r p s
  table : Lower.Table (lower l) s
  leaf : l = .ht2 → (s.getMem 0x1100).toNat < 412
  digits : ∀ i, i < count l → (Reveal.digit s i).toNat < width l i

theorem Inputs.after_dispatch (a : Inputs l r k p s) (pc : s.pc = resultPC l)
    (selectedPair : s.getReg .x10 = 1) :
    ∃ t n c, Steps image s n c t ∧ n ≤ 684*Lower.depth (lower l) r+682 ∧
      c ≤ 699*Lower.depth (lower l) r+688 ∧ Lower.Output (lower l) r k p s t := by
  let u := out s (pathPC l)
  have up : u.pc = Lower.entry (lower l) := by cases l <;> rfl
  have trail : Lower.Trail (lower l) r p u := ⟨a.trail.child,a.trail.other,a.trail.next⟩
  obtain ⟨t,n,c,run,cap,cc,res⟩ := Lower.to_reveal up a.base a.bound a.row a.cursor a.room
    a.left a.right trail a.table
  exact ⟨_,3+n,3+c,(selected pc selectedPair).trans run,by omega,by omega,
    res.pc,res.base,res.strip,res.lo,res.hi,res.target,res.leafNonce,res.path,res.frame⟩

theorem digit_eq (path : Lower.Output (lower l) r k p s t) (hi : i < count l) :
    Reveal.digit t i = Reveal.digit s i := by
  have max : count l ≤ 22 := by cases l <;> decide
  have loc : 0x42000 ≤ (Reveal.atN (0x42000+8*i)).toNat ∧
      (Reveal.atN (0x42000+8*i)).toNat < 0x42100 := by
    rw [Reveal.atN_nat (by omega)]; omega
  apply path.frame
  refine ⟨.inl (by omega),?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro (e|e|e|e|e) <;> rw [e] at loc <;> cases l <;> exact absurd loc (by decide)

private theorem high_eq (path : Lower.Output (lower l) r k p s t) (room : k ≤ 32)
    (a : Word) (ha : 0x80000 ≤ a.toNat) : t.getMem a = s.getMem a := by
  have := Lower.dst_nat room
  apply path.frame
  refine ⟨.inr (by omega),?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro (e|e|e|e|e) <;> rw [e] at ha <;> cases l <;> exact absurd ha (by decide)

private theorem lowerValue_eq (path : Lower.Output (lower l) r k p s t) (room : k ≤ 32)
    (j : Reveal.Lower) (hi : i < j.count) (digit : Reveal.digit t i = Reveal.digit s i) :
    Reveal.lowerValue t (j.source t i) = Reveal.lowerValue s (j.source s i) := by
  have addr : j.source t i = j.source s i := by unfold Reveal.Lower.source; rw [digit]
  have bounds : 0x810000 ≤ (j.source s i).toNat ∧ (j.source s i).toNat < 0x830000 := by
    unfold Reveal.Lower.source
    cases j <;> simp only [Reveal.Lower.count,Reveal.Lower.bank,Reveal.Lower.width] at hi ⊢ <;>
      rw [Reveal.atN_nat (by omega)] <;> omega
  unfold Reveal.lowerValue
  rw [addr,high_eq path room _ (by omega : 0x80000 ≤ (j.source s i).toNat),
    high_eq path room (j.source s i+8) ?_,high_eq path room (j.source s i+16) ?_]
  all_goals simp only [BitVec.toNat_add,show (8 : Word).toNat = 8 from rfl,
    show (16 : Word).toNat = 16 from rfl]; omega

theorem mark_eq (a : Inputs l r k p s) (path : Lower.Output (lower l) r k p s t) (hi : i < count l) :
    markValue l t i = markValue l s i := by
  have room := a.room
  have hk : k ≤ 32 := by omega
  have digit := digit_eq path hi
  cases l with
  | ht1 => exact lowerValue_eq path hk .two hi digit
  | ht0 => exact lowerValue_eq path hk .one hi digit
  | ht2 =>
    have leaf := path.frame 0x1100 (by exact ⟨.inl (by decide),by decide⟩)
    let n := Reveal.Top.mark (s.getMem 0x1100).toNat i s
    have eq : Reveal.Top.mark (s.getMem 0x1100).toNat i t = n := by
      unfold Reveal.Top.mark
      rw [digit]; rfl
    have bound : n < 412*945 := (Reveal.Top.mark_bounds (s := s) (a.leaf rfl) hi).2.2
    have low : 0x830000 ≤ (Reveal.Top.low n).toNat ∧ (Reveal.Top.low n).toNat < 0xe40000 := by
      rw [Reveal.Top.low,Reveal.atN_nat (by omega)]; omega
    have high : 0x80000 ≤ (alignToDword (Reveal.Top.high n)).toNat := by
      rw [alignToDword_toNat,Reveal.Top.high,Reveal.atN_nat (by omega)]; omega
    simp only [markValue,leaf,Reveal.Top.value,eq,MachineState.getWord32]
    rw [high_eq path hk (Reveal.Top.low n) (by omega),high_eq path hk (Reveal.Top.low n + 8) ?_,
      high_eq path hk _ high]
    rw [BitVec.toNat_add,show (8 : Word).toNat = 8 from rfl]; omega

theorem Inputs.reveal (a : Inputs l r k p s) (path : Lower.Output (lower l) r k p s t) :
    ∃ u, Steps image t (revealSteps l) (revealCycles l) u ∧ u.pc = afterReveal l ∧
      u.getReg .x2 = 0x18d0 ∧ Reveal.Frame t u (markBase l) (markBase l + 24*count l) ∧
      revealed l s u := by
  have digits (i : Nat) (hi : i < count l) : (Reveal.digit t i).toNat < width l i := by
    rw [digit_eq path hi]; exact a.digits _ hi
  have run : ∃ u, Steps image t (revealSteps l) (revealCycles l) u ∧ u.pc = afterReveal l ∧
      u.getReg .x2 = 0x18d0 ∧ Reveal.Frame t u (markBase l) (markBase l + 24*count l) ∧
      revealed l t u := by
    cases l with
    | ht2 =>
      have leaf := path.frame 0x1100 (by exact ⟨.inl (by decide),by decide⟩)
      exact Reveal.Top.run path.pc path.base (by rw [leaf]; exact a.leaf rfl) digits
    | ht1 =>
      obtain ⟨u,go,pc,x2,frame,marks⟩ := Reveal.Lower.run .two path.pc digits
      exact ⟨u,go,pc,x2.trans path.base,frame,marks⟩
    | ht0 =>
      obtain ⟨u,go,pc,x2,frame,marks⟩ := Reveal.Lower.run .one path.pc digits
      exact ⟨u,go,pc,x2.trans path.base,frame,marks⟩
  obtain ⟨u,steps,pc,base,frame,marks⟩ := run
  refine ⟨u,steps,pc,base,frame,?_⟩
  intro i hi
  rw [← mark_eq a path hi]
  exact marks i hi

end Alias29.U2752.Signer.Scan.Attached

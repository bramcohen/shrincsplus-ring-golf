import PathUnpackSplice

/-! Write the three node words. The record header, second header word,
unread digits, and signature are all outside the write set. -/

namespace Alias29.U2752.PathUnpack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open PathMemory
set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 800000

variable {s t : MachineState} {x : BitVec 129} {a k p n : Nat} {im : Image} {z : Bytes 2752}

structure Written (s t : MachineState) (a k : Nat) (x : BitVec 129) : Prop where
  low : t.getMem (cell a k 16) = x.extractLsb' 0 64
  mid : t.getMem (cell a k 24) = x.extractLsb' 64 64
  bit : t.getMem (cell a k 32) = BitVec.ofNat 64 (PathMerge.high x)
  keep : ∀ w, w ≠ cell a k 16 → w ≠ cell a k 24 → w ≠ cell a k 32 → t.getMem w = s.getMem w

private theorem sd (src : Reg) (area : Area a) (hk : k < 36) {o : Nat} (ho : o ≤ 32)
    (al : o%8 = 0) (ptr₀ : s.getReg .x18 = BitVec.ofNat 64 a) :
    ordinaryStep s (.base (.SD .x18 src (slot k o))) =
      some (execInstrBr s (.SD .x18 src (slot k o))) := by
  apply if_pos
  change accessValid (s.getReg .x18 + signExtend12 (slot k o)) 8 = true
  rw [ptr ptr₀ hk o ho]
  exact area.valid hk ho al

theorem write (hc : CodeAt im s.pc (put k)) (area : Area a) (hk : k < 36)
    (base : s.getReg .x18 = BitVec.ofNat 64 a) (haveParts : Parts s x) :
    ∃ t, Run im s t (put k) ∧ Written s t a k x := by
  let v := execInstrBr s (.SD .x18 .x31 (slot k 16))
  let w := execInstrBr v (.SD .x18 .x28 (slot k 24))
  let t := execInstrBr w (.SD .x18 .x30 (slot k 32))
  have st : Steps im s 3 3 t := by
    unfold put at hc
    refine .step (c := 2) (t := v) ((hc.fetch s rfl).trans (row hk).2.1)
      (sd _ area hk (by decide) (by decide) base) ?_
    refine .step (c := 1) (t := w) ((hc.tail.fetch v rfl).trans (row hk).2.2.1)
      (sd _ area hk (by decide) (by decide) (s := v) base) ?_
    exact .step ((hc.tail.tail.fetch w rfl).trans (row hk).2.2.2)
      (sd _ area hk (by decide) (by decide) (s := w) base) (.refl _)
  have mem (u : Word) : t.getMem u =
      if u = cell a k 32 then BitVec.ofNat 64 (PathMerge.high x)
      else if u = cell a k 24 then x.extractLsb' 64 64
      else if u = cell a k 16 then x.extractLsb' 0 64 else s.getMem u := by
    change (if (u == (s.getReg .x18 + signExtend12 (slot k 32))) = true then s.getReg .x30
      else if (u == (s.getReg .x18 + signExtend12 (slot k 24))) = true then s.getReg .x28
      else if (u == (s.getReg .x18 + signExtend12 (slot k 16))) = true then s.getReg .x31
      else s.getMem u) = _
    simp only [ptr base hk 16 (by decide),ptr base hk 24 (by decide),ptr base hk 32 le_rfl,
      beq_iff_eq,haveParts.low,haveParts.mid,haveParts.bit]
  have diff {i j : Nat} (hi : i ≤ 32) (hj : j ≤ 32) (hne : i ≠ j) : cell a k i ≠ cell a k j := by
    intro eq
    have e := congrArg BitVec.toNat eq
    rw [area.val hk hi,area.val hk hj] at e
    omega
  refine ⟨t,⟨st,?_,fun _ _ => rfl⟩,?_,?_,?_,?_⟩
  · change s.pc + 4#64 + 4#64 + 4#64 = s.pc + 12#64
    simp only [BitVec.add_assoc]; rfl
  · rw [mem,if_neg (diff (by decide) le_rfl (by decide)),
      if_neg (diff (by decide) (by decide) (by decide)),if_pos rfl]
  · rw [mem,if_neg (diff (by decide) le_rfl (by decide)),if_pos rfl]
  · rw [mem,if_pos rfl]
  · intro u h g f
    rw [mem,if_neg f,if_neg g,if_neg h]

theorem unpack (hc : CodeAt im s.pc (code k p n)) (area : Area a) (hk : k < 36)
    (input : readBuffer s 80 2752 = z) (inside : p+n ≤ 22016) (wide : 64 < n)
    (narrow : n < 128) (base : s.getReg .x18 = BitVec.ofNat 64 a)
    (origin : s.getReg .x21 = 1024#64) :
    ∃ t, Run im s t (code k p n) ∧ Written s t a k (node z p n (s.getMem (cell a k 32))) := by
  obtain ⟨v,close,rest,mem,reg,bits⟩ := both hc inside wide narrow input origin
  obtain ⟨w,join,f,parts⟩ := combine (first rest) area hk (reg.trans base) bits wide narrow
  obtain ⟨t,run,out⟩ := write (join.next rest) area hk
    ((join.regs .x18 (by decide)).trans (reg.trans base)) parts
  have eq : v.getMem (cell a k 32) = s.getMem (cell a k 32) := congrFun mem _
  rw [eq] at out
  exact ⟨t,close _ (join.trans run),out.low,out.mid,out.bit,
    fun u h g l => (out.keep u h g l).trans (congrFun (f.trans mem) _)⟩

#print axioms write
#print axioms unpack
end Alias29.U2752.PathUnpack

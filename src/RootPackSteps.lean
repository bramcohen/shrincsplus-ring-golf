import SymIrAbbrev2752
import RootPackWords

/-! A relocatable RV64 public-key packer, following the word order and
scratch space of Alias29PkPack. The last block combines normalization
with residue addition and leaves both result words in registers too.
No branch or table lookup depends on the answer. -/

namespace Alias29.U2752.RootPack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Startup Alias29.Images.Pk

/-- Load four little-endian limbs and add the two halves (11 words).
Multiply by x21, keeping the upper carries (9). Add the end carry
twice (5). Form the correction in x6, add the residue, and store x13
and x14 through x12 (9). -/
def code : List (BitVec 32) :=
  [0x00063683, 0x00863703, 0x01063803, 0x01863883,
   0x010686b3, 0x0106b333, 0x01170733, 0x011737b3,
   0x00670733, 0x006733b3, 0x007787b3,
   0x0356b333, 0x035686b3, 0x035733b3, 0x03570733, 0x035787b3,
   0x007787b3, 0x00670733, 0x00673333, 0x006787b3,
   0x00f686b3, 0x00f6b333, 0x00670733, 0x006733b3, 0x007686b3,
   0x00e6f333, 0x00130313, 0x00133313, 0x01430333,
   0x006686b3, 0x0066b333, 0x00670733, 0x00d63023, 0x00e63423]

def scratch : List Reg := [.x6,.x7,.x13,.x14,.x15,.x16,.x17]

structure Output (s : MachineState) (pk : PublicKey) : Prop where
  ptr : s.getReg .x12 = 4160
  low : s.getMem 4160 = pk.extractLsb' 0 64
  high : s.getMem 4168 = pk.extractLsb' 64 64
  regLow : s.getReg .x13 = pk.extractLsb' 0 64
  regHigh : s.getReg .x14 = pk.extractLsb' 64 64

set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

def part (i n : Nat) := (code.drop i).take n
abbrev sumBlock.res : Result :=
  let e0 := (.ld (eR .x12))
  let e1 := (bA (eR .x12) (eC 16))
  let e2 := (.ld e1)
  let e3 := (bA e0 e2)
  let e4 := (.bin .sltu e3 e2)
  let e5 := (bA (eR .x12) (eC 8))
  let e6 := (.ld e5)
  let e7 := (bA (eR .x12) (eC 24))
  let e8 := (.ld e7)
  let e9 := (bA e6 e8)
  let e10 := (bA e9 e4)
  let e11 := (.bin .sltu e10 e4)
  ⟨⟨{ RegFile.init with r6 := e4, r7 := e11, r13 := e3, r14 := e10, r15 := (bA (.bin .sltu e9 e8) e11), r16 := e2, r17 := e8 }, [], [.valid (mA .x12 24) 8, .valid (mA .x12 16) 8, .valid (mA .x12 8) 8, .valid (mA .x12 0) 8]⟩, (eC 0x102c), .endOfCode, 11, 11⟩
theorem sumBlock : (symRun ⟨true⟩ (part 0 11) 4096#64 12) = some sumBlock.res := by rfl
abbrev mulBlock.res : Result :=
  let e0 := (bM (eR .x14) (eR .x21))
  let e1 := (.bin .mulhu (eR .x13) (eR .x21))
  let e2 := (bA e0 e1)
  let e3 := (.bin .sltu e2 e1)
  let e4 := (.bin .mulhu (eR .x14) (eR .x21))
  ⟨⟨{ RegFile.init with r6 := e3, r7 := e4, r13 := (bM (eR .x13) (eR .x21)), r14 := e2, r15 := (bA (bA (bM (eR .x15) (eR .x21)) e4) e3) }, [], []⟩, (eC 0x1024), .endOfCode, 9, 24⟩
theorem mulBlock : (symRun ⟨true⟩ (part 11 9) 4096#64 10) = some mulBlock.res := by rfl
abbrev carryBlock.res : Result :=
  let e0 := (bA (eR .x13) (eR .x15))
  let e1 := (.bin .sltu e0 (eR .x15))
  let e2 := (bA (eR .x14) e1)
  let e3 := (.bin .sltu e2 e1)
  ⟨⟨{ RegFile.init with r6 := e1, r7 := e3, r13 := (bA e0 e3), r14 := e2 }, [], []⟩, (eC 0x1014), .endOfCode, 5, 5⟩
theorem carryBlock : (symRun ⟨true⟩ (part 20 5) 4096#64 6) = some carryBlock.res := by rfl
abbrev storeBlock.res : Result :=
  let e0 := (bN (eR .x13) (eR .x14))
  let e1 := (bA e0 (eC 1))
  let e2 := (.bin .sltu e1 (eC 1))
  let e3 := (bA e2 (eR .x20))
  let e4 := (bA (eR .x13) e3)
  let e5 := (.bin .sltu e4 e3)
  let e6 := (bA (eR .x14) e5)
  ⟨⟨{ RegFile.init with r6 := e5, r13 := e4, r14 := e6 }, [((mA .x12 8), e6), ((mA .x12 0), e4)], [.valid (mA .x12 8) 8, .valid (mA .x12 0) 8]⟩, (eC 0x1024), .endOfCode, 9, 9⟩
theorem storeBlock : (symRun ⟨true⟩ (part 25 9) 4096#64 10) = some storeBlock.res := by rfl

variable {im : Image} {base : Word}

private theorem segment {r : Result} {i n fuel : Nat}
    (hc : CodeAt im base code)
    (run : symRun ⟨true⟩ (part i n) 4096#64 fuel = some r)
    (ok : allPcIndep (part i n) = true) (inRange : i+n ≤ 34)
    (s : MachineState) (here : s.pc = base + BitVec.ofNat 64 (4*i)) (ho : r.obligs s)
    (endPc : r.pc.eval s = 4096#64 + BitVec.ofNat 64 (4*n)) :
    Steps im s r.steps r.cycles (r.st.toState s (base + BitVec.ofNat 64 (4*(i+n)))) := by
  have h := symRun_reloc run ok (CodeAt.sub hc i n inRange) s here ho
  rw [endPc, bv_reloc_pc, bv_ofNat_add, ← Nat.mul_add] at h
  exact h

private def triple (s : MachineState) : Nat :=
  (s.getReg .x13).toNat + 2^64*(s.getReg .x14).toNat + 2^128*(s.getReg .x15).toNat

private theorem fold (hc : CodeAt im base code) (s : MachineState) (z : BitVec 256)
    (here : s.pc = base) (ptr : s.getReg .x12 = 4160) (five : s.getReg .x21 = 5)
    (ans : ∀ i < 4, s.getMem (4160 + BitVec.ofNat 64 (8*i)) = z.extractLsb' (64*i) 64) :
    ∃ w, Steps im s 25 40 w ∧ w.pc = base + 100 ∧
      (if (w.getReg .x13 &&& w.getReg .x14) + 1#64 = 0#64 then rootFold z.toNat = 0
       else (w.getReg .x13).toNat + 2^64*(w.getReg .x14).toNat = rootFold z.toNat) ∧
      RegsPreserved scratch s w ∧ ∀ a, w.getMem a = s.getMem a := by
  let u := sumBlock.res.st.toState s (base + 44)
  have su : Steps im s 11 11 u := segment hc sumBlock rfl (by decide) s (by simpa using here) (by
    simp only [Result.obligs, sumBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ptr]
    decide) rfl
  have ru : RegsPreserved scratch s u := SymState.regsPreserved rfl s _
  have hu : triple u = z.toNat % 2^128 + z.toNat / 2^128 := by
    have a : s.getMem 4160 = z.extractLsb' 0 64 := ans 0 (by decide)
    have b : s.getMem (4160+8#64) = z.extractLsb' 64 64 := ans 1 (by decide)
    have c : s.getMem (4160+16#64) = z.extractLsb' 128 64 := ans 2 (by decide)
    have d : s.getMem (4160+24#64) = z.extractLsb' 192 64 := ans 3 (by decide)
    simp only [triple, u, SymState.toState_getReg, sumBlock.res, RegFile.get, E.eval,
      BinOp.eval, ptr, a, b, c, d]
    exact sum_halves z
  let v := mulBlock.res.st.toState u (base + 80)
  have uv : Steps im u 9 24 v := segment hc mulBlock rfl (by decide) u rfl trivial rfl
  have rv : RegsPreserved scratch u v := SymState.regsPreserved rfl u _
  have hn := z.isLt
  have hv : triple v = 5*(z.toNat % 2^128 + z.toNat / 2^128) := by
    have u21 := (ru .x21 (by decide)).trans five
    simp only [triple, v, SymState.toState_getReg, mulBlock.res, RegFile.get, E.eval,
      BinOp.eval, u21]
    exact mul_halves _ _ _ _ hu (by omega)
  let w := carryBlock.res.st.toState v (base + 100)
  have vw : Steps im v 5 5 w := segment hc carryBlock rfl (by decide) v rfl trivial rfl
  have rw' : RegsPreserved scratch v w := SymState.regsPreserved rfl v _
  have idr : ∀ r ∈ scratch, r ∈ scratch := fun _ h => h
  refine ⟨w, (su.trans uv).trans vw, rfl, canonical _ _ _ ?_,
    (ru.trans rv idr idr).trans rw' idr idr, fun _ => rfl⟩
  simp only [w, SymState.toState_getReg, carryBlock.res, RegFile.get, E.eval, BinOp.eval]
  exact end_carry _ _ _ _ hv (by omega)

/-- The five multiply instructions cost four cycles each. The other
29 instructions cost one cycle each. The two stores leave every
other word unchanged, including the supplied verifier key at 32/40. -/
theorem run (hc : CodeAt im base code) (s : MachineState) (p : Node × Node)
    (z : BitVec 256) (here : s.pc = base) (ptr : s.getReg .x12 = 4160)
    (residue : s.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2))
    (five : s.getReg .x21 = 5)
    (ans : ∀ i < 4, s.getMem (4160 + BitVec.ofNat 64 (8*i)) = z.extractLsb' (64*i) 64) :
    ∃ t, Steps im s 34 49 t ∧ t.pc = base + 136 ∧ Output t (pkRootOf p z) ∧
      RegsPreserved scratch s t ∧ ∀ a, a ≠ 4160 → a ≠ 4168 → t.getMem a = s.getMem a := by
  obtain ⟨w, sw, pw, hw, rw', mw⟩ := fold hc s z here ptr five ans
  have w12 := (rw' .x12 (by decide)).trans ptr
  have w20 := (rw' .x20 (by decide)).trans residue
  let t := storeBlock.res.st.toState w (base + 136)
  have wt : Steps im w 9 9 t := segment hc storeBlock rfl (by decide) w pw (by
    simp only [Result.obligs, storeBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, w12]
    decide) rfl
  have rt : RegsPreserved scratch w t := SymState.regsPreserved rfl w _
  have out : t.getReg .x13 = (pkRootOf p z).extractLsb' 0 64 ∧
      t.getReg .x14 = (pkRootOf p z).extractLsb' 64 64 := by
    simp only [t, SymState.toState_getReg, storeBlock.res, RegFile.get, E.eval, BinOp.eval, w20]
    exact corrected p z _ _ hw
  have mem (a : Word) : t.getMem a =
      if a = 4168 then t.getReg .x14 else if a = 4160 then t.getReg .x13 else w.getMem a := by
    simp only [t, SymState.toState_getMem, storeBlock.res, memEval, Addr.eval, E.eval, w12]
    rfl
  refine ⟨t, sw.trans wt, rfl, ⟨(rt .x12 (by decide)).trans w12, ?_, ?_, out.1, out.2⟩,
    rw'.trans rt (fun _ h => h) (fun _ h => h), ?_⟩
  · rw [mem, if_neg (by decide), if_pos rfl, out.1]
  · rw [mem, if_pos rfl, out.2]
  · intro a lo hi
    rw [mem, if_neg hi, if_neg lo, mw]

#print axioms run
end Alias29.U2752.RootPack

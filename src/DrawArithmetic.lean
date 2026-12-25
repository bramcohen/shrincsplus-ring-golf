import DrawArithmeticCode

/-! §3.4. From the answer written by HASH to the quotient in x29
and the two-word remainder in x6:x5. The input can be any answer,
including the rejected tail. No intermediate register values or
correction flags are assumed. -/

namespace Alias29.U2752.DrawArithmetic
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen (newNX)
open Uniform2752.CountScreen.Draw
open DrawResidual.Example (r)
open DrawSteps.Example (e c)
set_option autoImplicit false

/-- Count comparison and reduction instructions from the initial
residual. Unequal high limbs avoid the low-limb comparison. -/
def correction (n z : Nat) :=
  if z / 2^64 < n / 2^64 then 2
  else if n / 2^64 < z / 2^64 then 8
  else if z < n then 4 else 9

def extra (l : Fin 4) (x : BitVec 144) :=
  correction (newNX l.val) (x.toNat - (estimate l.val x).toNat * newNX l.val)

def instructions (l : Fin 4) (x : BitVec 144) := 17 + extra l x
def cycles (l : Fin 4) (x : BitVec 144) := 29 + extra l x

theorem charges (l : Fin 4) (x : BitVec 144) :
    (instructions l x, cycles l x) ∈ [(19,31),(21,33),(25,37),(26,38)] := by
  unfold instructions cycles extra correction
  split_ifs <;> decide

/-- All four paths occur already at HT0. The two final examples
exercise quotient increments with equal and unequal high limbs. -/
theorem edges :
    [0, newNX 0 - 1, newNX 0, newNX 0 + 2^64].map
      (fun x => cycles 0 (BitVec.ofNat 144 x)) = [31,33,38,37] := by decide +kernel

variable {im : Image} {s t u : MachineState} {l : Fin 4} {x : BitVec 144}

private theorem compareCost (hi lo nh nl : Word) :
    (if hi.toNat < nh.toNat then 1 else if nh.toNat < hi.toNat then 3
      else if lo.toNat < nl.toNat then 3 else 4) +
      (if DrawResidual.words hi lo < DrawResidual.words nh nl then 1 else 5) =
    correction (DrawResidual.words nh nl) (DrawResidual.words hi lo) := by
  unfold correction DrawResidual.words
  split_ifs <;> omega

private theorem exactCost (ready : r.Ready l.val x t)
    (hq : (u.getReg .x29).toNat = x.toNat / newNX l.val)
    (keep : ∀ i, i ≠ c.q → u.getReg i = t.getReg i) :
    c.cost t + r.cost u = extra l x := by
  have before : r.input t = x.toNat - (estimate l.val x).toNat * newNX l.val := by
    rw [ready.z, ready.q]
  have flag : (u.getReg r.a = u.getReg r.q) ↔ r.input t < r.modulus t := by
    rw [keep _ (by decide), ready.saved, ready.q, ← BitVec.toNat_inj, before,
      ready.n, (DrawResidual.residual l.isLt x).2.2]
    change (estimate l.val x).toNat = (u.getReg .x29).toNat ↔ _
    rw [hq]
    have := Nat.mod_lt x.toNat (widths l.val l.isLt).1
    split <;> omega
  rw [DrawResidual.Registers.cost, if_congr flag rfl rfl, extra, ← before, ← ready.n]
  exact compareCost _ _ _ _

def clobber : List Reg := [.x5,.x6,.x7,.x15,.x16,.x17,.x28,.x29]

structure Output (s t : MachineState) (l : Fin 4) (x : BitVec 144) : Prop where
  pc : t.pc = s.pc + 104#64
  mem : ∀ p, t.getMem p = s.getMem p
  regs : RegsPreserved clobber s t
  result : r.output t = divide l.val x
  quotient : (t.getReg .x29).toNat = x.toNat / newNX l.val
  remainder : DrawResidual.words (t.getReg .x6) (t.getReg .x5) = x.toNat % newNX l.val

/-- Starting just after HASH, load three words and execute all the
arithmetic. The x23 layer register and the answer memory survive. -/
theorem run (l : Fin 4) (a : BitVec 256)
    (hc : CodeAt im (writeHash s a).pc code) (hv : hashArgumentsValid s = true)
    (coeff : s.getReg .x30 = reciprocal l.val)
    (modulus : DrawResidual.words (s.getReg .x13) (s.getReg .x14) = newNX l.val) :
    let x := read a
    ∃ t, Steps im (writeHash s a) (instructions l x) (cycles l x) t ∧
      Output (writeHash s a) t l x := by
  let z := writeHash s a
  let x := read a
  have ⟨loads, est⟩ := estimateCode hc
  obtain ⟨s₁, p₁, inp, q, _, _, m₁, g₁⟩ := e.from_hash l.isLt hv coeff loads est
  have low : r.input (e.after z) = x.toNat % 2^128 := by
    rw [show x = e.src.input (e.after z) from inp.symm]
    exact DrawResidual.low_words _ _ _
  have n : r.modulus (e.after z) = newNX l.val := by
    change DrawResidual.words ((e.after z).getReg .x13) ((e.after z).getReg .x14) = _
    rw [g₁ .x13 (by decide), g₁ .x14 (by decide), modulus]
  obtain ⟨s₂, p₂, ready, m₂, g₂⟩ :=
    r.prepare l.isLt x low q n (prepareCode hc p₁)
  have p : (r.prepared (e.after z)).pc = z.pc + 68#64 := by
    rw [p₂, p₁, BitVec.add_assoc]; rfl
  obtain ⟨s₃, _, p₃, hq, m₃, g₃⟩ :=
    c.quotient l.isLt x (correctCode hc p) ready.q ready.n ready.z
  have qpc : (c.finish (r.prepared (e.after z))).pc = z.pc + 84#64 := by
    rw [p₃, p, BitVec.add_assoc]; rfl
  obtain ⟨s₄, p₄, result, rem, m₄, g₄⟩ :=
    r.reduce l.isLt x ready hq g₃ (reduceCode hc qpc)
  have count := exactCost (l := l) ready hq g₃
  have steps := (s₁.trans s₂).trans (s₃.trans s₄)
  rw [count] at steps
  refine ⟨_, steps, ⟨?_, ?_, ?_, result, ?_, rem⟩⟩
  · rw [p₄, qpc, BitVec.add_assoc]; rfl
  · intro i
    exact (m₄ i).trans ((m₃ i).trans ((m₂ i).trans (m₁ i)))
  · intro i hi
    simp only [clobber, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    obtain ⟨i5,i6,i7,i15,i16,i17,i28,i29⟩ := hi
    refine (g₄ i i5 i6 i17).trans ((g₃ i i29).trans ((g₂ i ?_).trans (g₁ i ?_)))
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨i5,i6,i15,i16,i17⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨i5,i6,i7,i28,i29⟩
  · rw [g₄ .x29 (by decide) (by decide) (by decide)]
    exact hq

#print axioms charges
#print axioms edges
#print axioms run
end Alias29.U2752.DrawArithmetic

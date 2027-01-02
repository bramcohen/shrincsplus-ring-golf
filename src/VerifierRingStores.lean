import VerifierRingMiddle
import VerifierRingLayout

/-! Finish the 47 bytes with the three radix-2025 symbols. The last
eleven instructions store the final four digits and fall through. -/
namespace Alias29.U2752.Verifier.RingDigits
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Fields
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1600000

variable {z s : MachineState} {n i c : ℕ} {f : Writes}

private structure OneLane (z s : MachineState) (i c n : ℕ) (f : Writes) : Prop
    extends Cut z s i c f Alphabet.last (n%2025) where
  width : s.getReg .x6 = 2025#64
  table : s.getReg .x17 = 16674630#64
  low : (s.getReg .x14).toNat = n/2025

private theorem beginLast (p : Path z z 0 0) :
    ∃ t, OneLane z t 239 341 (mid z /1445/1445/1445/1445/1445/1445) seq10 := by
  obtain ⟨s, q, low⟩ := middleRun p
  have ok : last0.res.obligs s := by
    simp only [Result.obligs, last0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, q.base]
    decide
  have step := q.toPath.next last0 false 16674630#64 2025#64 (s.getReg .x14)
    q.tables.last (by decide) rfl ok rfl rfl q.base rfl (mem9 4728 s q.base) rfl
  exact ⟨_, ⟨step.1, step.2.cast (by rw [low]; rfl),
    q.store 7 seq10 (r := last0.res) (store9 4728 s q.base q.symbol) rfl⟩,
    rfl, rfl, congrArg (fun x => x/2025) low⟩

private theorem advance (q : OneLane z s i c n f) (g : Writes) {r : Result}
    (cert : symRun { noAlias := true } (block i 15) (addr i) 15 = some r)
    (shape : r.st.regs = last1.res.st.regs)
    (enc : ringDigits[i+15]? = some (op false))
    (ok : r.obligs s) (steps : r.steps = 15) (pc : (r.toState s).pc = addr (i+15))
    (track : tracked (r.toState s) = tracked s)
    (mem : Preserve s (r.toState s)) (store : applyWrites z g (takeHalf r s).mem = expected z) :
    ∃ t, OneLane z t (i+16) (c+r.cycles+1) (n/2025) g := by
  have regs (j : Reg) : (r.toState s).getReg j = (last1.res.toState s).getReg j := by
    simp only [Result.toState_getReg, shape]
  have pt : (r.toState s).getReg .x7 =
      (rv64_remu (s.getReg .x14) 2025#64 <<< (1 : Nat)) + 16674630#64 := by
    rw [regs, ←q.width, ←q.table]
    rfl
  have step := q.toPath.next cert false 16674630#64 2025#64 (s.getReg .x14) q.tables.last
    (by decide) enc ok steps pc ((regs _).trans q.base) track mem pt
  refine ⟨_, ⟨step.1, step.2.cast (by rw [q.low]; rfl), store⟩,
    (regs .x6).trans q.width, (regs .x17).trans q.table, ?_⟩
  change ((r.toState s).getReg .x14).toNat = _
  rw [regs]
  change (rv64_divu (s.getReg .x14) (s.getReg .x6)).toNat = _
  rw [q.width]
  exact congrArg (fun x => x/2025) q.low

/-- All twelve LHU instructions are justified by the concrete alphabet
addresses. The memory result includes the eight metadata words. -/
theorem run {a : Uniform2752.Digest.Accepted} (loc : Locate.Located a z)
    (d : readBuffer z 4160 32 = a.val) (tab : Tables z) :
    ∃ t, Path z t 282 396 ∧ t.mem = output z.mem a := by
  obtain ⟨s, b⟩ := beginLast (enter loc tab)
  have ok : last1.res.obligs s := by
    simp only [Result.obligs, last1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, b.base]
    decide
  obtain ⟨s, e⟩ := advance b seq11 last1 rfl rfl ok rfl rfl rfl (mem10 4728 s b.base)
    (b.toCut.store 8 seq11 (r := last1.res) (store10 4728 s b.base b.symbol) rfl)
  have ok : last2.res.obligs s := by
    simp only [Result.obligs, last2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e.base]
    decide
  obtain ⟨s, q⟩ := advance e seq12 last2 rfl rfl ok rfl rfl rfl (mem11 4728 s e.base)
    (e.toCut.store 9 seq12 (r := last2.res) (store11 4728 s e.base e.symbol) rfl)
  have ok : finish.res.obligs s := by
    simp only [Result.obligs, finish.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, q.base]
    decide
  have st := symRun_sound finish (part q.code 271 11 (by decide)) s q.pc ok
  have mem : Preserve s (finish.res.toState s) := mem12 4728 s q.base
  have saved : (finish.res.toState s).mem = expected z :=
    (store12 4728 s q.base q.symbol).trans q.rest
  exact ⟨_, ⟨q.code, q.tables.keep mem, q.run.trans st, rfl, q.base, q.regs, q.keep.trans mem⟩,
    saved.trans (expected_eq_output loc d)⟩

end Alias29.U2752.Verifier.RingDigits

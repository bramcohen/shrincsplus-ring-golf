import VerifierRingFront

/-! Join the two base-255^6 limbs as low + high * 255^6. The first
five radix-1445 divisions use two 48-bit lanes. The low lane is sufficient
for the remaining digits. -/
namespace Alias29.U2752.Verifier.RingDigits
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Fields
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1600000

variable {z s : MachineState} {n i c : ℕ} {f : Writes}

/-- The store at the start of the block consumes the previous LHU. -/
theorem Cut.store {a d : ℕ} (q : Cut z s i c f a d) (pos : ℕ) (g : Writes)
    {r : Result} (save : (r.toState s).mem = write s.mem pos a d)
    (order : applyWrites z f s.mem = applyWrites z g (write s.mem pos a d)) :
    applyWrites z g (takeHalf r s).mem = expected z := by
  rw [halfMem, save, ←order]
  exact q.rest

structure TwoLanes (z s : MachineState) (i c n : ℕ) (f : Writes) : Prop
    extends Cut z s i c f Alphabet.middle (n%1445) where
  width : s.getReg .x6 = 1445#64
  table : s.getReg .x17 = 16671740#64
  lane : Lane (s.getReg .x16) (s.getReg .x14) (n/1445)

private theorem beginMiddle (q : Cut z s 85 103 seq3 Alphabet.guard ((front z).toNat/255/255%255)) :
    ∃ t, TwoLanes z t 124 166 (mid z) seq4 := by
  have ok : wide.res.obligs s := by
    simp only [Result.obligs, wide.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, q.base]
    decide
  let u := wideAt s (s.getReg .x5) (s.getMem 16679424)
  have eq : u = pair s := by unfold u; rw [q.base, q.tables.power]; rfl
  have pt : (wide.res.toState s).getReg .x7 =
      (rv64_remu (Images.Fields.combine u.1 u.2) 1445#64 <<< (1 : Nat)) + 16671740#64 := rfl
  have lane : Lane u.1 u.2 (mid z) := by rw [eq, ←q.keep.mid]; exact initialLane s
  have step := q.toPath.next wide false 16671740#64 1445#64 (Images.Fields.combine u.1 u.2)
    q.tables.middle (by decide) rfl ok rfl rfl q.base rfl (mem3 4728 s q.base) pt
  have store : applyWrites z seq4 (takeHalf wide.res s).mem = expected z :=
    q.store 11 seq4 (r := wide.res) (store3 4728 s q.base q.symbol) rfl
  have high : (takeHalf wide.res s).getReg .x16 = rv64_divu u.1 1445 :=
    divX16 s wide.res 4728 85 _ 1445 rfl rfl
  have low : (takeHalf wide.res s).getReg .x14 =
      rv64_divu (Images.Fields.combine u.1 u.2) 1445 :=
    divX14 s wide.res 4728 85 _ 1445 rfl rfl
  refine ⟨_, ⟨step.1, step.2.cast (mdigit lane), store⟩, rfl, rfl, ?_⟩
  rw [high, low]
  exact nextLane lane

/-- The next four blocks differ only in their output offset. Each
divides both halves and uses the low remainder for its LHU. -/
private theorem advance (q : TwoLanes z s i c n f) (g : Writes) {r : Result}
    (cert : symRun { noAlias := true } (block i 19) (addr i) 19 = some r)
    (shape : r.st.regs = mid1.res.st.regs)
    (enc : ringDigits[i+19]? = some (op false))
    (ok : r.obligs s) (steps : r.steps = 19) (pc : (r.toState s).pc = addr (i+19))
    (track : tracked (r.toState s) = tracked s)
    (mem : Preserve s (r.toState s)) (store : applyWrites z g (takeHalf r s).mem = expected z) :
    ∃ t, TwoLanes z t (i+20) (c+r.cycles+1) (n/1445) g := by
  have regs (j : Reg) : (r.toState s).getReg j = (mid1.res.toState s).getReg j := by
    simp only [Result.toState_getReg, shape]
  let v := Images.Fields.combine (s.getReg .x16) (s.getReg .x14)
  have pt : (r.toState s).getReg .x7 =
      (rv64_remu v 1445#64 <<< (1 : Nat)) + 16671740#64 := by
    rw [regs, ←q.table, ←q.width]
    unfold v Images.Fields.combine
    rw [show (1445 : Word) = s.getReg .x6 from q.width.symm]
    rfl
  have step := q.toPath.next cert false 16671740#64 1445#64 v q.tables.middle
    (by decide) enc ok steps pc ((regs _).trans q.base) track mem pt
  refine ⟨_, ⟨step.1, step.2.cast (mdigit q.lane), store⟩,
    (regs .x6).trans q.width, (regs .x17).trans q.table, ?_⟩
  change Lane ((r.toState s).getReg .x16) ((r.toState s).getReg .x14) _
  rw [regs, regs]
  change Lane (rv64_divu (s.getReg .x16) (s.getReg .x6))
    (rv64_divu (s.getReg .x14 ||| (rv64_remu (s.getReg .x16) (s.getReg .x6) <<< (48 : Nat)))
      (s.getReg .x6)) _
  rw [q.width]
  exact nextLane q.lane

theorem middleRun (p : Path z z 0 0) :
    let v := mid z /1445/1445/1445/1445/1445
    ∃ t, Cut z t 220 316 seq9 Alphabet.middle (v%1445) ∧ (t.getReg .x14).toNat = v/1445 := by
  obtain ⟨_, g⟩ := frontRun p
  obtain ⟨s, a⟩ := beginMiddle g
  have ok : mid1.res.obligs s := by
    simp only [Result.obligs, mid1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, a.base]
    decide
  obtain ⟨s, b⟩ := advance a seq5 mid1 rfl rfl ok rfl rfl rfl (mem4 4728 s a.base)
    (a.toCut.store 2 seq5 (r := mid1.res) (store4 4728 s a.base a.symbol) rfl)
  have ok : mid2.res.obligs s := by
    simp only [Result.obligs, mid2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, b.base]
    decide
  obtain ⟨s, d⟩ := advance b seq6 mid2 rfl rfl ok rfl rfl rfl (mem5 4728 s b.base)
    (b.toCut.store 3 seq6 (r := mid2.res) (store5 4728 s b.base b.symbol) rfl)
  have ok : mid3.res.obligs s := by
    simp only [Result.obligs, mid3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, d.base]
    decide
  obtain ⟨s, e⟩ := advance d seq7 mid3 rfl rfl ok rfl rfl rfl (mem6 4728 s d.base)
    (d.toCut.store 4 seq7 (r := mid3.res) (store6 4728 s d.base d.symbol) rfl)
  have ok : mid4.res.obligs s := by
    simp only [Result.obligs, mid4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e.base]
    decide
  obtain ⟨s, q⟩ := advance e seq8 mid4 rfl rfl ok rfl rfl rfl (mem7 4728 s e.base)
    (e.toCut.store 5 seq8 (r := mid4.res) (store7 4728 s e.base e.symbol) rfl)
  have ok : mid5.res.obligs s := by
    simp only [Result.obligs, mid5.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, q.base]
    decide
  have pt : (mid5.res.toState s).getReg .x7 =
      (rv64_remu (s.getReg .x14) (s.getReg .x6) <<< (1 : Nat)) + s.getReg .x17 := rfl
  rw [q.width, q.table] at pt
  have done := doneLane q.lane (midSmall z)
  have step := q.toPath.next mid5 false 16671740#64 1445#64 (s.getReg .x14)
    q.tables.middle (by decide) rfl ok rfl rfl q.base rfl (mem8 4728 s q.base) pt
  refine ⟨_, ⟨step.1, step.2.cast (by rw [done]; rfl), ?_⟩, ?_⟩
  · exact q.toCut.store 6 seq9 (r := mid5.res) (store8 4728 s q.base q.symbol) rfl
  · change (rv64_divu (s.getReg .x14) (s.getReg .x6)).toNat = _
    rw [q.width]
    exact congrArg (fun x => x/1445) done

end Alias29.U2752.Verifier.RingDigits

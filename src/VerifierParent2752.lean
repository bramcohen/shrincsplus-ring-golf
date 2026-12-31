import VerifierParentExit
namespace Alias29.U2752.Verifier.Parent
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Token)
open Last (Field139)
open Wire (pathMod)
set_option autoImplicit false
variable {s v : MachineState} {k : Fin 4} {sig : Wire.Sig2752 k} {i j : Fin 36} {n l : ℕ}
 {q : Field139} {m : Token} {pk : PublicKey}
def Drawn (s : MachineState) (sig : Wire.Sig2752 k) (i : Fin 36) (n : ℕ) (j : Fin 36)
    (layer : ℕ) (v : MachineState) : Prop :=
 ∃ t u, Complete s t sig i n ∧ Handoff t u sig j ∧
   Order.AtDraw u v layer (Order.pair u (pathMod k j) (sig.path j).val)
theorem Drawn.frame (d : Drawn s sig i n j l v) :
  v.pc = 8188 ∧ (v.getReg .x23).toNat = l ∧ v.getReg .x4 = Order.row l ∧
  v.getReg .x24 = Combine.slot 0x5000 (j.val + 1) ∧ Loaded v sig ∧
  RegsPreserved (changed ++ Order.updates) s v ∧
  ∀ w : Word, w.toNat < 4096 ∨ 4192 ≤ w.toNat → v.getMem w = s.getMem w := by
 obtain ⟨t, u, c, h, a⟩ := d
 have mem (w : Word) : v.getMem w = t.getMem w := (a.mem w).trans (h.mem w)
 refine ⟨a.pc, a.layer, a.control, ?_, ?_, ?_, fun w hw => (mem w).trans (c.mem w hw)⟩
 · rw [a.next, h.entry.ptr, Combine.slot, Combine.slot, Nat.mul_succ, ← Nat.add_assoc,
    BitVec.ofNat_add (0x5000 + 32*j.val) 32]
   rfl
 · intro j
   simp only [Combine.record, mem]
   exact c.tab j
 · intro r keep
   rw [a.regs r ?_, h.regs r ?_, c.regs r ?_]
   all_goals
    intro bad
    apply keep
    simp [changed, scratch, Order.updates] at bad ⊢
    grind
def finalCost (k : Fin 4) (j : Fin 36) (dir : Word) (n : ℕ) :=
 Sibling.cycles (pathMod k j) + Order.cost (dir >>> n)
theorem Ready.next_draw (r : Ready s sig i (n+1)) (pc : s.pc = 11264)
  (slot : j.val = i.val + (n+1)) (l : Fin 3) (layer : (s.getReg .x23).toNat = l.val)
  (control : s.getReg .x4 = Order.row l.val) :
  Segment image (Drawn s sig i (n+1) j (l.val+1)) s (n+1)
   (budget k i (s.getReg .x22) (n+1) + (2 + (finalCost k j (s.getReg .x22) (n+1) + 4))) := by
 refine r.loop.bind (b' := 0) ?_
 intro t c
 have lower : s.getReg .x23 ≠ 3 := by
  intro eq
  rw [eq, show (3 : Word).toNat = 3 by rfl] at layer
  omega
 obtain ⟨u, steps, here, h⟩ := c.lower pc lower slot
 have read := Order.segment h.entry h.site
 rw [Order.cycles, h.regs .x22 (by decide), c.index] at read
 refine .steps steps (read.bind (b' := 0) (o' := 4) ?_)
 intro w d
 obtain ⟨_, back, out⟩ := d.next_draw here l
  (by rw [h.regs .x23 (by decide), c.regs .x23 (by decide), layer])
  (by rw [h.regs .x4 (by decide), c.regs .x4 (by decide), control])
 exact .steps back (.next ⟨t, u, c, h, out⟩)
theorem Ready.terminal (r : Ready s sig i (n+1)) (pc : s.pc = 11264)
  (layer : s.getReg .x23 = 3)
  (field : Last.wide (s.getMem 12608) (s.getMem 12616) = q.val)
  (mark : (s.getMem 4384).toNat = m.val) (key : KeyExit.Stored s pk) :
  Segment image (fun _ => False) s (n+1+3) (budget k i (s.getReg .x22) (n+1) + 201) := by
 refine r.loop.bind (b' := 3) (o' := 201) ?_
 intro t c
 obtain ⟨v, steps, _, entry⟩ := c.top pc layer field mark key
 exact .steps steps (((Last.stage pk).run v ⟨q, m, _, entry⟩).bind (Compare.finish pk).run)
#print axioms Drawn.frame
#print axioms Ready.next_draw
#print axioms Ready.terminal
end Alias29.U2752.Verifier.Parent

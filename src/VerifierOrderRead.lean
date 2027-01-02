import VerifierOrderPair

/-! Compose the actual sibling reader and the two orders at all four
path sites. Both outputs are specified by the original record state. -/
namespace Alias29.U2752.Verifier.Order
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Keygen.RootPackets (Pair)
open Wire (pathMod)
set_option autoImplicit false

def pair (s : MachineState) (m q : ℕ) : Pair :=
  Last.ordered (s.getReg .x22) (BitVec.ofNat 128 (Sibling.current s))
    (BitVec.ofNat 128 (recover m q (Sibling.current s)))

def changed := Sibling.scratch ++ scratch

structure Done (s t : MachineState) (p : Pair) : Prop extends PairAt t p where
  pc : t.pc = s.pc + 280
  next : t.getReg .x24 = s.getReg .x24 + 32
  regs : RegsPreserved changed s t
  mem : ∀ a, t.getMem a = s.getMem a

variable {s t u : MachineState} {k : Fin 4} {i : Fin 36} {m q : ℕ}

private theorem combine (d : Sibling.Done s t m q) (o : ResultAt t u) :
    Done s u (pair s m q) := by
  have idx := d.regs .x22 (by decide)
  have node : Sibling.current t = Sibling.current s := by
    rw [Sibling.current, d.regs .x20 (by decide), d.regs .x21 (by decide)]
    rfl
  have same : children t = pair s m q := by
    rw [children, d.result, idx, node]
    rfl
  refine ⟨same ▸ o.toPairAt, ?_, (o.regs _ (by decide)).trans d.next,
    d.regs.trans o.regs (fun _ h => List.mem_append_left _ h)
      (fun _ h => List.mem_append_right _ h), fun a => (o.mem a).trans (d.mem a)⟩
  rw [o.pc, d.pc, BitVec.add_assoc]
  rfl

def count (s : MachineState) (m : ℕ) := Sibling.count m + cost (s.getReg .x22)
def cycles (s : MachineState) (m : ℕ) := Sibling.cycles m + cost (s.getReg .x22)

/-- No assumption about direction, pre-ordered child registers, or
the values of either 129th bit. -/
theorem read (e : Sibling.Entry s k i q) (atSite : Sibling.Site s.pc)
    (ok : Sibling.Good (pathMod k i) q (Sibling.current s)) :
    let m := pathMod k i
    ∃ t, Steps image s (count s m) (cycles s m) t ∧ Done s t (pair s m q) := by
  obtain ⟨u, d, _, code, first, _⟩ := e.advance atSite ok
  obtain ⟨t, tail, order⟩ := run code
  rw [d.regs .x22 (by decide)] at tail
  exact ⟨t, first.trans tail, combine d order⟩

/-- Specialize the reconstructed pair to a matched wire sibling. -/
theorem roundtrip (k : Fin 4) (i : Fin 36) (y : BitVec 128) (bound : y.toNat < 131 * 2^120)
    (e : Sibling.Entry s k i (Wire.pathField k i y.toNat bound).val)
    (atSite : Sibling.Site s.pc)
    (label : Sibling.current s % 2^120 % pathMod k i = y.toNat % 2^120 % pathMod k i) :
    let m := pathMod k i
    ∃ t, Steps image s (count s m) (cycles s m) t ∧
      Done s t (Last.ordered (s.getReg .x22) (BitVec.ofNat 128 (Sibling.current s)) y) := by
  obtain ⟨t, steps, out⟩ := read e atSite (Sibling.matched k i bound label)
  rw [pair, Wire.recover_pathField k i bound label, BitVec.ofNat_toNat,
    BitVec.setWidth_eq] at out
  exact ⟨t, steps, out⟩

theorem segment (e : Sibling.Entry s k i q) (atSite : Sibling.Site s.pc) :
    Segment image (fun t => Done s t (pair s (pathMod k i) q)) s 0 (cycles s (pathMod k i)) := by
  refine (e.segment atSite).bind (b' := 0) ?_
  intro u d
  obtain ⟨t, steps, out⟩ := run (d.order atSite)
  rw [d.regs .x22 (by decide)] at steps
  exact .steps steps (.next (combine d out))

end Alias29.U2752.Verifier.Order

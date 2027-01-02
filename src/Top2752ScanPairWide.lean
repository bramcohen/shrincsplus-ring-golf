import Top2752ScanAnyMode

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.Images.FieldTree (nodeLo0 nodeLo1 InMerkle)
open Alias29.U2752.HT3.Frames (addr lists)
set_option autoImplicit false

variable {im : Image} {b : Word} {s : MachineState} {j : Nat} {es : List Ent}

theorem pair_wide (c : HT3.Matched.Blocks im b) (hj : 2 ≤ j) (hj2 : j < 412)
    (pc : s.pc = TopCombine.loc b 240)
    (p4 : s.getReg .x4 = addr j) (p6 : s.getReg .x6 = addr 1) {md : Word} (mode : s.getReg .x7 = md)
    (ports : TopHash.Ports s) {cc : Nat} (hc : (lists j).toNat + 32 * cc ≤ 2^24)
    (node : Node s j es (joinLR j) cc) (len : es.length < cc) (st : Static s j)
    (sp : Static s (j / 2))
    (tree : s.getMem 0x2008 = 0) (l r : St) {li ri : Nat}
    (hli : li < HT3.Frames.capacity (2 * j)) (hri : ri < HT3.Frames.capacity (2 * j + 1))
    (p17 : s.getReg .x17 = slotAt (2 * j) li) (p18 : s.getReg .x18 = slotAt (2 * j + 1) ri)
    (hx : InMerkle (l.at' li)) (hy : InMerkle (r.at' ri))
    (lx0 : s.getMem (slotAt (2 * j) li) = nodeLo0 (l.at' li))
    (lx1 : s.getMem (slotAt (2 * j) li + 8) = nodeLo1 (l.at' li))
    (ry0 : s.getMem (slotAt (2 * j + 1) ri) = nodeLo0 (r.at' ri))
    (ry1 : s.getMem (slotAt (2 * j + 1) ri + 8) = nodeLo1 (r.at' ri)) :
    SimRun im s (askP j l r (li, ri)) (43 + (7 * es.length + 8))
      (fun t e cost => t.pc = HT3.Matched.destination b md ∧
        Inserted s t j cc (joinLR j) es e ∧ t.getReg .x8 = slotAt j es.length ∧
        ∃ k ≤ 7 * es.length + 8, cost = ⟨43 + k, 190 + k, 1, 1⟩) :=
  (pair_idx c hj hj2 pc p4 p6 (md := md) mode ports (cc := cc) hc node len st sp tree l r
    (li := li) (ri := ri) (by omega) (by omega) p17 p18 hx hy lx0 lx1 ry0 ry1).conseq le_rfl
    fun _ _ _ ⟨h1, h2, h3, _, _, h4⟩ _ => ⟨h1, h2, h3, h4⟩

end Alias29.U2752.Top.Mem

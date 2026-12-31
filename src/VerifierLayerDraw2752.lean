import VerifierLayerGate
import VerifierLayerWire
namespace Alias29.U2752.Verifier.LayerDraw
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen (newNX)
open Uniform2752.CountScreen.Draw (read widths decode decode_none)
open Keygen.RootPackets (Pair)
set_option autoImplicit false
variable {s t : MachineState} {l : Fin 4} {p : Pair} {x : BitVec 144}
theorem Frame.tables (f : Frame s t l) (loaded : RankFront.Loaded s) : RankFront.Loaded t := by
 apply loaded.keep
 intro q lo _
 unfold RankFront.start at lo
 exact f.outside q (by omega) (by intro h; rw [h] at lo; contradiction)
theorem Gate.accept (g : Gate s t l x) (ok : decode l.val x ≠ none) : t.pc = 8420 := by
 exact g.pc.trans (if_pos (Nat.lt_of_not_ge (fun ge => ok ((decode_none l.isLt x).mpr ge))))
theorem Gate.rank (g : Gate s t l x) :
  let z := BitVec.ofNat 112 (x.toNat % newNX l.val)
  z.toNat = x.toNat % newNX l.val ∧ z.toNat < newNX l.val ∧
  t.getReg .x5 = RankProduct.lo (z.setWidth 128) ∧
  t.getReg .x6 = RankProduct.hi (z.setWidth 128) := by
 obtain ⟨pos,_,_,small,_⟩ := widths l.val l.isLt
 have lt := Nat.mod_lt x.toNat pos
 have r := g.remainder
 unfold DrawResidual.words at r
 have := (t.getReg .x5).isLt
 dsimp only
 rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt.trans small)]
 refine ⟨rfl,lt,?_,?_⟩
 · rw [← BitVec.toNat_inj, (RankProduct.limbs _).1, BitVec.toNat_setWidth_of_le (by decide),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt.trans small)]
   omega
 · rw [← BitVec.toNat_inj, (RankProduct.limbs _).2, BitVec.toNat_setWidth_of_le (by decide),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt.trans small)]
   omega
#print axioms Frame.tables
#print axioms Gate.accept
#print axioms Gate.rank
end Alias29.U2752.Verifier.LayerDraw

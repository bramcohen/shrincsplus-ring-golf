import VerifierLayerGate
import VerifierLayerWire

/-! The actual HT0 entry at 8176 and the common verifier draw at 8188.
An accepted draw leaves the rank in the registers expected by the split
decoder. A rejected one halts with failure after a single HASH. -/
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

/-- The remainder fits in the 112 bits that the decoder consumes. -/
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

theorem start (pc : s.pc = 8176) (e : Input s 0 p) (h : Hash) :
    let x := read (h (query s 0 p))
    ∃ t, Gate s t 0 x ∧ RegsPreserved (.x4 :: .x23 :: clobber) s t ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + (3 + instructions 0 x)) s) =
        (evalWithAnswerFn h (Riscv.execute image fuel t)).charge (3 + cycles 0 x) 1 := by
  obtain ⟨u,steps,entry,same,pre⟩ := setup pc e
  obtain ⟨t,g,keep,run⟩ := entry.gate h
  have lf : leaf u 0 = leaf s 0 := by simp only [leaf, MachineState.getMem, same]
  have tr : tree u 0 = tree s 0 := by simp only [tree, MachineState.getMem, same]
  have eq : query u 0 p = query s 0 p := by rw [query,lf,tr]; rfl
  rw [eq] at g run
  refine ⟨t,⟨⟨g.index,g.ptr,g.leaf.trans lf,g.tree.trans tr,
    g.saved.trans (pre .x24 (by decide)),?_⟩,g.pc,g.quotient,g.remainder⟩,
    pre.trans keep (by decide) (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)),
    fun fuel => ?_⟩
  · intro q hq ne
    rw [g.outside q hq ne, MachineState.getMem, same]
    rfl
  · rw [Nat.add_comm 3 (instructions _ _), ← Nat.add_assoc, steps.execute,
      evalWithAnswerFn_map, run, charge_charge]

theorem Entry.halt (e : Entry s l p) (h : Hash)
    (bad : decode l.val (read (h (query s l p))) = none) :
    let x := read (h (query s l p))
    ∃ z : MachineState, z.pc = 8416 ∧ z.getReg .x10 = 1 ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + (instructions l x + 3)) s) =
        ⟨.failure,z,cycles l x + 3,1⟩ := by
  obtain ⟨t,g,_,run⟩ := e.gate h
  have pc := g.pc.trans (if_neg (Nat.not_lt.mpr ((decode_none l.isLt _).mp bad)))
  obtain ⟨z,final,status,_,halt⟩ := reject pc h
  refine ⟨z,final,status,fun fuel => ?_⟩
  rw [Nat.add_comm (instructions _ _) 3, ← Nat.add_assoc, run, halt]
  rfl

end Alias29.U2752.Verifier.LayerDraw

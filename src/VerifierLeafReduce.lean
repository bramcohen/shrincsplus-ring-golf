import VerifierLeafLoad

/-! Reduce the last HASH reply. The shift comes from the control
row, giving 119 low bits on HT1 and HT2 and 120 on HT0 and HT3. -/
namespace Alias29.U2752.Verifier.Leaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open PairWrite (Ends src)
open LeafDispatch (Answer Ports Block)
open VerifyPlan (candidate)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 540000
open LeafAnswer (node gap upper)

def reduce (t : MachineState) := finish.res.toState t

def clobber : List Reg := [.x5,.x6,.x7,.x8,.x10,.x11,.x12,.x20,.x21,.x23]

variable {s u t z : MachineState} {l : Fin 4} {xs : Ends} {a : Answer}

private theorem rowWord (d : LayerDraw.Rows t) (l : Fin 4) :
    t.getMem (LayerDraw.row l + 96) = BitVec.ofNat 64 (LeafAnswer.width l - 64) := by
  have eq : t.getMem (LayerDraw.row l + 96) = _ := d l 12
  rw [eq]
  clear eq
  revert l
  decide +kernel

private def merged (w m q : Word) :=
  ((m <<< ((0#64 - w).toNat % 64)) >>> ((0#64 - w).toNat % 64)) |||
    (rv64_remu q 131#64 <<< (w.toNat % 64))

private theorem eq_upper (l : Fin 4) (m q : Word) :
    merged (BitVec.ofNat 64 (LeafAnswer.width l - 64)) m q =
      upper (gap (BitVec.ofNat 64 l.val)) m q := by
  rcases LayerDraw.cases4 l with rfl|rfl|rfl|rfl <;> rfl

private theorem limbs (dest : t.getReg .x12 = 4112) (ptr : t.getReg .x4 = LayerDraw.row l)
    (data : LayerDraw.Rows t) (ans : LeafDispatch.Reply t a) :
    (reduce t).getReg .x20 = (node l a).extractLsb' 0 64 ∧
    (reduce t).getReg .x21 = (node l a).extractLsb' 64 64 := by
  rw [(LeafAnswer.parts l a).1,(LeafAnswer.parts l a).2]
  constructor
  · change t.getMem (t.getReg .x12) = _
    rw [dest,ans.1]
  · change merged (t.getMem (t.getReg .x4 + 96)) (t.getMem (t.getReg .x12 + 8))
      (t.getMem (t.getReg .x12 + 16)) = _
    rw [dest,ptr,rowWord data,eq_upper,show (4112+8 : Word) = 4120 from rfl,
      show (4112+16 : Word) = 4128 from rfl,ans.2.1,ans.2.2.1]

structure Done (s u z : MachineState) (l : Fin 4) (a : Answer) : Prop where
  pc : z.pc = 11008
  low : z.getReg .x20 = (node l a).extractLsb' 0 64
  high : z.getReg .x21 = (node l a).extractLsb' 64 64
  index : z.getReg .x23 = BitVec.ofNat 64 l.val
  ptr : z.getReg .x4 = LayerDraw.row l
  leaf : z.getReg .x26 = LayerDraw.leaf s l
  tree : z.getReg .x27 = LayerDraw.tree s l
  data : LayerDraw.Rows z
  regs : RegsPreserved clobber u z
  mem : ∀ w : Word, w.toNat < 4096 ∨ 4160 ≤ w.toNat → z.getMem w = u.getMem w

theorem Done.value (d : Done s u z l a) :
    Last.wide (z.getReg .x20) (z.getReg .x21) = LeafAnswer.value l a ∧
      Last.wide (z.getReg .x20) (z.getReg .x21) < 131 * 2^LeafAnswer.width l := by
  obtain ⟨lo,hi⟩ := LeafAnswer.bound l a
  rw [d.low,d.high,Last.wide,BitVec.extractLsb'_toNat,BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero,Nat.shiftRight_eq_div_pow,LeafAnswer.node_nat]
  omega

theorem Done.tables (d : Done s u z l a) (h : RankFront.Loaded u) : RankFront.Loaded z :=
  h.keep fun w lo _ => d.mem w (.inr ((by decide : 4160 ≤ RankFront.start).trans lo))

theorem Done.saved (d : Done s u z l a) :
    z.getMem 4400 = u.getMem 4400 ∧ z.getMem 4416 = u.getMem 4416 ∧ z.getMem 4424 = u.getMem 4424 :=
  ⟨d.mem _ (by decide),d.mem _ (by decide),d.mem _ (by decide)⟩

theorem Entry.finish (e : Entry s u l xs) (out : LeafDispatch.Output (start u) t a) :
    Steps image t 11 14 (reduce t) ∧ Done s u (reduce t) l a := by
  have dest : t.getReg .x12 = 4112 := ((ports u).after out.frame).dest
  have ptr := (out.frame.regs .x4 (by decide)).trans
    ((setup_regs u .x4 (by decide)).trans e.ptr)
  have ok : finish.res.obligs t := by
    simp only [Result.obligs,finish.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,dest,ptr]
    rcases LayerDraw.cases4 l with rfl|rfl|rfl|rfl <;> decide +kernel
  have st := symRun_sound Leaf.finish (LayerDraw.partAt 697 11 (by decide)) t
    (show t.pc = 10964 from out.pc) ok
  have mem (w : Word) (h : w.toNat < 4096 ∨ 4160 ≤ w.toNat) : t.getMem w = u.getMem w :=
    (out.frame.mem w h).trans (setup_mem u w h)
  have data : LayerDraw.Rows t :=
    e.data.keep (fun w lo _ => mem w (.inr ((by decide : 4160 ≤ rows).trans lo)))
  obtain ⟨low,high⟩ := limbs dest ptr data out.answer
  have regs : RegsPreserved clobber u (reduce t) := by
    have pre : RegsPreserved clobber u t :=
      (setup_regs u).trans out.frame.regs (by decide) (by decide)
    have post : RegsPreserved clobber t (reduce t) :=
      SymState.regsPreserved (st := finish.res.st) (by decide) t _
    exact pre.trans post (fun _ h => h) (fun _ h => h)
  exact ⟨st,rfl,low,high,(out.frame.regs .x23 (by decide)).trans e.layerWord,ptr,
    (regs .x26 (by decide)).trans e.leaf,(regs .x27 (by decide)).trans e.tree,
    fun j i => data j i,regs,fun w h => mem w h⟩

end Alias29.U2752.Verifier.Leaf

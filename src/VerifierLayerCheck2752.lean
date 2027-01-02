import VerifierLayerCoverage

/-! From the decoded layer at PC 8712 to plain-chain entry at PC 8920
or either local HALT. The sibling range is checked before coverage. -/
namespace Alias29.U2752.Verifier.LayerCheck
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row
open LayerDraw (Decoded row partAt)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 870000

variable {s t : MachineState} {l : Fin 4} {x : BitVec 144} {v : Draw.Entry l.val}

/-- The high quotient is tested before either store. HALT leaves
the entire decoder memory unchanged on this path. -/
theorem rejectHigh (d : Decoded s t l x v) (q : quotient s l < fieldRadix l)
    (bad : radix l ≤ sibling s l v) (h : Hash) :
    ∃ z : MachineState, z.pc = 8792 ∧ z.getReg .x10 = 1 ∧
      (∀ a, z.getMem a = t.getMem a) ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+21) t) = ⟨.failure,z,33,0⟩ := by
  obtain ⟨u,tu,r⟩ := guard d q
  have pc := r.pc.trans (if_neg (not_lt.mpr bad))
  have codeAt := partAt 152 3 (by decide)
  have st := symRun_sound stopHigh codeAt u pc trivial
  have halt := symRun_ecall stopHigh codeAt u trivial rfl
  exact ⟨stopHigh.res.toState u, rfl,rfl,r.mem,
    fun fuel => evaluated_prefix_halt (tu.trans st) h fuel halt rfl⟩

theorem rejectCoverage (d : Decoded s t l x v) (q : quotient s l < fieldRadix l)
    (ok : sibling s l v < radix l) (bad : ¬(layer l.val).Covers v.word) (h : Hash) :
    ∃ z : MachineState, z.pc = 8916 ∧ z.getReg .x10 = 1 ∧
      Prepared t z l (sibling s l v) ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+145) t) = ⟨.failure,z,184,0⟩ := by
  obtain ⟨u,tu,p,pc⟩ := branch d q ok
  have valid := (Draw.readback l.isLt d.accepted).2.2.1
  rw [if_neg (mt (Coverage.wide_iff l.isLt valid).mp bad)] at pc
  have codeAt := partAt 183 3 (by decide)
  have st := symRun_sound stopCover codeAt u pc trivial
  have halt := symRun_ecall stopCover codeAt u trivial rfl
  have keep : RegsPreserved clobber u (stopCover.res.toState u) :=
    SymState.regsPreserved (st := stopCover.res.st) (by decide) u _
  exact ⟨stopCover.res.toState u, rfl,rfl,
    ⟨p.plain,p.lo,p.hi,p.regs.trans keep (fun _ h => h) (fun _ h => h),p.mem⟩,
    fun fuel => evaluated_prefix_halt (tu.trans st) h fuel halt rfl⟩

/-- `s` is the draw input and `t` the state just after decoding.
The two writes relative to `t` supply the first parent after the leaf. -/
structure Ready (s t u : MachineState) (l : Fin 4) (v : Draw.Entry l.val) : Prop
    extends Prepared t u l (sibling s l v) where
  pc : u.pc = 8920
  index : u.getReg .x23 = BitVec.ofNat 64 l.val
  ptr : u.getReg .x4 = row l
  leaf : u.getReg .x26 = LayerDraw.leaf s l
  tree : u.getReg .x27 = LayerDraw.tree s l
  saved : u.getMem 4400 = s.getReg .x24
  data : LayerDraw.Rows u
  tables : RankFront.Loaded u
  word : ∀ i : Fin ((layer l.val).plain + 9),
    u.getMem (BitVec.ofNat 64 (RankFront.output + 8*i.val)) = BitVec.ofNat 64 (v.word i)
  valid : (layer l.val).Valid v.word
  covers : (layer l.val).Covers v.word
  small : sibling s l v < radix l

theorem advance (d : Decoded s t l x v) (q : quotient s l < fieldRadix l)
    (ok : sibling s l v < radix l) (cover : (layer l.val).Covers v.word) :
    ∃ u, Steps image t 142 181 u ∧ Ready s t u l v := by
  obtain ⟨u,tu,p,pc⟩ := branch d q ok
  have valid := (Draw.readback l.isLt d.accepted).2.2.1
  rw [if_pos ((Coverage.wide_iff l.isLt valid).mpr cover)] at pc
  refine ⟨u,tu,⟨p,pc,(p.regs .x23 (by decide)).trans d.index,
    (p.regs .x4 (by decide)).trans d.ptr,(p.regs .x26 (by decide)).trans d.leaf,
    (p.regs .x27 (by decide)).trans d.tree,
    (p.mem 4400 (by decide) (by decide)).trans d.saved, p.mem.rows d.data,
    ?_,?_,valid,cover,ok⟩⟩
  · apply d.tables.keep
    intro a low _
    unfold RankFront.start at low
    exact p.mem a (by intro e; rw [e] at low; contradiction)
      (by intro e; rw [e] at low; contradiction)
  · intro i
    have len := geometry.2.1 l.val l.isLt
    have lo : 16384 ≤ (BitVec.ofNat 64 (RankFront.output + 8*i.val)).toNat := by
      unfold RankFront.output
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
    exact (p.mem _ (by intro e; rw [e] at lo; contradiction)
      (by intro e; rw [e] at lo; contradiction)).trans (d.word i)

end Alias29.U2752.Verifier.LayerCheck

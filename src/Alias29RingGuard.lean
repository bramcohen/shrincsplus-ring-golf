import Alias29RingStable
import Alias29RingSupport
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 210000
set_option maxRecDepth 4200

open FieldTree ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside)
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Scheme

open Digest Loop Retry FieldTree.Sr
noncomputable section
variable {s n k i x t q P} {seed : BitVec 128} {v u : MachineState} {y c z d}


def guarded (a : Word) :=
  a.toNat < 4096 ∨ 65536 ≤ a.toNat ∧ a.toNat < 393216 ∨ 0xde0000 ≤ a.toNat ∧ a.toNat < 0xfcfb00

def held (s t : MachineState) : Prop :=
  t.getReg .x2 = s.getReg .x2 ∧ ∀ a : Word, guarded a → t.getMem a = s.getMem a

structure Conditions (seed : BitVec 128) (P : Guard) : Prop where
  input : ∀ u, P u → Pre.Inputs seed u
  upper : ∀ u, P u → (u.getReg .x2).toNat ≤ 16736256
  lower : ∀ u, P u → 0xfcfb00+528 ≤ (u.getReg .x2).toNat
  first : ∀ u, P u → dp u 0
  keep : ∀ u v, P u → held u v → P v

theorem guarded.reserve {a : Word} (h : guarded a) : reserve a := by
  unfold guarded at h
  unfold Ring.reserve
  omega
theorem Conditions.recover (g : Conditions seed P) (h : P u) : Recover P u := by
  intro z eq m
  apply g.keep u z h
  exact ⟨eq,fun a ha => m _ (by unfold guarded at ha;omega)⟩

theorem entryGuard (h : Start P q s n k i x t) (g : Conditions seed P) : P t := by
  obtain ⟨w,j,a,b,r,_⟩ := h.source
  apply g.keep w t a
  refine ⟨congrArg Prod.fst (r.2.2.2.2.1.trans b.2.2.1),?_⟩
  intro z l
  have m := r.2.2.2.2.2.1 z (by unfold guarded at l;omega)
  by_cases lo : z.toNat < 4096
  · exact m.trans (b.2.1 z lo)
  · exact m.trans (b.1 z (by unfold guarded at l;omega))

theorem preStable (h : Start P q s n k i x t) (g : Conditions seed P)
    (p : Pre.Prepared (st240 t) (Pre.position x) (Pre.first x) v y c) :
    Stable t v := by
  have l := g.lower t (entryGuard h g)
  have a := g.upper t (entryGuard h g)
  have r : (st240 t).getReg .x2 = t.getReg .x2 := rfl
  refine ⟨fun z hz => (p.regs z (by
    have j : ∀ r ∈ Startup.callerClob, r ∈ resumeClob := by decide
    exact fun h => hz (j _ h))).trans ?_,?_⟩
  · have j : z ≠ .x1 := by rintro rfl;exact hz (by decide)
    cases z <;> first | rfl | contradiction
  · intro z hz
    apply p.mem
    simp only [Pre.ranges,Pre.ADDR_UB,stk,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,r]
    unfold Ring.reserve at hz
    omega

theorem Conditions.advance (g : Conditions seed P) (hu : P u) (a : Stable u v) : P v :=
  g.keep u v hu ⟨a.regs _ (by decide), fun z l => a.mem _ l.reserve⟩
#print axioms preStable
end
end Alias29.Images.Ring

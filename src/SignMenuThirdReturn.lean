import SignMenuRouteNext

/-! At the third menu return the parent is either the first shared
parent at step two or its sibling at step zero. The old owner-zero
record can be marked as a twin, so the storage proof allows that write. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place Mark)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Stores
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {A : Word → Prop} {old decoded s t v u w : MachineState} {p : Place} {n b : Nat}
  {entry : MachineState} {q : Hash} {a : BitVec 256} {mark : Mark}
  {P : Projection} {st : St} {budget : Layer → Nat}

open Owner (Height Target NextReady)
variable {h : Height} {k f z len o : Nat} {x pc : Word}

/-- Arbitrary list lengths, including the revisit where one old
record may also be marked. -/
theorem WalkFrame.visit (support : ∀ x, A x → Retained x)
    (e : OwnerMenu.Entry s pc f z len) (out : OwnerMenu.Result q s u t pc f z len) :
    WalkFrame A s t := by
  have keep (a : Word) (lo : 0x100000 ≤ a.toNat) (hi : a.toNat < 0x101000) :
      t.getMem a = s.getMem a := by
    have := e.frame_lo
    have := e.list_lo
    refine out.frame a (e.outside a lo) (by omega) (.inl (by omega)) ?_
    intro i found
    have lower := (OwnerTip.search_found found).1
    omega
  exact ⟨out.ports.state.trans e.ports.state.symm,out.saved _ (by decide),
    keep _ (by decide) (by decide),keep _ (by decide) (by decide),out.retained e support⟩

def thirdParent (h : Height) (o : Nat) : Word :=
  if o = 0 then h.parentPtr else h.parentPtr+64

structure ThirdReturn (h : Height) (f z len o : Nat) (t : MachineState) : Prop where
  pc : t.pc = TopSeek.loc h.seek 18
  ptr : t.getReg .x4 = atByte f
  root : t.getReg .x6 = 0x101040
  pass : t.getReg .x7 = 0
  radix : t.getReg .x27 = 131
  parent : TopSeek.word t (atByte f) 20 = thirdParent h o
  step : t.getMem (thirdParent h o+24) = if o = 0 then 2 else 0
  start : OwnerTip.read t f = z
  finish : OwnerTip.read t (f+4) = z+32*len+32
  twin : (t.getReg .x26 = 0 ∧ OwnerTip.read t (z+32*len+28) = 0) ∨
    (o = 0 ∧ t.getReg .x26 = 1 ∧ OwnerTip.read t (z+32*len+28) = 1 ∧ OwnerTip.read t (z+28) = 1)

private theorem parentFields (target : Target h x k f z len o) (a : NextReady h s)
    (again : x = atByte h.firstFrame → s.getMem (h.parentPtr+24) = 2)
    (e : OwnerMenu.Entry s h.tip f z len) (out : OwnerMenu.Result q s u t h.tip f z len) :
    TopSeek.word t (atByte f) 20 = thirdParent h o ∧
    t.getMem (thirdParent h o+24) = if o = 0 then 2 else 0 := by
  have keep (addr : Word) (range : 0x101000 ≤ addr.toNat ∧ addr.toNat < z ∧ addr.toNat ≠ f) :
      t.getMem addr = s.getMem addr := by
    refine out.frame addr (e.outside addr (by omega)) range.2.2 (.inl (by omega)) ?_
    intro i found
    have lower := (OwnerTip.search_found found).1
    omega
  constructor
  · rw [TopSeek.word,keep _ (by cases target <;> cases h <;> decide)]
    cases target
    · exact a.parent
    · exact a.link
  · rw [keep _ (by cases target <;> cases h <;> unfold thirdParent <;> decide)]
    cases target
    · exact again rfl
    · exact a.fresh

private theorem targetTwin (target : Target h x k f z len o)
    (zero : s.getReg .x26 = 0) (out : OwnerMenu.Result q s u t h.tip f z len) :
    (t.getReg .x26 = 0 ∧ OwnerTip.read t (z+32*len+28) = 0) ∨
    (o = 0 ∧ t.getReg .x26 = 1 ∧ OwnerTip.read t (z+32*len+28) = 1 ∧ OwnerTip.read t (z+28) = 1) := by
  rw [out.twins,out.twin]
  cases eq : (OwnerMenu.plan q s u f z len).found with
  | none => exact .inl ⟨zero,rfl⟩
  | some i =>
    obtain ⟨lo,hi,_,_⟩ := OwnerTip.search_found eq
    have old := out.earlier i eq
    cases target
    · have same : i = h.firstList := by omega
      exact .inr ⟨rfl,rfl,rfl,same ▸ old⟩
    · omega

theorem NextVisit.returned (visit : NextVisit h w s k f z len o) (draw : Draw h v w)
    (out : OwnerMenu.Result q s u t h.tip f z len) : ThirdReturn h f z len o t := by
  have again (ptr : w.getReg .x4 = atByte h.firstFrame) : s.getMem (h.parentPtr+24) = 2 := by
    rcases draw.choice with ⟨_,_,_,step,_⟩|⟨_,_,other,_⟩
    · exact (congrFun visit.mem _).trans step
    · exact False.elim ((show h.parentPtr+64 ≠ atByte h.firstFrame by cases h <;> decide)
        (other.symm.trans ptr))
  obtain ⟨link,step⟩ := parentFields visit.target visit.ready again visit.entry out
  refine ⟨?_,(out.saved _ (by decide)).trans visit.entry.ptr,
    (out.saved _ (by decide)).trans visit.root,(out.saved _ (by decide)).trans visit.pass,
    out.divisor.trans visit.ready.radix,link,step,out.start,out.last,targetTwin visit.target visit.twin out⟩
  rw [out.pc,OwnerTip.dispatch,if_pos visit.pass]
  cases h <;> rfl

end Alias29.U2752.Signer.Scan.Attached.Route

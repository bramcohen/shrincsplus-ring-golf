import Uniform2752NonceAcrossBudget
import Uniform2752NonceMixedStart

/-! Mixed induction and the full frame case. See NonceAcrossBudget2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.Owner.Heap (beginAt endAt limitAt)
open Attached.Route (height)
open Cache (Slot)
open Reserve (rank)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {x : Paid} {g : Hash} {h : Height} {a b s t u v : MachineState}
  {D : MenuRelation} {A c : ℕ → ℕ} {L : Finset (Slot h)} {j n : ℕ}

def AcrossProgress (D : MenuRelation) (x : Paid) (g : Hash) (h : Height) (a b : MachineState) :=
  ∀ {s t B}, AcrossSmaller D x g h a b B → Held a b s t →
    BoundaryFor D x h s t B → AcrossWithin x g a b s t B

theorem AcrossProgress.run (p : AcrossProgress D x g h a b) (B : ℕ) :
    ∀ {s t}, Held a b s t → BoundaryFor D x h s t B → AcrossWithin x g a b s t B := by
  induction B using Nat.strong_induction_on with
  | h B ih =>
    intro s t held state
    exact p (by intro i j M lt keep next; exact ih M lt keep next) held state

theorem acrossInitial {d w z b₀ : MachineState} {y : ℕ}
    (f : Front x d w y u z a b₀) (rows : OrdinaryRows x a) (start : LocalSeek x.p y b)
    {input : ShrincsGolf.Input legacy2752.sizes .sign}
    (high : Stores.Menu.High (initialState legacy2752 .sign input) b)
    (p : AcrossProgress (mixedMenu a b) x g (height x.p) a b) :
    AcrossBudget x g a b a b 666311421 666311421 := by
  have path := p.run _ (mixedHeld f start) (.seek (mixedStart f rows start high))
  have limit := Reserve.initialRank f.pair.first f.vacant.1 (beginAt a)
  unfold AcrossWithin at path
  rw [f.fresh.1.amount.1,f.fresh.1.amount.2.2,start.fresh.amount.2.2] at path
  exact path.weaken (by omega) (by omega)

theorem acrossMiss {m r : ℕ} (left : MissSite x.caller s) (right : MissSite x.caller t)
    (ml : 7 ≤ m) (mr : 7 ≤ r) : AcrossBudget x g a b s t m r := by
  obtain ⟨u,l,one,_,_⟩ := left.dry x.h
  obtain ⟨v,path,two,_,_⟩ := right.dry g
  exact ⟨u,v,3,3,⟨l.1,[],l.2,by simp⟩,⟨path.1,[],path.2,by simp⟩,.inl ⟨one,two,ml,mr⟩⟩

theorem acrossStatic (x : Paid) (g : Hash) (l : Steps image s n n u) (r : Steps image t n n v)
    (one : TopSeek.Kept s u) (two : TopSeek.Kept t v)
    (outside : ¬ Direct.inside Issue.OwnerExit.windows u.pc) (eq : v.pc = u.pc) :
    OwnerWalkFor x.h g x.p s t u v n :=
  OwnerWalkFor.ordinary x.h g x.p (cursorStable (fun z _ => congrFun one.mem z))
    (cursorStable (fun z _ => congrFun two.mem z)) l r le_rfl le_rfl outside eq

theorem SeekingFor.acrossFull (node : SeekingFor D x A c L s t j) (eq : h = height x.p)
    (lo : 1 < j) (done : limitAt s j ≤ endAt s j) : AcrossWithin x g a b s t (rank A c L s j) := by
  have b := node.both
  have other : limitAt t j ≤ endAt t j := by
    rw [b.ctx.desc.limits j node.lo node.hi,b.ok.book.frames.finish node.lo node.hi]
    exact done
  obtain ⟨u,l,f,one⟩ := fullMiss eq b.left b.ctrl node.pc node.ptr lo node.hi done
  obtain ⟨v,r,keep,two⟩ := fullMiss eq b.right b.ctrl' node.pc' node.ptr' lo node.hi other
  have walk := acrossStatic x g l r f keep
    (by rw [one.pc]; generalize x.caller = tree; cases tree <;> decide) (two.pc.trans one.pc.symm)
  have := Reserve.floor A c L s j
  refine AcrossWithin.prepend (M := 7) ?_ walk (by omega)
  unfold AcrossWithin
  exact acrossMiss one two (by omega) (by omega)

#print axioms AcrossProgress.run
#print axioms acrossInitial
#print axioms acrossMiss
#print axioms acrossStatic
#print axioms SeekingFor.acrossFull
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live

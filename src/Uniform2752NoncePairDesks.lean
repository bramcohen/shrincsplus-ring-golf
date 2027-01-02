import Uniform2752NonceVisibleDesk

/-! VisiblePairDesks2752. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open ShrincsGolf
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (frame FibTab DigTab)
open Outer.Joint.ExtMeterB.Seed
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
attribute [local irreducible] frame

open Channel Channel.Live
namespace VisibleDesk
variable {sz : Sizes} {B I : Type} {n : ℕ}

variable (C : I → Copy sz B n) (fib : B → FibTab)
    (bids : B → List (Entry sz) → Query → Bid)


def PairDesks : Prop :=
  ∀ i j, (C i).tag = (C j).tag → ∃ p : Desk sz,
    p.selector = fib (C i).tag ∧ (C i).Matches p ∧ (C j).Matches p

theorem compatible_of_pairs (P : Wd → Wd → Prop)
    (pairs : ∀ d y e z, P d y → P e z → ∃ a : Option Wd, a.getD d = y ∧ a.getD e = z) :
    Compatible P := by
  by_cases forced : ∃ d y, P d y ∧ d ≠ y
  · obtain ⟨d,y,hy,ne⟩ := forced
    have fixed : ∀ e z, P e z → y = z := by
      intro e z hz
      obtain ⟨a,h₁,h₂⟩ := pairs d y e z hy hz
      cases a with
      | none => exact (ne h₁).elim
      | some w => exact Eq.trans (Eq.symm h₁) h₂
    left
    rintro z z' ⟨e,hz⟩ ⟨e',hz'⟩
    exact (fixed e z hz).symm.trans (fixed e' z' hz')
  · right
    intro d y hy
    by_contra h
    exact forced ⟨d,y,hy,h⟩

theorem pairDesks_iff : PairDesks C fib ↔ Tests C fib := by
  constructor
  · intro pairs
    constructor
    · rintro b E m l y z ⟨i,es,si,ti,ei,li,yi⟩ ⟨j,fs,sj,tj,ej,lj,zj⟩
      obtain ⟨p,_,hi,hj⟩ := pairs i j (ti.trans tj.symm)
      have left := ((C i).sign_eq p es m).symm.trans (hi.sign es m si)
      have right := ((C j).sign_eq p fs m).symm.trans (hj.sign fs m sj)
      rw [ei,li,yi] at left
      rw [ej,lj,zj] at right
      exact left.symm.trans right
    · intro b E q
      apply compatible_of_pairs
      rintro d y e z ⟨fr,np,i,es,fi,ti,ei,di,yi⟩ ⟨_,_,j,fs,fj,tj,ej,dj,zj⟩
      obtain ⟨p,_,hi,hj⟩ := pairs i j (ti.trans tj.symm)
      have left := ((C i).word_eq p es q fr np).symm.trans (hi.fresh es q fi)
      have right := ((C j).word_eq p fs q fr np).symm.trans (hj.fresh fs q fj)
      rw [ei,di,yi] at left
      rw [ej,dj,zj] at right
      exact ⟨p.partialWord E q,left,right⟩
    · rintro b y z ⟨i,es,fi,ti,yi⟩ ⟨j,fs,fj,tj,zj⟩
      obtain ⟨p,_,hi,hj⟩ := pairs i j (ti.trans tj.symm)
      have left := ((C i).pad_eq p es).symm.trans (hi.fresh es padding fi)
      have right := ((C j).pad_eq p fs).symm.trans (hj.fresh fs padding fj)
      exact (left.trans yi).symm.trans (right.trans zj)
    · intro i es q l hit fr
      obtain ⟨p,sel,hi,_⟩ := pairs i i rfl
      rw [← sel]
      exact ((C i).frame_eq p es q fr).symm.trans (hi.fresh es q hit)
  · intro tests i j eq
    obtain ⟨p,sel,_,ok⟩ := sufficient C fib (fun _ _ _ => ⟨0,true,fun _ => False⟩) tests
    exact ⟨p (C i).tag,sel _,ok i,eq.symm ▸ ok j⟩

theorem pairDesks_realizable : PairDesks C fib ↔ Realizable C fib bids :=
  (pairDesks_iff C fib).trans (realizable_iff C fib bids).symm

#print axioms compatible_of_pairs
#print axioms pairDesks_iff
#print axioms pairDesks_realizable
end VisibleDesk
end
end Uniform2754.Compiler.Tape.ReaderService

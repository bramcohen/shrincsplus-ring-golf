import SignLogRetained2752
import SignLogRetryHandoff2752
import SignHeadExact
import SignLogIndexedBoot2752

/-! See SignLogRetainedTop2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open PathWire (profile observed)
open PathWire.Selected (Offer Opp Tail)
open Stores.OwnerOffer (query)
open Stores.OwnerOffer.Callback (Done)
open Uniform2752.Digest (Accepted pick layout good)
open Uniform2752.GiveUp.Phys.LogCapPrefix
open Verifier.Descriptors (profileIndex)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
attribute [local irreducible] msg Alias29.Contest.SaltWire.index
open Attached.Route (HeadFrame HeadTrail OwnerInputs)
open PathWire (Span)
open Alias29.Images.FieldTree (Node InMerkle)
open Verifier.Reference.Selected (leafWord)
variable {x : Paid} {d w u z a b s t i : MachineState} {y : ℕ}

structure RootWordsAt (p : Node × Node) (v : MachineState) : Prop where
  left : HT3.value (v.getMem 5008) (v.getMem 5016) = Top.quotient p.1
  right : HT3.value (v.getMem 5024) (v.getMem 5032) = Top.quotient p.2

theorem Paid.rootWords (x : Paid) : RootWordsAt x.roots x.old := by
  obtain ⟨p,⟨_,same⟩,stored,_,_⟩ := x.scan.carry.stored
  have eq : p = x.roots := same.symm.trans x.returned.pair
  subst p
  exact ⟨stored.leftQuotient,stored.rightQuotient⟩

theorem RootWordsAt.boot {e tr : MachineState} {h : Hash} {p : Node × Node}
    (f : LogCap.BootFrame e tr h p s) : RootWordsAt p s :=
  ⟨f.tokens.leftQuotient,f.tokens.rightQuotient⟩

theorem RootWordsAt.move {p : Node × Node} (r : RootWordsAt p s)
    (keep : ∀ q, LogCap.RootQuotientWord q → t.getMem q = s.getMem q) :
    RootWordsAt p t := by
  constructor
  · rw [keep 5008 (by unfold LogCap.RootQuotientWord; decide),
        keep 5016 (by unfold LogCap.RootQuotientWord; decide)]
    exact r.left
  · rw [keep 5024 (by unfold LogCap.RootQuotientWord; decide),
        keep 5032 (by unfold LogCap.RootQuotientWord; decide)]
    exact r.right

theorem RootWordsAt.saved {p : Node × Node} (r : RootWordsAt p s)
    (keep : ∀ q, LogCap.SavedWord q → t.getMem q = s.getMem q) :
    RootWordsAt p t :=
  r.move fun q hq => keep q (.inr (.inr (.inr (.inr hq))))

theorem RootWordsAt.walk {p : Node × Node} (r : RootWordsAt p s)
    (chain : Relation.ReflTransGen (fun v u : MachineState =>
      ∀ q, LogCap.RootQuotientWord q → u.getMem q = v.getMem q) s t) :
    RootWordsAt p t := by
  induction chain with
  | refl => exact r
  | tail _ step ih => exact ih.move step

theorem Front.topTriple (f : Front x d w y u z a b) (launch : Launch x d w)
    (k : Held a b s t) : (Signer.PackValue.triple s.mem 139).toNat = HeadTrail.other x.p d := by
  obtain ⟨pr,_,_,trail,_,_⟩ := f.trail
  have span : Span z a := fun q lo hi => f.pair.first.storage q (.inl (.inr ⟨lo,hi⟩))
  have frame : HeadFrame z a := fun q hq => f.pair.first.storage q (.inr hq)
  have first := trail.move span frame
  have next := first.move (t := s) (fun q lo hi => k.left q (by omega)) k.left.head
  exact next.other_value launch.blank

def Paid.along (x : Paid) : Node :=
  if x.p.2.2.2.val < 256 then x.roots.1 else x.roots.2

def Paid.across (x : Paid) : Node :=
  if x.p.2.2.2.val < 256 then x.roots.2 else x.roots.1

theorem topOffset (r : ℕ) (hr : r < 412) :
    HT3.opposite r (HT3.top r) = if r < 256 then 16 else 0 := by
  unfold HT3.opposite HT3.node HT3.leaf HT3.top
  by_cases h : r < 312 <;> simp only [h,if_true,if_false] <;> split_ifs <;> first | rfl | omega

theorem Launch.quotient (l : Launch x d w) (p : RootWordsAt x.roots x.old) :
    HeadTrail.other x.p d = Top.quotient x.across := by
  have kept : RootWordsAt x.roots d :=
    p.move fun q hq => decode_pack l.hit q (.inr hq)
  unfold HeadTrail.other Paid.across
  try dsimp only
  rw [topOffset _ x.p.2.2.2.isLt]
  split
  · exact kept.right
  · exact kept.left

def Retained.wire (r : Retained x d w z s i) :=
  r.offer.ok.head.attach (r.o.fields (profileIndex r.a))

theorem Retained.quotient (r : Retained x d w z s i)
    (f : Front x d w y u z a b) (l : Launch x d w) (k : Held a b s t)
    (p : RootWordsAt x.roots x.old) : r.wire.top.val = Top.quotient x.across :=
  (f.topTriple l k).trans (l.quotient p)

#print axioms Paid.along
#print axioms Paid.across
#print axioms Retained.wire

#print axioms Paid.rootWords
#print axioms RootWordsAt.boot
#print axioms RootWordsAt.move
#print axioms RootWordsAt.saved
#print axioms RootWordsAt.walk
#print axioms Front.topTriple
#print axioms topOffset
#print axioms Launch.quotient
#print axioms Retained.quotient
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end

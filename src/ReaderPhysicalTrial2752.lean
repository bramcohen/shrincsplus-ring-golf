import ReaderPhysicalSuccess2752

/-! ReaderPhysicalTrial2752.md. Read the control of the specified paid trial. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open ShrincsGolf OracleComp
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM (Away)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.U2752.Top (root scanFull)
open _root_.Alias29.U2752.Signer.TopTokens (mark)
open Uniform2752.Digest (pick)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
  (Paid HasOffer FirstTrial pairedFirst)
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

variable {x y : Paid} {p z : P} {a b : Reading z}

structure Shot (x : Paid) (a : Reading z) : Prop where
  key : x.sk = a.1
  hash : x.h = a.2.1
  place : x.p = z
  real : a.2.2.Realized a.1 a.2.1
  paid : a.2.2.ForPaid x

theorem Shot.success (shot : Shot x a) : HasOffer x := by
  obtain ⟨_,_,_,_,_,hit,_⟩ := shot.paid
  obtain ⟨v,t,out,_⟩ := hit.run
  exact ⟨v,t,out⟩

theorem shot_iff (pos : x.p = z) : HasOffer x ↔ ∃ a : Reading z, Shot x a := by
  subst z
  constructor
  · rintro ⟨v,t,out⟩
    obtain ⟨r,real,paid⟩ := snapshotOfReturned out
    exact ⟨(x.sk,x.h,r),rfl,rfl,rfl,real,paid⟩
  · rintro ⟨c,shot⟩
    exact shot.success

theorem Shot.trace (shot : Shot x a) : ∃ qs, ModelTrace a (modelEntry x) qs := by
  obtain ⟨j,⟨typed,n,⟨path,qs,trace,allowed⟩,_⟩,ret⟩ := shot.paid.peer shot.place
  rw [shot.hash] at path trace
  rw [shot.place] at allowed
  exact ⟨qs,⟨x,shot.key,shot.hash,shot.place,rfl,shot.success⟩,fun q mem => (allowed q mem).1,j,n,ret,typed,path,trace⟩

theorem Shot.control (left : Shot x a) (right : Shot y b)
    (key : x.sk = y.sk) (msg : x.m = y.m) (idx : x.i = y.i)
    (ne : p ≠ z) (same : ∀ q, Away p q → x.h q = y.h q) :
    Vectors.SameControl a b := by
  obtain ⟨_,l⟩ := left.trace
  obtain ⟨_,r⟩ := right.trace
  obtain ⟨_,_,out⟩ := left.success
  rw [left.hash,right.hash] at same
  exact Vectors.controlAway left.real right.real l r out left.hash right.hash
    key msg idx (left.place.trans right.place.symm) ne same

theorem firstShotControl {h g : Hash} {sk : SecretKey} {pair : Node × Node}
    {d : BitVec 256} (m : Message) (same : ∀ q, Away p q → h q = g q)
    (top : evalWithAnswerFn h (root scanFull sk) = some pair)
    (hit : pick (mark pair) d = some z) (ne : p ≠ z) :
    ∃ x y : Paid, FirstTrial x sk m h pair d z ∧ FirstTrial y sk m g pair d z ∧
      ((∃ a : Reading z, Shot x a) ↔ ∃ b : Reading z, Shot y b) ∧
      ∀ a b : Reading z, Shot x a → Shot y b → Vectors.SameControl a b := by
  obtain ⟨x,y,l,r,agree,eq⟩ := pairedFirst m same top hit ne
  refine ⟨x,y,l,r,(shot_iff l.place).symm.trans (eq.trans (shot_iff r.place)),?_⟩
  intro a b left right
  exact left.control right (l.key.trans r.key.symm) (l.msg.trans r.msg.symm)
    (l.idx.trans r.idx.symm) ne agree

#print axioms Shot.success
#print axioms shot_iff
#print axioms Shot.trace
#print axioms Shot.control
#print axioms firstShotControl
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count

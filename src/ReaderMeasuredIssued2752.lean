import ReaderConcretePopulation2752
import ReaderMeasureLawBridge2752
import ReaderMeasureFocusedOwner2752
import ReaderFocusedFoot2752
import Uniform2752ReaderTags

/-! The common discarded proportion of the measured and installed reader
populations. See ReaderMeasuredIssued2752. -/

namespace Uniform2752.Reader.PaidCylinder

open ShrincsGolf
open Alias29.Shortage (Ans)
open Alias29.U2752 (legacy2752)
open Alias29.U2752.SignerLog.Scan.TargetStages.Isolated (focusedEntry)
open _root_.Alias29.U2754.Images.Bank renaming book → bankBook
open Uniform2752.Digest (Place)
open Uniform2752.Reuse.Mask
open Uniform2752.Reuse.Mask.LogRows
open Uniform2752.Reader.Prep.Measure
open Uniform2752.Reader.FocusedOwner (E focus)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
attribute [local irreducible] layoutDeep

/-- Erased reads of a live focused owner already have zero value in the
full row, on tables where its upper rows are clear. -/
def paidReadAgreement {D : Finset Query} (hb : bankBook ⊆ D)
    (input : ShrincsGolf.Input legacy2752.sizes .sign) : Prop :=
  ∀ (x : D → Ans) (p : Place), clearAt hb (paidBase hb input) p x →
    let v : Owner.Row D p := fun j => x ((layoutDeep D).leaf.block p j)
    let h := Owner.extend p (focus E p v)
    let s := focusedEntry input p (ownerCarry hb (paidBase hb input) p x)
    ∀ i, Owner.Live Owner.zeroExit h s i →
      ∀ q ∈ Owner.reads h s i, ¬ E p q → Owner.extend p v q = 0

theorem failure_normalized_paidBase_of_readAgreement {D : Finset Query} (hb : bankBook ⊆ D)
    (input : ShrincsGolf.Input legacy2752.sizes .sign) (readsAgree : paidReadAgreement hb input) :
    failure hb (Owner.normalized Owner.zeroExit (focusedEntry input) (paidBase hb input)) =
      failure hb (paidBase hb input) := by
  funext k
  rcases k with ⟨raw, sk, x⟩
  simp only [at_key]
  let C := paidBase hb input
  let N := Owner.normalized Owner.zeroExit (focusedEntry input) C
  change decisions hb N x = decisions hb C x
  have leaf : (decisions hb N x).leaf = (decisions hb C x).leaf := by
    ext p
    simp only [decisions, mem_leafField]
    let v : Owner.Row D p := fun j => x ((layoutDeep D).leaf.block p j)
    let h := Owner.extend p (focus E p v)
    let g := Owner.extend p v
    let s := focusedEntry input p (ownerCarry hb C p x)
    change (clearAt hb C p x ∧ ¬ (p = p ∧ Owner.first Owner.zeroExit g s)) ↔
      (clearAt hb C p x ∧ ¬ (p = p ∧ Owner.first Owner.zeroExit h s))
    apply and_congr_right
    intro clear
    have retained : Owner.Retained Owner.zeroExit h g s := by
      intro i live q read
      change Owner.extend p (Owner.focus E p v) q = Owner.extend p v q
      rw [Owner.focused]
      by_cases inFocus : E p q
      · rw [if_pos inFocus]
      · rw [if_neg inFocus]
        exact (readsAgree x p clear i live q read inFocus).symm
    have exit := Owner.first_retained Owner.zeroExit retained
    exact not_congr (and_congr Iff.rfl exit.symm)
  exact congrArg
    (fun l => Failures.mk l (decisions hb C x).branch (decisions hb C x).suffix
      (decisions hb C x).top) leaf

#print axioms failure_normalized_paidBase_of_readAgreement

end
end Uniform2752.Reader.PaidCylinder

namespace Uniform2752.Reader.Prep.Measure.Factory

open ShrincsGolf
open Alias29.U2752 (legacy2752)
open Alias29.U2752.SignerLog.Scan.TargetStages.Isolated (focusedEntry)
open Uniform2752.Reader.PaidCylinder (paidBase)
open Uniform2752.Reader.FocusedFoot (focusedFoot focused_replace)
open Uniform2752.Reader.FocusedOwner (E)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

theorem paidRows_of_noSend {D : Finset Query} {coin : Draw} {V : Type}
    (f : Factory D coin V) (input : ShrincsGolf.Input legacy2752.sizes .sign) (n : ℕ)
    (keeps :
      let p : Policy D := ⟨f.policy.hb, paidBase f.policy.hb input, Owner.zeroExit,
        focusedEntry input, fun _ => False⟩
      ∀ (b : f.direct.pad.book.space.Leaf n) (d : ↥D),
        focusedFoot p E b.1.1.2.2 d → (f.placement.routes.link b.1).send (.inl d) = none) :
    LocalRows f.policy.hb (paidBase f.policy.hb input) coin (fullTree D coin)
      f.direct.pad.book n f.placement.routes.copies := by
  let p : Policy D := ⟨f.policy.hb, paidBase f.policy.hb input, Owner.zeroExit,
    focusedEntry input, fun _ => False⟩
  intro b
  exact focused_replace p E b.1.1.2.2 ((f.placement.routes.projection n).key b).2.2
    (fun d hd => (f.placement.routes.untouched n b d (keeps b d hd)).symm)

#print axioms paidRows_of_noSend

end
end Uniform2752.Reader.Prep.Measure.Factory

namespace Uniform2752.Reader.ConcretePopulation.ConcretePopulationSpec

open ShrincsGolf
open _root_.Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.SignerLog renaming sub → signSub
open _root_.Uniform2752.Reader.Prep (Draw)
open _root_.Uniform2752.Reader.Prep.Measure (Factory LocalRows active discarded fullTree prepared projected tags)
open _root_.Uniform2752.Reader.ForwardLeaves (forwardLeaves)
open _root_.Uniform2752.Reuse.Mask.LogRows (Calls failure)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (usable)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 35000

variable {a : Adversary signSub.sizes} {Q : ℕ}
    {input : ShrincsGolf.Input legacy2752.sizes .sign}
    {sel : (forwardLeaves (domain a Q) (bank a Q) (C a Q input)).2.2.LiveLeaf
      (fun k => usable (F a Q input k)) → Draw}
    {panels : (tg a Q input sel).T.B → PhysicalTag signSub.sizes Empty}

private theorem placedIssuedDiscarded_of_failure (S : ConcretePopulationSpec a Q input sel panels)
    {coin : Draw} {V : Type} (f : Factory (domain a Q) coin V) (n : ℕ)
    (A : Calls (domain a Q)) (hF : failure f.policy.hb A = F a Q input)
    (rows : LocalRows f.policy.hb A coin (fullTree (domain a Q) coin)
      f.direct.pad.book n f.placement.routes.copies)
    (choose : (projected coin (fullTree (domain a Q) coin) f.direct.pad.book n
        f.placement.routes.copies).LiveLeaf
      (fun k => usable (failure f.policy.hb A k)) → Draw) :
    let B := f.direct.pad.book
    let on := active f.policy.hb A coin (fullTree (domain a Q) coin) B n
    (Fintype.card {ω // ¬ on ω} : ℚ) * Fintype.card (S.P.space (Q - 6)) =
      (Fintype.card {ω : S.P.space (Q - 6) // ¬ S.B.usable ω} : ℚ) * Fintype.card (B.space.Rows n) := by
  let B := f.direct.pad.book
  let tree := fullTree (domain a Q) coin
  let on := active f.policy.hb A coin tree B n
  let Tm := tags f.policy.hb A coin tree B n f.placement.routes.copies choose
  have measured := prepared f.policy.hb A coin tree B n f.placement.routes.copies choose
  have eq : lostMass (failure f.policy.hb A) Tm =
      lostMass (F a Q input) (tg a Q input sel).T :=
    (congrArg (fun F₀ => lostMass F₀ Tm) hF).trans
      (lostMass_eq_of_rep (F a Q input) Tm (tg a Q input sel).T
        measured.1 (tg a Q input sel).rep_tags)
  have count :
      (Fintype.card {ω // ¬ on ω} : ℚ) =
        lostMass (failure f.policy.hb A) Tm * Fintype.card (B.space.Rows n) :=
    discarded f.policy.hb A coin tree B n f.placement.routes.copies choose rows
  change (Fintype.card {ω // ¬ on ω} : ℚ) * Fintype.card (S.P.space (Q - 6)) =
    (Fintype.card {ω : S.P.space (Q - 6) // ¬ S.B.usable ω} : ℚ) * Fintype.card (B.space.Rows n)
  rw [count, S.count, eq] <;> ring

theorem measuredIssuedDiscarded_of_failure (S : ConcretePopulationSpec a Q input sel panels)
    {coin : Draw} {V : Type} (f : Factory (domain a Q) coin V) (n : ℕ)
    (hF : failure f.policy.hb f.policy.norm = F a Q input)
    (choose : (projected coin (fullTree (domain a Q) coin) f.direct.pad.book n
        f.placement.routes.copies).LiveLeaf
      (fun k => usable (failure f.policy.hb f.policy.norm k)) → Draw) :
    let B := f.direct.pad.book
    let on := active f.policy.hb f.policy.norm coin (fullTree (domain a Q) coin) B n
    (Fintype.card {ω // ¬ on ω} : ℚ) * Fintype.card (S.P.space (Q - 6)) =
      (Fintype.card {ω : S.P.space (Q - 6) // ¬ S.B.usable ω} : ℚ) * Fintype.card (B.space.Rows n) :=
  placedIssuedDiscarded_of_failure S f n f.policy.norm hF (f.rows n) choose

theorem measuredIssuedDiscarded (S : ConcretePopulationSpec a Q input sel panels)
    {coin : Draw} {V : Type} (f : Factory (domain a Q) coin V) (n : ℕ)
    (same : f.policy.norm = C a Q input)
    (choose : (projected coin (fullTree (domain a Q) coin) f.direct.pad.book n
        f.placement.routes.copies).LiveLeaf
      (fun k => usable (failure f.policy.hb f.policy.norm k)) → Draw) :
    let B := f.direct.pad.book
    let on := active f.policy.hb f.policy.norm coin (fullTree (domain a Q) coin) B n
    (Fintype.card {ω // ¬ on ω} : ℚ) * Fintype.card (S.P.space (Q - 6)) =
      (Fintype.card {ω : S.P.space (Q - 6) // ¬ S.B.usable ω} : ℚ) * Fintype.card (B.space.Rows n) := by
  exact measuredIssuedDiscarded_of_failure S f n (by rw [same] <;> rfl) choose

theorem measuredPaidIssuedDiscarded (S : ConcretePopulationSpec a Q input sel panels)
    {coin : Draw} {V : Type} (f : Factory (domain a Q) coin V) (n : ℕ)
    (rows : LocalRows f.policy.hb (C a Q input) coin (fullTree (domain a Q) coin)
      f.direct.pad.book n f.placement.routes.copies)
    (choose : (projected coin (fullTree (domain a Q) coin) f.direct.pad.book n
        f.placement.routes.copies).LiveLeaf
      (fun k => usable (failure f.policy.hb (C a Q input) k)) → Draw) :
    let B := f.direct.pad.book
    let on := active f.policy.hb (C a Q input) coin (fullTree (domain a Q) coin) B n
    (Fintype.card {ω // ¬ on ω} : ℚ) * Fintype.card (S.P.space (Q - 6)) =
      (Fintype.card {ω : S.P.space (Q - 6) // ¬ S.B.usable ω} : ℚ) * Fintype.card (B.space.Rows n) :=
  placedIssuedDiscarded_of_failure S f n (C a Q input) rfl rows choose

#print axioms measuredIssuedDiscarded
#print axioms measuredPaidIssuedDiscarded

end
end Uniform2752.Reader.ConcretePopulation.ConcretePopulationSpec

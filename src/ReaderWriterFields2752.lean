import ReaderCommonOperands2752
import ReaderWriterOutput2752
import SignLogSelectedWitness2752

/-! Local literal implications at the actual endpoints. See ReaderActiveWriter2752. -/
namespace Short2755.Primary.RootGame.Alias29.Event
open _root_.Short2755.Primary.RootGame.Alias29
open _root_.Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Alias29.Digest (Ticket)
open _root_.Alias29.U2752.Wire (Sig2752)
open _root_.Alias29.U2752.Verifier.Reference.Binding (Common)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease (Fields)
set_option autoImplicit false
variable {H : Type} {k : Fin 3} {a : H → Ticket} {τ : Ticket} {p : Fin 4}

structure Literals (S : Steps k a τ) (w v : Sig2752 p) : Prop where
  opposite : Common w v
  upper : ∀ i : Fin 131, 46 ≤ i.val → (w.marks i).val = (v.marks i).val
  lastTip : w.lastTip.val = v.lastTip.val
  nonce : ∀ i, (w.leafNonce i).val = (v.leafNonce i).val
  mate : ∀ i : Fin 131, i.val < 46 →
    S.Id i.val (Sibling (path k τ) i.val) (cutDeg τ i.val) →
      (w.marks i).val = (v.marks i).val
  guard : S.Id 45 ((path k τ).site 46) (S.At 45) → w.guard.val = v.guard.val
  ring : S.Id 1 ((path k τ).site 2) (S.At 1) → w.ringNonce.val = v.ringNonce.val

theorem Literals.fields {S : Steps k a τ} {w v : Sig2752 p} (f : Literals S w v)
    (salt : w.salt.val = v.salt.val) (ends : Ends S) : Fields w v :=
  f.opposite.fields salt (f.guard (ends.2 45 le_rfl))
    (fun i hi => f.mate i hi (ends.1 i.val (by omega))) f.upper f.lastTip f.nonce
    (f.ring (ends.2 1 (by decide)))

#print axioms Literals.fields
end Short2755.Primary.RootGame.Alias29.Event

import Uniform2752NoncePrefixIssued

/-! A common result at every reached key in a tag. See ReaderSharedCatalog2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (Trial size programs)
open Channel Channel.Live Uniform2752.Reader.PM
open Short2755.Primary.RootGame.FitsCert (P)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External (config)
open Short2755.Primary.RootGame.Alias29.External.Projection (opening)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2754.Images
open _root_.Alias29.U2752 (legacy2752)
open ReaderService (TicketRow)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] Bank.book

namespace SignedRow
variable {J Z B R : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} [Fintype R] {D : Finset Query}
    [MemberTab (Member F T a D R) D]
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (d : DirectData (Member F T a D R)) (f : OwnerInputs (Member F T a D R))
    (hb : Bank.book ⊆ D) (Q : ℕ) (tag : Member F T a D R → B)

local notation "baseData" => orderedData d (offerInputs input f)
local notation "srcAt" => issuedSource baseData hb Q

def SharedKeyBytes : Prop :=
  ∀ (t u : Member F T a D R), tag t = tag u →
    ∀ (w v : Trial Empty) m n z y, (srcAt t).Reached D w m z → (srcAt u).Reached D v n y →
      issuedKey w m z = issuedKey v n y → z = y

def TaggedIssue (b : B) (q : TicketRow.Key) : Prop :=
  ∃ (t : Member F T a D R) (w : Trial Empty) m z,
    tag t = b ∧ (srcAt t).Reached D w m z ∧ issuedKey w m z = q

def sharedCatalog (b : B) : TicketRow.Table := fun q =>
  if hit : TaggedIssue input d f hb Q tag b q then
    (srcAt hit.choose).reachedTableBy D ReturnChoice.Source.paidReceipt q
  else none

def sharedData (A : B → P → Prop) : DirectData (Member F T a D R) :=
  { baseData with
    catalog := fun t => sharedCatalog input d f hb Q tag (tag t)
    accepted := fun t => A (tag t) }

theorem shared_source (A : B → P → Prop) (t : Member F T a D R) :
    issuedSource (sharedData input d f hb Q tag A) hb Q t = srcAt t := rfl

theorem shared_rows (A : B → P → Prop) (t : Member F T a D R) :
    (directRows (sharedData input d f hb Q tag A) hb t).signing.rows =
      sharedCatalog input d f hb Q tag (tag t) := rfl

theorem shared_accepted (A : B → P → Prop) (t : Member F T a D R) :
    (directRows (sharedData input d f hb Q tag A) hb t).signing.accepted = A (tag t) := rfl

theorem shared_pack (compare : SharedKeyBytes input d f hb Q tag)
    (t : Member F T a D R) {w : Trial Empty} {m : Message} {z : Signature size}
    (reach : (srcAt t).Reached D w m z) :
    let q := issuedKey w m z
    (sharedCatalog input d f hb Q tag (tag t) q).bind (fun row => row.pack q) = some z := by
  let q := issuedKey w m z
  change (sharedCatalog input d f hb Q tag (tag t) q).bind (fun row => row.pack q) = some z
  have hit : TaggedIssue input d f hb Q tag (tag t) q := ⟨t,w,m,z,rfl,reach,rfl⟩
  unfold sharedCatalog
  rw [dif_pos hit]
  obtain ⟨v,n,y,sameTag,other,sameKey⟩ := hit.choose_spec
  have same := compare t hit.choose sameTag.symm w v m n z y reach other sameKey.symm
  have start : ReachedStart d (offerInputs input f) hb Q hit.choose :=
    reachedStart_offer input d f hb Q hit.choose
  have pack := (orderedCatalog d (offerInputs input f) hb Q hit.choose start other).pack
  change (((srcAt hit.choose).reachedTableBy D ReturnChoice.Source.paidReceipt
    (issuedKey v n y)).bind (fun row => row.pack (issuedKey v n y))) = some y at pack
  rw [sameKey] at pack
  rw [same]
  exact pack

theorem shared_pack_at (A : B → P → Prop) (compare : SharedKeyBytes input d f hb Q tag)
    (t : Member F T a D R) {w : Trial Empty} {m : Message} {z : Signature size}
    (reach : (issuedSource (sharedData input d f hb Q tag A) hb Q t).Reached D w m z) :
    let q := issuedKey w m z
    ((directRows (sharedData input d f hb Q tag A) hb t).signing.rows q).bind
      (fun row => row.pack q) = some z :=
  shared_pack input d f hb Q tag compare t reach

#print axioms shared_source
#print axioms shared_rows
#print axioms shared_accepted
#print axioms shared_pack
#print axioms shared_pack_at
end SignedRow

namespace Signing
/-- A signing reply compares only the packed row at the reached opening. -/
theorem reply_eq_at_opening {V U : Type} {r s : Signing} {d : Menu V} {e : Menu U}
    {h g : Hash} {m : Message} (off : r.selector = none) (off' : s.selector = none)
    (same : opening (config r.game) (starts r.salt) (r.digest d h) m =
      opening (config s.game) (starts s.salt) (s.digest e g) m)
    (pack : ∀ q, opening (config r.game) (starts r.salt) (r.digest d h) m = some q →
      (r.rows q).bind (fun row => row.pack q) = (s.rows q).bind (fun row => row.pack q)) :
    r.reply d h m = s.reply e g m := by
  simp only [reply, off, off', issue, ← same]
  cases hit : opening (config r.game) (starts r.salt) (r.digest d h) m with
  | none => rfl
  | some q => exact pack q hit

theorem reply_eq_of_opening {V U : Type} {r s : Signing} {d : Menu V} {e : Menu U}
    {h g : Hash} {m : Message} (off : r.selector = none) (off' : s.selector = none)
    (rows : r.rows = s.rows)
    (same : opening (config r.game) (starts r.salt) (r.digest d h) m =
      opening (config s.game) (starts s.salt) (s.digest e g) m) :
    r.reply d h m = s.reply e g m := by
  simp only [reply, off, off', issue, rows, same]

#print axioms reply_eq_of_opening
#print axioms reply_eq_at_opening
end Signing
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed

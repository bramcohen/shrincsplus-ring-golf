import ReaderMeasureFamilies2752

/-! Build the Direct book before any secret-dependent completion.
ReaderMeasureSpace2752, The physical producer. -/
namespace Uniform2752.Reader.Prep.Measure
open ShrincsGolf Alias29.Shortage Alias29.U2754.Images
open Alias29.U2752.SignerLog (sub)
open Uniform2754.Compiler (Raw)
open Uniform2754.Compiler.Tape.ReaderService (SitePlan Lookup)
open Short2755.Primary.RootGame.Alias29.External.Projection (DigTab)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 29000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 550
attribute [local irreducible] Bank.book unpackCoefficients

structure ServiceRecord (D : Finset Query) (V : Type) where
  visits : Visits V
  sites : SitePlan sub.sizes
  options : DigTab
  opening : Message → Lookup
  tree : Raw sub.sizes Bool
  rebase : Equiv.Perm (↥D)
  ordinary : Column → (D → Ans) → D → Ans

structure Factory (D : Finset Query) (coin : Draw) (V : Type) where
  policy : Policy D
  service : Snapshot D coin → ServiceRecord D V

namespace Factory
variable {D : Finset Query} {coin : Draw} {V : Type} (f : Factory D coin V)

def takeRecord (i : (base D coin).I) := f.policy.snapshot (coin := coin) i

def directWith (record : (base D coin).I → Snapshot D coin) : Direct D coin (↥D) V where
  data i := (record i).data f.policy.hb (f.service (record i)).visits
  plan i := (f.service (record i)).sites
  options i := (f.service (record i)).options
  opening i := (f.service (record i)).opening
  tree i := (f.service (record i)).tree
  genuine i j z := (record i).installed f.policy.hb (secret j)
    ((f.service (record i)).ordinary j z)

def direct : Direct D coin (↥D) V := f.directWith f.takeRecord

def address (u : Snapshot D coin) : Equiv.Perm (↥D) :=
  (u.moved f.policy.hb).trans (f.service u).rebase

def domain (u : Snapshot D coin) (j : Column) : Finset Query :=
  let r := f.service u
  (u.data f.policy.hb r.visits).free r.sites r.options r.opening (secret j)

theorem cells (i : f.direct.Index) :
    f.direct.book.space.cells i = f.domain (f.takeRecord i.1) i.2.1 := rfl

theorem raw (i : f.direct.Index) :
    gather (fun a => (f.direct.book.atIndex i).genuine
      (request (Alias29.Images.Tree.seed128 (secret i.2.1)) a)) = i.1.1.1 :=
  (f.takeRecord i.1).gather_at f.policy.hb (secret i.2.1)
    ((f.service (f.takeRecord i.1)).ordinary i.2.1 i.2.2)

#print axioms cells
#print axioms raw
end Factory
end
end Uniform2752.Reader.Prep.Measure

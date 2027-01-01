import Uniform2752NonceExaminedSource
import Uniform2752NonceSnapshotLabels

/-! The owner coordinates use Grant directly. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open _root_.Alias29.Contest (extend footprint)
open _root_.Alias29.U2752.SignerLog (sub)
open Uniform2752.Reader.Program (queryList)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
open Uniform2752.Reader.PM
open _root_.Alias29.Contest (machinePrograms)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.SignerLog.CapIssue (packetKey)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.Images.Pk (root merge repeatQ repeats)
open _root_.Alias29.U2754.Images
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)


open Physical (Slot packed position_inj)
open Uniform2754.Calls.Wire (widen)
open Short2755.Primary.RootGame.Alias29.Event (Grant)

def grantHide (k : P → Fin 3) (A : ℕ → ℕ) (g : Hash) : Supplier.Hide :=
  fun es x => ¬ ∃ p, x.p = widen (packed p) ∧ ∃ i : Fin 2049, i.val = x.site ∧
    ∃ n, Grant (k p) (fun t : ↥(tickets point2752 g es p) => t.val) A n x.row i x.degree

theorem grantHideAt {k : P → Fin 3} {A : ℕ → ℕ} {g : Hash}
    {es : History size} {x : Slot} {p : P} (pos : x.p = widen (packed p))
    {i : Fin 2049} (site : i.val = x.site) :
    grantHide k A g es x ↔ ¬ ∃ n,
      Grant (k p) (fun t : ↥(tickets point2752 g es p) => t.val) A n x.row i x.degree := by
  constructor
  · exact fun no yes => no ⟨p,pos,i,site,yes⟩
  · rintro no ⟨q,hq,j,hj,yes⟩
    have eq : q = p := position_inj (hq.symm.trans pos)
    have si : j = i := Fin.ext (hj.trans site.symm)
    subst q
    subst j
    exact no yes

theorem grantHideEq (k : P → Fin 3) (A : ℕ → ℕ) {g h : Hash}
    (same : ∀ r m, g (msg r m) = h (msg r m)) : grantHide k A g = grantHide k A h := by
  funext es x
  have sets : tickets point2752 g es = tickets point2752 h es := by
    funext p
    apply Set.ext
    intro t
    simp only [tickets,Set.mem_setOf_eq,Issued.SplitSalt.ask]
    apply exists_congr
    intro m
    apply exists_congr
    intro sig
    rw [same (Signer.IssueWire.wire.salt sig) m]
  unfold grantHide
  rw [sets]

#print axioms grantHideAt
#print axioms grantHideEq

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed

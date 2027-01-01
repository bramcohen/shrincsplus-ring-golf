import ReaderPhysicalVector2752
import Uniform2752NonceAwayVector

/-! Identify both observed projections by live rank and pointer equality. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000


open ShrincsGolf _root_.Alias29.U2754.Images
open Uniform2752.Reader.PM
open Uniform2754.Calls.Wire (Ring)
open Short2755.Primary.RootGame.FitsCert (P)
attribute [local irreducible] Bank.book
open Uniform2754.Calls.Wire (Label widen unary half)
open Physical (packed owners owner_cases)
open MenuRisk (Width)

open _root_.Alias29.U2752.Signer.MenuChain (Triple unpack absorb)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (Fill)
open _root_.Alias29.Images.FieldTree (or57')


open Physical (Slot)
namespace Vectors
variable {p : P} {L M : Vectors} {a b : Reading p}

theorem projectedLabel (ha : L.matchesAt p a) (o : Owner p) (t : Fin 6)
    (i : Rank p t) (mem : a.2.2.present o t i) (d : Fin 8) :
    (a.2.2.readFill o t i).label a.2.1 (7-d.val) = wireLabel (L p o t d i) := by
  have e := congrArg (fun f : Width.Labels (width p) Alphabet => f o t d i) ha.2
  refine Eq.trans ?_ (congrArg wireLabel e)
  exact atRankValue (H := fun u => a.2.1 (ringQuery u))
    (v := fun j => a.2.1 (ringQuery (packets p (physicalZeros a.1 a.2.1 p) j)))
    (fun _ => rfl) (fun _ => rfl)
    (a.2.2.readRank ha.1.1 ha.1.2.1 (a.2.2.realOperands ha.1) o t i mem) d

def SameControl (a b : Reading p) : Prop :=
  (∀ o t i, a.2.2.present o t i ↔ b.2.2.present o t i) ∧
  ∀ o t, a.2.2.pick o t = b.2.2.pick o t

theorem projectedPair (ha : L.matchesAt p a) (hb : M.matchesAt p b)
    (ctrl : SameControl a b)
    (each : ∀ o t i, a.2.2.present o t i → ∀ d, L p o t d i = M p o t d i)
    (s : Slot) :
    (a.2.2.block True a.2.2.pick).observe a.2.1 s =
    (b.2.2.block True b.2.2.pick).observe b.2.1 s := by
  let u := a.2.2.block True a.2.2.pick
  let v := b.2.2.block True b.2.2.pick
  change u.observe a.2.1 s = v.observe b.2.1 s
  unfold Block.observe
  cases Block.decode p s with
  | none => rfl
  | some c =>
    let o := c.owner
    let t := c.sector
    let d := c.step
    have live : u.live o t = v.live o t := by
      ext i
      simp only [u,v,Snapshot.block,Finset.mem_filter,ctrl.1 o t i]
    have label (i : Rank p t) (hi : i ∈ u.live o t) :
        (u.fill o t i).label a.2.1 (7-d.val) = (v.fill o t i).label b.2.1 (7-d.val) := by
      have mem : a.2.2.present o t i := (Finset.mem_filter.mp hi).2
      exact (projectedLabel ha o t i mem d).trans ((congrArg wireLabel (each o t i mem d)).trans
        (projectedLabel hb o t i ((ctrl.1 o t i).mp mem) d).symm)
    apply Prod.ext
    · change u.values a.2.1 o t d = v.values b.2.1 o t d
      unfold Block.values
      rw [← live]
      exact List.map_congr_left fun i hi => label i (Finset.mem_toList.mp hi)
    · change u.selected a.2.1 o t d = v.selected b.2.1 o t d
      obtain ⟨i,e,mem,_⟩ := a.2.2.selectedRank ha.1 o t
      have ue : u.chosen o t = some i := e
      have ve : v.chosen o t = some i := (ctrl.2 o t).symm.trans e
      have hi : i ∈ u.live o t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem⟩
      simp [Block.selected,ue,ve,← live,hi,label i hi]

#print axioms projectedLabel
#print axioms projectedPair
end Vectors


end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count

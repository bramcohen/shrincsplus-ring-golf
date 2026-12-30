import Uniform2752NonceIndexValues
import Uniform2752NonceMachineFill

/-! Recover ordered cache values directly from quarter operands and half links. See NonceCount2752.md. -/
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

variable {p : P}

structure QuarterAt (zeros : Zeros p) (j : Nonces p) (f : Fill) : Prop where
  site : AtSite f p 1 (siteIndex p j.1)
  nonce : f.nonce = j.2.val
  small : f.right.hi.toNat < 2
  left : projectTriple f.left = (zeros j.1).1
  right : projectTriple f.right = (zeros j.1).2

def AtRank (q : Hash) (zeros : Zeros p) (o : Owner p) (t : Fin 6)
    (i : Rank p t) (f : Fill) : Prop :=
  if h : t.val < 2 then
    AtSite f p 0 (halfSite (hs o t h)) ∧ f.nonce = 0 ∧
      ∃ child : Bool → Fill, (∀ b, QuarterAt zeros (branchCell o h i b) (child b)) ∧
        f.left = (child false).node q 0 ∧ f.right = (child true).node q 0
  else QuarterAt zeros (cell o (Nat.le_of_not_lt h) i) f

variable {q : Hash} {H : Ring → Word} {v : Tuple p} {zeros : Zeros p}
    (table : ∀ u, q (ringQuery u) = H u) (actual : ∀ j, v j = H (packets p zeros j))
include table actual

theorem startAt {j : Nonces p} {f : Fill} (atJ : QuarterAt zeros j f) :
    q (f.input q 7) = v j := by
  rw [actual j,quarterAnswer table atJ.site j.2 atJ.nonce atJ.small,atJ.left,atJ.right]
  rfl

theorem atRankValue {o : Owner p} {t : Fin 6} {i : Rank p t} {f : Fill}
    (atI : AtRank q zeros o t i f) (d : Fin 8) :
    f.label q (7-d.val) = wireLabel (labels p H v o t d i) := by
  unfold AtRank at atI
  split at atI
  · rename_i h
    obtain ⟨site,nonce,child,each,left,right⟩ := atI
    have tip (b : Bool) : (child b).label q 0 = wireLabel (endValue o H v h i b) :=
      throughFill q H (child b) p 1 (siteIndex p (branchSite o h b))
        (machineAligned table (each b).site) _ (startAt table actual (each b)) 7 le_rfl
    apply halfReplay q H f v o i h (machineAligned table site) _ d
    rw [halfAnswer table site nonce (child false) (child true) left right,tip,tip]
    rfl
  · rename_i h
    exact quarterReplay q H f v o i (Nat.le_of_not_lt h) (machineAligned table atI.site)
      (startAt table actual atI) d

theorem atRankList (o : Owner p) (t : Fin 6) (d : Fin 8)
    (live : Finset (Rank p t)) (fill : Rank p t → Fill)
    (sites : ∀ i ∈ live, AtRank q zeros o t i (fill i)) :
    ∃ index : Fin (fillValues live fill q d).length ↪ Rank p t,
      ∀ i, (fillValues live fill q d).get i = wireLabel (labels p H v o t d (index i)) :=
  indexDecoded live fill q d _ (fun i hi => atRankValue table actual (sites i hi) d)

#print axioms startAt
#print axioms atRankValue
#print axioms atRankList

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count

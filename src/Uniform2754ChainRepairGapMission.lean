import Uniform2754ChainRepairGapRelabel
import Uniform2754ChainRepairGapValues
import Uniform2754ChainRepairGapBox
import Uniform2754ChainRepairGapRegional
import Uniform2754ChainRepairGapFixed
import Uniform2754ChainRepairGapRoster
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
open Paired Paired.Forest Paths
variable {j b : ℕ} {i : Fin 63} {z : Core k}

theorem targetVisible (j b : ℕ) (z : Core k) (v : Vector11) :
    Exposed k (j+1) (targetCore j b z v) := by
  intro a h n x u hx
  refine ⟨⟨?_,?_⟩,?_⟩
  · refine Eq.trans ?_ hx.1.1
    exact Fin.ext (congrArg (fun q : Fin 64 => q.val%Event.width k) (Wide.owner x a u))
  · intro t e
    exact (Wide.before x a u (by omega : t.val<a) (by omega)).trans (hx.1.2 t e)
  change pin b v (splitRanks (Wide.replace x a u).2).1
  rw [Wide.ranks]
  exact hx.2

theorem ownerVisible (A : Finset (Core k)) (V : Vector11 → Prop) (h : Exposed k j (onCore k A)) :
    Exposed k j (ownerCore k A V) := by
  intro a p n x u hx
  refine ⟨h a p n x u hx.1,?_⟩
  change V (splitRanks (Wide.replace x a u).2).1
  rw [Wide.ranks]
  exact hx.2

theorem targetFrame (hj : j<44) {v : Vector11} (p : targetCore j b z v x) :
    firstFrame k x j=siblingFrame (routeOf k z) j := by
  have q := samePrefix z x hj p.1.1 p.1.2
  unfold firstFrame siblingFrame Sibling
  rw [q.1 j (by omega),q.2 j (by omega)]

theorem targetLoose {d : ℕ} (hd : b ≤ d) (v : Vector11) :
    loose d (targetCore j b z v) := by
  intro x y a e h
  have c : (draw k x).1=(draw k y).1 := congrArg (fun u => (draw k (u,x.2)).1) a
  refine ⟨by rw [←c];exact h.1,?_⟩
  intro t l
  exact (e t (by omega)).symm.trans (h.2 t l)

theorem ownerLoose {d : ℕ} (hd : b ≤ d) (A : Finset (Core k)) (v : Vector11) :
    loose d (ownerCore k A (pin b v)) := by
  intro x y a e h
  exact ⟨looseCore A d x y a e h.1,fun t l => (e t (by omega)).symm.trans (h.2 t l)⟩

variable {A : Fin n → Finset (Core k)} {M : Fin n → ℚ} {g : Fin n → Status}
    {d : Fin n → ℤ} {inner : Fin n}

def singleRoster (_p : Packet k A (routeOf k z) j M g d inner) (hj : j<26)
    (w : WindowPlan j i) (hw : w.depth ≤ 11) (b : ℕ) (s : Ranks (Fin n)) : Roster n k j i Unit where
  H := univ
  node _ := {
    Q := targetCore j b z s.2
    A := fun a => ownerCore k (A a) (ownerRank b s a)
    visible := targetVisible j b z s.2 
    vis := fun a => ownerVisible _ _ (visibleCore (_p.stage a).closed (_p.stage a).ceiling (by omega))
    coherent := fun _ _ hx hy => (targetFrame (by omega) hx).trans (targetFrame (by omega) hy).symm }
  w := w
  early := hj
  depth := hw

#check @singleRoster
def singleRate (p : Packet k A (routeOf k z) j M g d inner) (hj : j<26)
    (w : WindowPlan j i) (hw : w.depth ≤ 11) (b : ℕ) (s : Ranks (Fin n)) : Tariff (singleRoster p hj w hw b s) where
  rate _ := packetPrice j g d
  pos _ _ _ := GapReceipt.tagPos ..
  src u := by
    let F := singleRoster p hj w hw b s
    have h : targetCore j b z s.2 (target F u) := (spec F u).2.2.choose_spec.1
    let v := (p.changeTarget (samePrefix z _ (by omega) h.1.1 h.1.2)).actual (by omega)
    exact viaRank v (entry F u).d (ownerRank b s) rfl (fun _ => le_rfl)
#print axioms singleRate
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut


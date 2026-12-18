import Uniform2754ChainRepairGapIncoming
import Uniform2754ChainRepairGapRoster
import Uniform2754ChainRepairGapObserve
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
variable {j : ℕ} {i : Fin 63}
abbrev Cell (k : Fin 3) (j : ℕ) := ↥(Set.range (obs k j))
def witnessCell (p : Cell k j) := p.property.choose

theorem witnessCellEq (p : Cell k j) : obs k j (witnessCell p)=p.val :=
  p.property.choose_spec

abbrev Class (n : ℕ) (k : Fin 3) (j : ℕ) := Cell k j × (Fin n → Mode j)
def family (_hn : 0<n) (hj : j<26) (p : Class n k j) : Stem n k j where
  Q x := obs k j x=p.1.val
  A a := track k (witnessCell p.1) j (p.2 a)
  visible := openObs (by omega) _
  vis a := trackOpen k _ j (by omega) _
  coherent _ _ hx hy := keepFrame (hx.trans hy.symm)

variable (k) (hn : 0<n) (hj : j<26) (w : WindowPlan j i) (hw : w.depth ≤ 11)
def coarse : Roster n k j i (Class n k j) where
  H := univ
  node := family hn hj
  w := w
  early := hj
  depth := hw

theorem coarseReach (x : Ticket) (b : Bucket n) (h : deepAt j k n b x) :
    let F := coarse k hn hj w hw
    ∃ a∈F.H,(F.node a).Q x ∧ history (F.node a).A b := by
    dsimp only [coarse]
    obtain ⟨M,u⟩ := completeCoverage k x b h
    let p : Cell k j := ⟨obs k j x,x,rfl⟩
    refine ⟨(p,M),?_,rfl,?_⟩
    · exact @Finset.mem_univ (Class n k j) _ (p,M)
    intro a
    change track k (witnessCell p) j (M a) (b a)
    rw [keepTrack (show obs k j (witnessCell p)=obs k j x from witnessCellEq p)]
    exact u a

def coarseRate : Tariff (coarse k hn hj w hw) where
  rate a := (classification k (witnessCell a.1) hn (by omega : j<44) a.2).rate
  pos _ _ := floorRate _
  src z := by
    let F := coarse k hn hj w hw
    let a := label F z
    have e : obs k j (target F z)=a.1.val := (spec F z).2.2.choose_spec.1
    refine via (classification k (target F z) hn (by omega : j<44) a.2) (entry F z).d ?_ ?_
    · change (fun m => track k (witnessCell a.1) j (a.2 m)) = _
      funext m
      exact keepTrack ((witnessCellEq a.1).trans e.symm) _
    exact fun _ => le_rfl
#print axioms coarseRate
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut


import Uniform2754OrdinaryHistoryProbeThin
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000



abbrev Routes (n : ℕ) := (Fin n → _root_.Alias29.Digest.Route) × _root_.Alias29.Digest.Route
abbrev Ends (n : ℕ) := (Fin n → Fin 255) × Fin 255
variable {n : ℕ}
def endAssign (x : Routes n) (z : Ends n) : Bare n :=
  (fun i => (x.1 i,z.1 i),(x.2,z.2))
def endPack (n : ℕ) : Bare n ≃ Routes n × Ends n where
  toFun a := ((fun i => (a.1 i).1,a.2.1),(fun i => (a.1 i).2,a.2.2))
  invFun x := endAssign x.1 x.2
  left_inv _ := rfl
  right_inv _ := rfl
def endBase (n : ℕ) : Ends n := (fun _ => 0,0)
def physical (x : Routes n) (z : Ends n) := fillBare (endAssign x z)
def skeleton (x : Routes n) := physical x (endBase n)

variable (k : Fin 3) (j : ℕ) (x : Routes n) (z : Ends n)
theorem physicalFirst :
    (∀ h,((physical x z).1 h).1=((skeleton x).1 h).1) ∧ (physical x z).2.1=(skeleton x).2.1 := by
  simp only [physical,skeleton,fillBare,growAll,grow,endAssign]
  simp

theorem pathInvariant :
    Event.tapes k (physical x z).1=Event.tapes k (skeleton x).1 ∧
    Event.path k (physical x z).2=Event.path k (skeleton x).2 :=
  ⟨sameHelperPaths k _ _ (physicalFirst x z).1,(sameRoute k (physicalFirst x z).2).1⟩

theorem rankInvariant (i : Fin 11) :
    rankFactor k j (physical x z) i = rankFactor k j (skeleton x) i := by
  unfold rankFactor blockPass atSlot localWin inherited eligible
  rw [(pathInvariant k x z).1,(pathInvariant k x z).2]

def firstSuccess :=
  Contacts.Joined (Event.tapes k (skeleton x).1) (45-j) (j+1) (Sibling (Event.path k (skeleton x).2) j)
def terminalPass :=
  Guard (Event.terminal k ∘ (physical x z).1) (Event.terminal k (physical x z).2)
def routeInside :=
  Masks.ind (firstSuccess k j x) * ∏ i,rankFactor k j (skeleton x) i
def routeFee :=
  routeInside k j x * avg (fun z => Masks.ind (terminalPass k x z))

theorem routeSplit :
    panelFee k j (physical x z) =
    routeInside k j x * Masks.ind (terminalPass k x z) := by
  rw [panelFee,fixedTest,(pathInvariant k x z).1,(pathInvariant k x z).2]
  simp_rw [rankInvariant]
  change Masks.ind (terminalPass k x z ∧ firstSuccess k j x) * _ = _
  unfold routeInside Masks.ind
  split_ifs <;> simp_all

theorem onlyRoutes (hj : j<44) (n : ℕ) :
    occurrenceCost (deepAt j) k n =
    Load.unitCap k * avg (fun y : Routes n => routeFee k j y) := by
  rw [thinPrice k j hj,avgCongr (endPack n),avgProd]
  apply congrArg (fun z => Load.unitCap k * z)
  apply congrArg avg
  funext y
  change (avg fun u => panelFee k j (physical y u)) = _
  simp_rw [routeSplit]
  rw [avgTimes,routeFee]

#print axioms onlyRoutes
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

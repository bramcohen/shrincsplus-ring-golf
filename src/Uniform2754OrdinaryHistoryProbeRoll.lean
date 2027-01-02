import Uniform2754OrdinaryHistoryProbeSwitch
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000




section
abbrev Thin := _root_.Alias29.Digest.Route × Fin 255
abbrev Bare (n : ℕ) := (Fin n → Thin) × Thin
variable {n : ℕ}
def thin (a : Ticket) : Thin := (a.1,(Paths.splitRanks a.2).2)
def grow (a : Thin) (u : Vector11) : Ticket :=
  (a.1,Paths.splitRanks.symm (u,a.2))
def stripAll (a : Roster n) : Bare n := (thin ∘ a.1,thin a.2)
def growAll (x : Bare n) (w : Panels n) : Roster n :=
  (fun h => grow (x.1 h) (fun i => (w i).1 h),grow x.2 (fun i => (w i).2))

def packedRoster (n : ℕ) : Roster n ≃ Bare n × Panels n where
  toFun a := (stripAll a,panelRead a)
  invFun x := growAll x.1 x.2
  left_inv a := by
    simp only [stripAll,growAll,panelRead,thin,grow,Function.comp_apply,
      Prod.mk.eta,Equiv.symm_apply_apply]
  right_inv x := by
    apply Prod.ext
    · simp only [growAll,stripAll,thin,grow,Function.comp_def,
        Equiv.apply_symm_apply,Prod.mk.eta]
    funext i
    simp only [panelRead,growAll,grow,Equiv.apply_symm_apply,Prod.mk.eta]

def zeroPanel (n : ℕ) : Panels n :=
  fun i => (fun _ => ⟨0,(Paths.limits i.val).1⟩,⟨0,(Paths.limits i.val).1⟩)
def fillBare (x : Bare n) := growAll x (zeroPanel n)
theorem changePanel (x : Bare n) (w : Panels n) :
    panelSet (fillBare x) w = growAll x w := by
  simp only [panelSet,fillBare,growAll,grow,reticket,Equiv.apply_symm_apply]

theorem thinPrice (k : Fin 3) (j : ℕ) (hj : j<44) (n : ℕ) :
    occurrenceCost (deepAt j) k n =
    Load.unitCap k * avg (fun x : Bare n => panelFee k j (fillBare x)) := by
  rw [occurrenceCost,avgTimes]
  apply congrArg (fun z => Load.unitCap k * z)
  have e := avgCongr (packedRoster n) (fun a => Masks.ind (deepAt j k n a.1 a.2))
  rw [avgProd (A:=Bucket n) (B:=Ticket),avgProd (A:=Bare n) (B:=Panels n)] at e
  apply e.trans
  apply congrArg avg
  funext x
  have h := allWords k j (fillBare x) hj
  simp_rw [changePanel] at h
  exact h
end

section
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
end

variable {n : ℕ} (k : Fin 3) (x : Routes n)
def guardMask (target : Fin 255) (h : Fin n) (u : Fin 255) : Panel.Mask :=
  fun d => Masks.supplies
    (Event.terminal k (grow (x.1 h,u) (fun i => ⟨0,(Paths.limits i.val).1⟩)))
    (Event.terminal k (grow (x.2,target) (fun i => ⟨0,(Paths.limits i.val).1⟩))) d

def lastRoll :=
  avg fun target => Panel.iterate (fun _ => False) n (guardMask k x target) (fun _ => False)

theorem endMask (w : Ends n) :
    terminalPass k x w ↔ Panel.finished (fun _ => False)
      (fun d => False ∨ ∃ h,guardMask k x w.2 h (w.1 h) d) := by
  rw [terminalPass,Masks.splitGuard]
  simp only [Panel.finished,not_false_eq_true,iff_true,false_or]
  rfl

theorem guardPrice : avg (fun z => Masks.ind (terminalPass k x z)) = lastRoll k x := by
  rw [avgProd,Paired.swapAvg,lastRoll]
  apply congrArg avg
  funext t
  rw [Panel.foldMasks]
  apply congrArg avg
  funext y
  rw [endMask]

def rollRate (j : ℕ) :=
  Masks.ind (firstSuccess k j x) * (∏ b,byMasks k j (skeleton x) b) * lastRoll k x

theorem panelTotal (j : ℕ) (hj : j<44) (n : ℕ) :
    occurrenceCost (deepAt j) k n =
    Load.unitCap k * avg (fun y : Routes n => rollRate k y j) := by
  rw [onlyRoutes k j hj]
  simp_rw [routeFee,routeInside,byMasksEq,guardPrice]
  rfl
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

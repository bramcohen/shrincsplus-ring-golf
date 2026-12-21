import Uniform2754IncompleteD1Assembly
import Uniform2754IncompleteD1Residual
import Uniform2754IncompleteSideMenu

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1
variable {t q m : ℕ}

def nonnegPart (a : ℚ) : ℚ≥0 := ⟨max a 0,le_max_right _ _⟩

theorem partBound (a : ℚ) : a ≤ (nonnegPart a : ℚ) := le_max_left _ _

/-- Route choices supply no marker coefficients. The node bills determine them. -/
def markerValues (q t L c b r e : ℕ) : ℚ≥0 :=
  nonnegPart (nodeBill L b c r (markerGap q t L b) e)

def exactLevel (q L c b : ℕ) (route : {r : _root_.Uniform2754.IncompleteRows.Route // _root_.Uniform2754.IncompleteRows.Route.allowed t r}) : Term t :=
  ⟨route.val,route.property,fun r => chord Terminal.grid r (markerValues q t L c b r)⟩

theorem levelChecked (q L c b : ℕ) (route : {r : _root_.Uniform2754.IncompleteRows.Route // _root_.Uniform2754.IncompleteRows.Route.allowed t r}) :
    MarkerChecks q t L c b (exactLevel q L c b route) := by
  refine ⟨?_,fun r _ _ _ => ⟨markerValues q t L c b r,partBound _,partBound _,le_rfl⟩⟩
  change _ ≤ (chord Terminal.grid 0 (markerValues q t L c b 0) : ℚ)
  rw [chord,if_pos rfl]
  exact partBound _

/-- The comparison uses one primary price for each reachable count. -/
abbrev Offer (m q L h c : ℕ) := {a : Primary // Layout.StartChoice m q L h c a}

def menuOffer {L h : ℕ} (xs : _root_.Uniform2754.SideEval.Menu m L h q) (c : ℕ) (lo : 2 ≤ c) (hi : c ≤ q) :
    Offer m q L h c :=
  ⟨(xs c lo hi).primary, Layout.Backward.keyChoice (xs c lo hi) q⟩

def mixedOffer (m q L h c : ℕ) (price : ℚ≥0) (pos : 0 < price)
    (flags degrees : Layout.Threshold) (hf : ∀ y i z, 0 ≤ flags y i z)
    (hd : ∀ y i z, 0 ≤ degrees y i z) : Offer m q L h c :=
  ⟨⟨price,pos,nonnegPart (Layout.startFlags m q L h c flags price),
      fun e => nonnegPart (Layout.startDegrees m q L h c e degrees)⟩,
    ⟨flags,hf,Or.inr ⟨partBound _,degrees,hd,fun _ _ => partBound _⟩⟩⟩

/-- Choices for a row. The height and minimum age fix the types of the menus. -/
structure Plan (t q m : ℕ) where
  windows : Windows
  explicitForest : ℕ → Bool
  short : ∀ L, explicitForest L = true → L ≤ 8
  offers : ∀ L, explicitForest L = true → ¬ Layout.Backward.maxTravel m q L < 2048-L →
    ∀ c, 2 ≤ c → c ≤ q → Offer m q L (Secondary.height t L) c
  path : ℕ → ℕ → ℕ → {r : _root_.Uniform2754.IncompleteRows.Route // _root_.Uniform2754.IncompleteRows.Route.allowed t r}
  areaPath : ℕ → {r : _root_.Uniform2754.IncompleteRows.Route // _root_.Uniform2754.IncompleteRows.Route.allowed t r}
  tilt : ∀ L : ℕ, Tilt q t (Secondary.height t L) L
  price : ℕ → ℚ≥0
  pos : ∀ L, 0 < price L
  x : ℕ → ℕ → ℚ
  xpos : ∀ L r, 0 < x L r

theorem checkedList {n L c : ℕ} (f : Fin n → Term t)
    (ok : ∀ i, MarkerChecks q t L c (i.val+1) (f i)) :
    ∀ i : Fin (List.ofFn f).length, MarkerChecks q t L c (i.val+1) ((List.ofFn f).get i) := by
  intro i
  rw [List.get_eq_getElem,List.getElem_ofFn]
  exact ok ⟨i.val,by simpa using i.isLt⟩

namespace Plan
variable (p : Plan t q m)

def primary (L c : ℕ) : Primary :=
  if h : p.explicitForest L = true ∧ ¬ Layout.Backward.maxTravel m q L < 2048-L ∧
      2 ≤ c ∧ c ≤ q then
    (p.offers L h.1 h.2.1 c h.2.2.1 h.2.2.2).val
  else ⟨1,zero_lt_one,0,fun _ => 0⟩

def levels (L c : ℕ) : List (Term t) :=
  List.ofFn fun i : Fin (Secondary.height t L) =>
    exactLevel q L c (i.val+1) (p.path L c (i.val+1))

def areaCharge (L r : ℕ) : ℚ :=
  Layout.areaScale (L:=L) (p.tilt L) Terminal.grid r (p.price L) (p.x L r) *
    Layout.unitTotal m q L (p.price L)
      (Layout.spotBonus (L:=L) exactFollow (p.tilt L) Terminal.grid r (p.price L) (p.x L r))

def areaTerm (L : ℕ) : Term t :=
  ⟨(p.areaPath L).val,(p.areaPath L).property,
    fun r => nonnegPart (p.areaCharge L r / p.x L r ^ r)⟩

def row (M : ℕ → ℚ≥0) : Row t where
  windows := p.windows
  roots := Terminal.grid
  rho := Terminal.repairPrice
  moment := M
  primary := p.primary
  forest := p.levels
  tilt := p.areaTerm
  tiltPrice := p.price
  tiltPos := p.pos
  area := fun _ => 1
  explicitForest := p.explicitForest
  short := p.short

theorem checked (M : ℕ → ℚ≥0) (lo : 4 ≤ q) (hi : q ≤ 28) (L : ℕ) (hl : 1 ≤ L) :
    StartTable (p.row M) m q L where
  explicit e c hc hq := by
    refine ⟨fun _ => ?_,by simp [row,levels],?_⟩
    · by_cases short : Layout.Backward.maxTravel m q L < 2048-L
      · exact Layout.Backward.emptyChoice _ _ _ _ _ _ hl short
      change Layout.StartChoice m q L (Secondary.height t L) c (p.primary L c)
      have h : p.explicitForest L = true ∧ ¬ Layout.Backward.maxTravel m q L < 2048-L ∧
          2 ≤ c ∧ c ≤ q := ⟨e,short,hc,hq⟩
      rw [primary,dif_pos h]
      exact (p.offers L e short c hc hq).property
    · exact checkedList (n := Secondary.height t L) (q := q) (L := L) (c := c)
        (fun i => exactLevel q L c (i.val+1) (p.path L c (i.val+1)))
        (fun i => levelChecked q L c (i.val+1) (p.path L c (i.val+1)))
  area _ := by
    refine ⟨fun time => areaResidual (t := t+11) (h := Secondary.height t L) lo hi (by omega) time,p.tilt L,?_⟩
    intro r _ req
    refine ⟨requiredZero req,p.x L r,p.xpos L r,?_⟩
    change p.areaCharge L r ≤ ((1 : ℚ≥0) : ℚ) *
      (nonnegPart (p.areaCharge L r / p.x L r ^ r) : ℚ) * p.x L r ^ r
    rw [NNRat.cast_one,one_mul]
    exact (div_le_iff₀ (pow_pos (p.xpos L r) r)).mp (partBound _)
end Plan

#print axioms Plan.checked
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

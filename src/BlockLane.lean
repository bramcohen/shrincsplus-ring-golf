import BlockState
import Origins
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
attribute [local instance] records population

structure Step where
  input : State
  triggers : ℕ
  output : ℕ
  deriving DecidableEq

def Step.after (a : Step) (q : ℕ) := a.input.advance q a.triggers a.output
def Step.allowed (a : Step) (q t : ℕ) := a.input.accepts q t a.triggers a.output

abbrev Lane := Fin 14 → Step

def initialState (k : ℕ) : State := ⟨k,0,0,0,0⟩

def legal (q : ℕ) (l : Lane) :=
  (l 0).input=initialState (l 0).input.k ∧
  (∀ t, (l t).allowed q t.val) ∧
  (∀ t : Fin 13, (l t.succ).input=(l t.castSucc).after q)

variable {q : ℕ} (x : Phys) (v : Fin q → Path)

def lane : Lane :=
  fun s => ⟨state x v s.val,(R x v s.val).card,(K x v (s.val+1)).card⟩

theorem firstCount :
    (lane x v 0).input = initialState (originSet x v).card := by
  have eq : K x v 0=originSet x v := by
    ext j
    simp only [K,originSet,mem_filter,mem_univ,true_and,active,if_pos (by decide : 0<14)]
    change (edge (v j) 0).1=(edge (liftPath x) 0).1 ↔ starts x (v j)
    rw [sameZero,←sameFlag,cutStart,decide_eq_true_eq]
    rfl
  change state x v 0 = _
  simp only [state,eq,X,Y,Z,H,card_empty,initialState]

theorem laneLegal {seven : Bool} (target : ordinaryTarget x seven) : legal q (lane x v) := by
  refine ⟨?_,fun t => valid x v t t.isLt target,fun t => follows x v t t.isLt⟩
  rw [firstCount]
  rfl

theorem lastCount (i : Fin 31) (hi : layer i=0) (B : Fin (load i) → Path) :
    (lane x B 13).output=occupancy i B (dest i x) := by
  rw [realCount _ _ hi]
  change (K x B 14).card = _
  simp only [K,active,if_neg (by decide : ¬14<14),hitSet]

variable (i : Fin 31) (x : Phys) (last : ℕ → Curve) (seven : Bool)
abbrev Item := attainable i x
def paths (a : Item i x) : Fin (load i) → Path := replay i x ((labels i x).symm a)
def route (a : Item i x) : Lane := lane x (paths i x a)
def lanes := univ.image (route i x)
def amount (a : Item i x) :=
  price i x last ((labels i x).symm a) * ∏ j, priceOne x (paths i x a j) seven
def fibre (l : Lane) := univ.filter (fun a => route i x a=l)
def groupedBill (l : Lane) := ∑ a ∈ fibre i x l, amount i x last seven a

theorem routeSum :
    programBill i x last seven = ∑ l ∈ lanes i x, groupedBill i x last seven l := by
  symm
  exact sum_fiberwise_of_maps_to (fun a h => mem_image_of_mem (route i x) h) (amount i x last seven)

theorem validRoutes (h : ordinaryTarget x seven) (l : Lane) (u : l ∈ lanes i x) :
    legal (load i) l := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp u
  exact laneLegal x _ h

theorem exactRoute (hi : layer i=0) (l : Lane) (a : Item i x) (h : a ∈ fibre i x l) :
    amount i x last seven a =
      max 0 (avg (pick i (paths i x a) x) (last (l 13).output) slots 0) *
        ∏ j, priceOne x (paths i x a j) seven := by
  have e := (mem_filter.mp h).2
  change route i x a=l at e
  rw [←e,route,lastCount _ _ hi]
  rfl

theorem paidRoutes (h : ordinaryTarget x seven) :
    exactBill i x last ≤ ∑ l ∈ lanes i x, groupedBill i x last seven l := by
  rw [←routeSum]
  exact programPaid i x last seven h
#print axioms paidRoutes
#print axioms validRoutes
#print axioms exactRoute
end
end Short2755.Primary.Trio.Track.Block

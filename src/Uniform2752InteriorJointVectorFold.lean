import Uniform2752InteriorJointVectorNames

/-! JointRankProduct2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
open Finset Contacts Paths Batch Law
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 20000
variable {q : ℕ} (k : Fin 3)
open Uniform2752InteriorBandCore.Exact (Atom rankAtom)
variable (a : Bucket q) (r : Ticket) (v : Fin q → Vector11) (w : Vector11)
local notation "A" => (fun i => rerank k (a i) (v i))
local notation "R" => rerank k r w
variable (b : Fin 11)
local notation "T" => 4*b.val
local notation "B" => BlockNames k a r T
local notation "lab" => blockLabel k a r T

theorem foldMap {X Y : Type} (e : X → Y) (f : Y → Atom) (xs : List X) :
    foldAtoms f (xs.map e) = foldAtoms (fun x => f (e x)) xs := by
  simp [foldAtoms,List.foldr_map]

theorem vectorFold (xs : List B) (nd : xs.Nodup) (allIn : ∀ u, u ∈ xs)
    (z : B → Fin 16) (ok : ∀ u, Padded k a r T u (z u)) :
    foldAtoms (fun u => rankAtom b.val (w b) (v (lab u) b) (bornAt k a r T u) (z u)) xs =
      blockAtom k A R b := by
  let e := rankNames k a r v w b
  let y := fun x => z (e.symm x)
  have full (x) : x ∈ xs.map e :=
    List.mem_map.mpr ⟨e.symm x,allIn _,e.apply_symm_apply _⟩
  have good (x) : Padded k A R T x (y x) := by
    obtain ⟨u,rfl⟩ := e.surjective x
    rw [show y (e u) = z u by simp [y]]
    exact (rankPadded k a r v w b u _).mpr (ok u)
  have eq := observedBlock k A R b (xs.map e) (nd.map e.injective) full y good
  rw [foldMap] at eq
  refine Eq.trans ?_ eq
  refine congrArg (fun f => foldAtoms f xs) (funext fun u => ?_)
  rw [show y (e u) = z u by simp [y]]
  exact (rankObserved k a r v w b u _).symm

def dayMass : ℚ := ∏ u : B, 1 / (2:ℚ)^(activeDays k a r T u).card

def vectorTest (xs : List B) (F : Atom → ℚ) (t : Digit b) (y : B → Digit b) :=
  avg fun z : B → Fin 16 =>
    (∏ u, if Padded k a r T u (z u) then (1:ℚ) else 0) *
      F (foldAtoms (fun u => rankAtom b.val t (y u) (bornAt k a r T u) (z u)) xs)

theorem vectorTestEq (xs : List B) (nd : xs.Nodup) (allIn : ∀ u, u ∈ xs) (F : Atom → ℚ) :
    vectorTest k a r b xs F (w b) (fun u => v (lab u) b) =
      dayMass k a r b * F (blockAtom k A R b) := by
  rw [vectorTest,dayMass,← paddingProduct k a r T,← avg_times]
  apply congrArg avg
  funext z
  by_cases ok : ∀ u, Padded k a r T u (z u)
  · rw [vectorFold k a r v w b xs nd allIn z ok]
  obtain ⟨u,hu⟩ := not_forall.mp ok
  rw [prod_eq_zero (mem_univ u) (if_neg hu),zero_mul,zero_mul]

#print axioms foldMap
#print axioms vectorFold
#print axioms vectorTestEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites

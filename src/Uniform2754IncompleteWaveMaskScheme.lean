import Uniform2754IncompleteWaveSlot
import Uniform2754IncompleteWaveMonomial
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteSlots (maskPoly slotsOf groupOf)
open _root_.Uniform2754.IncompleteBlockFold (Mon)

def maskScheme (S : ℕ → ℕ → Scheme) : List ℕ → ℕ → Scheme
  | [], _ => .grant
  | i::tail, a => .join (maskScheme S tail a) (fun j => S i (a+j))

theorem maskSchemePrice (S : ℕ → ℕ → Scheme) (L : List ℕ) (a : ℕ) :
    (maskScheme S L a).price = maskPoly (fun i p => (S i p).price) L a := by
  induction L with
  | nil => rfl
  | cons i tail ih =>
    rw [maskScheme,Scheme.price,ih]
    rfl

def repairs (c : Capacity) (b q : ℕ) (pen : ℚ≥0) (good : Bool) (m a : ℕ) :=
  maskScheme (fun i p => slotScheme c pen good (i+1) (b+i+1) q p) (slotsOf m) a

theorem repairsLe (c : Capacity) (b q cap lo hi : ℕ) (pen : ℚ≥0) (good : Bool) (m a : ℕ)
    (v : Mon) (mem : v ∈ (groupOf c b q cap lo hi pen).mons good m a)
    (E F : Finset (Fin n)) (he : E.card = v.e) (hf : F.card = v.j-v.e)
    (p : TestFee n) (le : ∀ t A B l, p t A B l ≤ labeled t.price A.card B.card l) :
    (repairs c b q pen good m a).cost p E F v.l ≤ repairMass v := by
  refine le_trans (Scheme.costLe p le _ _ _ _) ?_
  simp only [repairs,maskSchemePrice,slotPrice]
  exact le_of_eq (repairMassEq _ cap a v mem E F he hf).symm

#print axioms repairsLe
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

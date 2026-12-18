import Uniform2754CallsProducts
import Uniform2754CallsForest

/-! Convert the physical owner columns to the independent functions of
the search bound. The coarser 120-bit projection determines the pair
indices. Actual packets continue to use the 121-bit private labels. -/
namespace Uniform2754.Calls.Wire
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Ans Node merkleNodeOf rsd)
noncomputable section
open scoped Classical
set_option maxRecDepth 2000
set_option maxHeartbeats 350000

abbrev Pair := Node × Node
abbrev Answers := Pair → Ans
abbrev Pads := (Answers × Answers) × Answers
abbrev Bundle (w : Width) := Both w × (Fin (rootCount w) → Ans)
abbrev Indexed (s : Shp) := Orc Node Ans s × (Inp Node s → Ans)
def halfShape (w : Width) := Shp.join 0 (HSize w) (.tip 5) (.tip 5)
def privateShape (w : Width) := Shp.join 0 (rootCount w) (halfShape w) (halfShape w)

def nodeIndex {n : ℕ} (small : n ≤ 2^129) (v : Fin n → Ans) : Fin n ↪ Node := by
  classical
  exact if h : Function.Injective (merkleNodeOf ∘ v) then ⟨_,h⟩
    else ⟨fun i => BitVec.ofFin (i.castLE small), fun _ _ e =>
      Fin.castLE_injective small (congrArg BitVec.toFin e)⟩

theorem nodeIndex_clean {n : ℕ} (small : n ≤ 2^129) (v : Fin n → Ans)
    (h : Function.Injective (merkleNodeOf ∘ v)) (i : Fin n) :
    nodeIndex small v i = merkleNodeOf (v i) := by
  rw [nodeIndex,dif_pos h]
  rfl

def tandem {m n : ℕ} (order : Fin m ↪ (Fin n × Fin n)) (small : n ≤ 2^129)
    (x y : Fin n → Ans) : Fin m ↪ Pair :=
  order.trans ((nodeIndex small x).prodMap (nodeIndex small y))

variable (w : Width)

def halfKey (a : Quarters) :=
  tandem (tickets w) (by decide) (a.1 0) (a.2 0)

def ownerKey (a : Both w) :=
  tandem (rootTickets w) (small w) (a.1.2 0) (a.2.2 0)

def tips (a : Quarters) : Orc Node Ans (halfShape w) := (((),a.1 0), ((),a.2 0))

def sideTape (a : Side w × Answers) : Indexed (halfShape w) :=
  (tips w a.1.1,Fair.fill (halfKey w a.1.1) (a.1.2 0) a.2)

def subTape (a : Both w × (Answers × Answers)) : Orc Node Ans (privateShape w) :=
  (sideTape w (a.1.1,a.2.1),sideTape w (a.1.2,a.2.2))

def ownerTape (a : Bundle w × Pads) : Indexed (privateShape w) :=
  (subTape w (a.1.1,a.2.1),Fair.fill (ownerKey w a.1.1) a.1.2 a.2.2)

theorem tips_law : Fair (tips w) := by
  have h : Fair (fun c : Column 5 7 => ((),c 0)) :=
    Fair.reindex ((Fair.atZero (n:=7) (A:=Fin 5 → Ans)).comp Fair.unit)
  have q := Fair.prod h h
  exact Fair.reindex q

theorem side_law : Fair (sideTape w) := by
  have q := Fair.half (tips_law w) (halfKey w) (Fair.atZero (n:=7) (A:=Fin (HSize w) → Ans))
  exact Fair.reindex q

theorem sub_law : Fair (subTape w) := by
  have q := Fair.cross (side_law w) (side_law w)
  exact Fair.reindex q

theorem owner_law : Fair (ownerTape w) := by
  have q := Fair.attach (sub_law w) (ownerKey w) (V:=Ans) (value:=@id (Fin (rootCount w) → Ans)) (fun _ => rfl)
  exact Fair.reindex q

theorem side_lookup (a : Side w) (z : Answers) (i : Fin (HSize w)) :
    (sideTape w (a,z)).2 (halfKey w a.1 i) = a.2 0 i :=
  Fair.fill_at _ _ _ _

theorem owner_lookup (a : Bundle w) (z : Pads) (i : Fin (rootCount w)) :
    (ownerTape w (a,z)).2 (ownerKey w a.1 i) = a.2 i :=
  Fair.fill_at _ _ _ _

#print axioms owner_law
#print axioms owner_lookup
end
end Uniform2754.Calls.Wire

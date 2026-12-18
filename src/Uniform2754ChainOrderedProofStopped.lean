import Uniform2754ChainOrderedProofCondition
import Uniform2754ChainOrderedProofShield
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {j : Fin 44} {k : Fin 3} {m : Fin 9} {n d : ℕ} {g : List Tile}

theorem targetTurn (j d n : ℕ) (u : d < n) (h : j+1+n ≤ 46) (k : Fin 3) (r : Ticket) :
    let y := force j d n r
    ∀ b ≤ d, (firstFrame k y j).turnBit ((Event.path k y).dir (j+1+b))=true ↔ b=d := by
  intro y b hb
  have e := forced j d n r h b (by omega)
  change (if !(Event.turn y j) then !(Event.turn y (j+1+b)) else Event.turn y (j+1+b))=true ↔ b=d
  rw [←e]
  change (if !(Event.turn y j) then !(Event.turn y (j+1+b)) else Event.turn y (j+1+b))=true ↔
    Event.turn y (j+1+b)=Event.turn y j
  cases Event.turn y j <;> cases Event.turn y (j+1+b) <;> decide

def Retired (k : Fin 3) (j d : ℕ) (r x : Ticket) :=
  ∀ i, i ≠ d → ∀ l, i+l < 10 → ∀ z : Site,
    Below (Sibling (Event.path k r) (j+1+i)) l z →
    ¬Pair ((Event.path k x).site (j+1+(i+l))) z

theorem retiredPhysical (a : g ∈ filtered k n j.val m) (s : stopHere j m)
    (hd : d < generation g) (r : Ticket) (X : Bucket g.length) :
    let y := force j.val d (len (generation g) d) r
    markers k y j.val g X → ∃ q : Fin g.length,
      (g.get q) = (generation g, size (generation g)) ∧ Retired k j.val d y (X q) := by
  intro y h
  unfold stopHere at s
  obtain ⟨_,u,v⟩ := nearSlot a (by omega)
  obtain ⟨q,e⟩ := List.mem_iff_get.mp (List.mem_of_getLast? v)
  refine ⟨q,e,?_⟩
  have p := h q
  rw [e] at p
  have w : (firstFrame k y j.val).atSite (generation g)
      ((Event.path k (X q)).site (j.val+1+generation g)) (↑(1024+2^generation g:ℕ)) := by
    push_cast
    exact p
  intro i ne l low z child
  exact retiredTree (anchor k y j.val)
    (targetTurn j.val d (len (generation g) d) (by unfold len;omega) (by unfold len;omega) k r)
    w (by omega) hd ne low child
#print axioms retiredPhysical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

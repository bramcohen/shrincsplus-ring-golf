import Uniform2754CallsFamily
import Uniform2754CallsDegrees

/-! The half-level join checks zero bits. Its tickets are exactly the
first 25, 17 or 15 discoveries, indexed before the labels are drawn. -/
namespace Uniform2754.Calls.Wire
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (merkleNodeOf)
noncomputable section
set_option maxHeartbeats 400000

def queue := disc (fun _ _ => true) (List.finRange 5) (List.finRange 5) 10

theorem queue_length : queue.length = 25 := by decide +kernel

theorem queue_once : queue.Nodup :=
  disc_nodup _ _ _ (List.nodup_finRange _) (List.nodup_finRange _) _

def tickets (w : Width) : Fin (Calls.halves w) ↪ (Fin 5 × Fin 5) where
  toFun k := queue.get (k.castLE (by rw [queue_length]; cases w <;> decide))
  inj' := by
    intro i j h
    have e := queue_once.get_inj_iff.mp h
    exact Fin.ext (congrArg (@Fin.val queue.length) e)

theorem discovered {X Y : Type} (f g : X → Y) (xs ys : List X) (n : ℕ) :
    disc (fun _ _ => true) (xs.map f) (ys.map g) n =
      (disc (fun _ _ => true) xs ys n).map (Prod.map f g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [disc,disc,ih,List.map_append]
    congr 1
    unfold newp
    split
    · rw [List.getElem?_map]
      cases xs[n/2]? <;> simp [← List.map_take,List.map_map,Function.comp_def]
    · rw [List.getElem?_map]
      cases ys[n/2]? <;> simp [← List.map_take,List.map_map,Function.comp_def]

theorem pair_at (w : Width) (a : Quarters)
    (l : Function.Injective (merkleNodeOf ∘ a.1 0))
    (r : Function.Injective (merkleNodeOf ∘ a.2 0)) (k : Fin (Calls.halves w)) :
    let left := labelOf ∘ a.1 0
    let right := labelOf ∘ a.2 0
    (disc (fun _ _ => true) ((List.finRange 5).map left) ((List.finRange 5).map right) 10)[k.val]? =
      some (ordered (tickets w) a k) := by
  dsimp only
  rw [discovered,ordered_eq _ _ l r,List.getElem?_map]
  have hk : k.val < queue.length := by
    rw [queue_length]
    exact k.isLt.trans_le (by cases w <;> decide)
  unfold queue at hk
  rw [List.getElem?_eq_getElem hk]
  rfl

def halfTree (w : Width) (p : Position) (i : Fin 128) (x y : Label × Label) :
    Reader Packet Alias29.Shortage.Ans (Quarters × Column (Calls.halves w) 7) (halfRegion p i) :=
  family (tickets w) (by cases w <;> decide) p i x y

#print axioms pair_at
#print axioms halfTree
end
end Uniform2754.Calls.Wire

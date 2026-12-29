import RetainCatalog2752
import RetainRadix2752

namespace RetainPacked2752.ColdJoin
open RetainBatch2752
set_option autoImplicit false
set_option maxHeartbeats 4000000

abbrev Key := Fin 4 × Nat × Nat

def side (d : Fin 4) : Fin 4 := if d.val ≤ 1 then 0 else 2

theorem same_side (q : Nat) (d : Fin 4) (w : State) (x y : Nat) :
    cold q (side d) w x y = cold q d w x y := by
  by_cases h : d.val ≤ 1 <;> simp [cold, side, allowed, coldPack, h]

def strip (c x tx : Nat) : State := ⟨c,x,0,0,tx,0,0⟩

theorem same_hot (q : Nat) (d : Fin 4) (w : State) (a : Bool) (x y : Nat) :
    hot q d (strip w.k w.x w.tx) a x y = hot q d w a x y := by
  simp [hot, allowed, strip, hotPack]

def readCold (q : Nat) (w : State) : Key → Nat
  | (d,x,y) => cold q d w x y

def emit (d : Fin 4) (x y z : Nat) : Batch Key :=
  if z = 0 then [] else [((side d,x,y),z)]

theorem emit_eq (q : Nat) (w : State) (d : Fin 4) (x y z : Nat) :
    value (readCold q w) (emit d x y z) = pay (cold q d w x y) z := by
  by_cases h : z = 0
  · simp [emit, h, value, Cut.pay_zero]
  simp only [emit, if_neg h, value, readCold, same_side, Nat.add_zero, pay]
  split
  · rename_i hc
    rw [hc, Nat.mul_zero]
  · exact Nat.mul_comm _ _

def entry (q : Nat) (fee : Tariff) (c x tx : Nat) (d : Fin 4) (s m r p t D k : Nat) :=
  let b := q-c
  let w := strip c x tx
  let h := min q (s+p) + (q-s-b+x-t) - k
  emit d (p-t) (D-k)
    (pay (hot q d w false t k) (fee d m r b s p (t-1) h D) +
     pay (hot q d w true t k) (fee d m r b s p t h D))

def lane (q : Nat) (fee : Tariff) (c x tx : Nat) : Selection.Key → Batch Key
  | (d,s,m,r) =>
    let b := q-c
    concat (fun p => concat (fun t =>
      if t ≤ x ∧ p+x ≤ b+t then
        concat (fun D => concat (entry q fee c x tx d s m r p t D) (D+1)) (b-p+1)
      else []) (p+1)) (min 25 b+1)

theorem lane_eq (q : Nat) (fee : Tariff) (w : State) (d : Fin 4) (s m r : Nat) :
    value (readCold q w) (lane q fee w.k w.x w.tx (d,s,m,r)) =
    lanePrice q fee d w s m r := by
  simp only [lane, concat_eq, lanePrice]
  congr 1
  funext p
  congr 1
  funext t
  split
  · simp only [concat_eq, entry, emit_eq, same_hot]
  · rfl

def index (key : Key) := key.1.val + 4*(key.2.1 + 32*key.2.2)

def joined (q : Nat) (fee : Tariff) (c x tx : Nat) (xs : Batch Selection.Key) :=
  radix index 12 (expand (lane q fee c x tx) xs)

theorem joined_eq (q : Nat) (fee : Tariff) (w : State) (E L : Nat)
    (xs : Batch Selection.Key) :
    value (readCold q {w with k := w.k+E+L})
      (joined q fee (w.k+E+L) w.x w.tx xs) =
      value (Selection.quote (lanePrice q fee) w E L) xs := by
  rw [joined, radix_eq, expand_eq]
  congr 1
  funext key
  rcases key with ⟨d,s,m,r⟩
  exact lane_eq q fee {w with k := w.k+E+L} d s m r

end RetainPacked2752.ColdJoin

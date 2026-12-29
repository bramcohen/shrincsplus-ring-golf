import RetainLanes2752
import RetainTerminal2752

namespace RetainPacked2752
set_option autoImplicit false

abbrev Tariff := Fin 4 → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat

def lanePrice (q : Nat) (fee : Tariff) : Cells := fun d w s m r =>
  let b := q-w.k
  let A := w.x
  add (fun p => add (fun t =>
    if t ≤ A ∧ p+A ≤ b+t then
      add (fun D => add (fun k =>
        let h := min q (s+p) + (q-s-b+A-t) - k
        pay (cold q d w (p-t) (D-k))
          (pay (hot q d w false t k) (fee d m r b s p (t-1) h D) +
           pay (hot q d w true t k) (fee d m r b s p t h D))) (D+1)) (b-p+1)
    else 0) (p+1)) (min 25 b+1)

def priced (s : Config) (fee : Tariff) := total s (lanePrice s.q fee)

end RetainPacked2752

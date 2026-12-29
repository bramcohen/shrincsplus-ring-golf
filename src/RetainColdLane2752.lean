import RetainColdClip2752
import RetainColdJoin2752
import RetainShortMenu2752
namespace RetainPacked2752.ColdClip
open RetainBatch2752 ColdJoin
set_option autoImplicit false
set_option maxHeartbeats 4000000

def piece (fee : Tariff) (c x tx : Nat) (d : Fin 4) (s m r p t D k : Nat) :=
  if p-t+(D-k) ≤ 6-c-x then entry 6 fee c x tx d s m r p t D k else []

def lane6 (fee : Tariff) (c x tx : Nat) : Selection.Key → Batch Key
  | (d,s,m,r) =>
    let b := 6-c
    concat (fun p => concat (fun t =>
      if t ≤ x ∧ p+x ≤ b+t then
        concat (fun D => concat (piece fee c x tx d s m r p t D) (D+1)) (b-p+1)
      else []) (p+1)) (min 25 b+1)

theorem lane6_eq (ok : ∀ a b c e, Check a b c e) (fee : Tariff) (w : State)
    (d : Fin 4) (s m r : Nat) :
    value (readCold 6 w) (lane6 fee w.k w.x w.tx (d,s,m,r)) =
      lanePrice 6 fee d w s m r := by
  simp only [lane6, concat_eq, lanePrice]
  apply ShortMenu.on_range
  intro p hp
  apply ShortMenu.on_range
  intro t _
  split
  · simp only [concat_eq]
    apply ShortMenu.on_range
    intro D hD
    apply ShortMenu.on_range
    intro k _
    unfold piece
    split
    · simp only [entry, ColdJoin.emit_eq, same_hot]
    · rw [cold_zero ok d w (p-t) (D-k) (by omega) (by omega)]
      rfl
  · rfl

def combine (fee : Tariff) (c x tx : Nat) (xs : Batch Selection.Key) :=
  radix index 12 (expand (lane6 fee c x tx) xs)

theorem combine_eq (ok : ∀ a b c e, Check a b c e) (fee : Tariff)
    (w : State) (E L : Nat) (xs : Batch Selection.Key) :
    value (readCold 6 {w with k := w.k+E+L})
      (combine fee (w.k+E+L) w.x w.tx xs) =
      value (Selection.quote (lanePrice 6 fee) w E L) xs := by
  rw [combine, radix_eq, expand_eq]
  congr 1
  funext key
  rcases key with ⟨d,s,m,r⟩
  exact lane6_eq ok fee {w with k := w.k+E+L} d s m r

end RetainPacked2752.ColdClip

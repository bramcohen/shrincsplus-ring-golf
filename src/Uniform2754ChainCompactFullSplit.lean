import Uniform2754ChainCompactFullClip
namespace Uniform2754.ChainCompact.Full.Clip
open Selection ChainDetailed
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000
set_option exponentiation.threshold 200000

def detail (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State) (i l t : ℕ) :=
  if detailed q b s t l then Batch.localPrice blob p q u b s i t l false else 0

def spill (q u b : ℕ) (s : Mix.State) (l t : ℕ) :=
  if s.k+(t+l)>8 ∨ detailed q b s t l then 0 else
    4^l*fee q u b s.k (t+l) (2*(s.x+s.y)+s.h-l)

def scalar (c : Selection.Rates) (q u b : ℕ) (s : Mix.State) (w : ℕ) :=
  pick c.p c.d 4 c.N c.N (c.h+w) (Z q u b s) +
    clipped c w (8-s.k) (spill q u b s)

def check (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State) (i : ℕ) (high : Bool) :=
  let c := rates q u b (A u b s.k) s
  let w := if high then Page.span q b s else 0
  let fixed := scalar c q u b s w
  let varying := clipped c w (min 4 (8-s.k)) (detail blob p q u b s i)
  decide (fixed + varying + c.d^c.N*w*Batch.W blob p q u b s i ≤
    c.d^c.N * (c.A*Page.lane p q b s high i + 2*w*Batch.P blob p q u b s i 0 1))

theorem charge_eq (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State)
    (i w : ℕ) (c : Selection.Rates) :
    charge c (Batch.prices blob p q u b s i) w =
    clipped c w (8-s.k) (spill q u b s) +
      clipped c w (min 4 (8-s.k)) (detail blob p q u b s i) := by
  change part c w (Batch.P blob p q u b s i) = _
  have split (l t : ℕ) : Batch.P blob p q u b s i l t =
      spill q u b s l t + detail blob p q u b s i l t := by
    by_cases e : detailed q b s t l
    · simp [Batch.P,spill,detail,e,not_lt.mpr e.1]
    · simp [Batch.P,spill,detail,e]
  rw [split_part _ _ _ _ _ split]
  congr 1
  · exact clipped_eq _ _ _ _ (fun l t h => by simp [spill, show s.k+(t+l)>8 by omega])
  · apply clipped_eq
    intro l t h
    have hz : ¬detailed q b s t l := by unfold detailed;omega
    simp only [detail,hz,if_false]

theorem equivalent (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State)
    (i : ℕ) (high : Bool) (hi : i < 66) :
    check blob p q u b s i high = accepts blob p q u b s i high := by
  rw [←Batch.test_eq _ _ _ _ _ _ _ _ hi]
  simp only [Batch.test,Selection.test,charge_eq,check,scalar,add_assoc]
  rfl

#print axioms equivalent
end Uniform2754.ChainCompact.Full.Clip

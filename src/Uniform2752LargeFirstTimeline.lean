import Uniform2752LargeFirstFlags
import Uniform2752LargeSweepBalance

set_option autoImplicit false
set_option maxRecDepth 12000
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset Contacts Paths Batch MiddleBand
open _root_.Alias29.Digest (Ticket)
open _root_.Uniform2752.Spill (hits)
open scoped Classical
noncomputable section
attribute [local irreducible] Finset.univ

open SweepMatrix

structure Timeline where
  state : Fin 12 → Fin 34 × Fin 8
  arrivals : Fin 11 → Fin 15

def recordOf (centers : Fin 12 → ℕ) (arrive : Fin 11 → ℕ) (act : ℕ → Bool) : Timeline where
  state b := (Fin.ofNat 34 (centers b), recent act b.val)
  arrivals b := Fin.ofNat 15 (arrive b)

def Timeline.exits (t : Timeline) (b : Fin 11) :=
  (t.state b.castSucc).1.val + (t.arrivals b).val - (t.state b.succ).1.val

theorem record_flow (c : Fin 12 → ℕ) (a : Fin 11 → ℕ) (act : ℕ → Bool)
    (hc : ∀ b, c b < 34) (ha : ∀ b, a b < 15) (b : Fin 11) (d : ℕ)
    (flow : c b.castSucc + a b = c b.succ + d) :
    (recordOf c a act).exits b = d := by
  have cnt (x : Fin 12) : ((recordOf c a act).state x).1.val = c x :=
    Nat.mod_eq_of_lt (hc x)
  have arr : ((recordOf c a act).arrivals b).val = a b := Nat.mod_eq_of_lt (ha b)
  rw [Timeline.exits,cnt,cnt,arr,flow,Nat.add_sub_cancel_left]

theorem record_flags (c : Fin 12 → ℕ) (a : Fin 11 → ℕ) (act : ℕ → Bool) (b : Fin 11) :
    ((recordOf c a act).state b.succ).2.val =
      (2*((recordOf c a act).state b.castSucc).2.val + (act b.val).toNat) % 8 :=
  recent_step act b.val
variable {q : ℕ}

def boundaryCount (k : Fin 3) (a : Bucket q) (r : Ticket) (b : Fin 12) :=
  (centralLabels (fun l => Event.path k (a l)) (Event.path k r) (4*b.val) 0).card

theorem boundary_start (k : Fin 3) (a : Bucket q) (r : Ticket) (b : Fin 11) :
    boundaryCount k a r b.castSucc = incoming (MiddleBand.physical k q) a r b :=
  (incoming_eq k a r b).symm

theorem boundary_end (k : Fin 3) (a : Bucket q) (r : Ticket) (b : Fin 11) :
    boundaryCount k a r b.succ = following (MiddleBand.physical k q) a r b := by
  rw [following_eq]
  have shift : 4*b.succ.val+0 = 4*b.val+4 := by simp [Nat.mul_succ]
  simp only [boundaryCount,SweepMatrix.active,centralLabels,shift]

theorem boundary_limit (k : Fin 3) (a : Bucket q) (r : Ticket)
    (h : allowed (MiddleBand.physical k q) a r) (b : Fin 12) :
    boundaryCount k a r b < 34 := by
  induction b using Fin.cases with
  | zero =>
    rw [show (0 : Fin 12) = (0 : Fin 11).castSucc by rfl,boundary_start,SweepMatrix.incoming,dif_pos (show (0 : Fin 11).val = 0 from rfl)]
    exact lt_of_not_ge fun bad => h (.inl bad)
  | succ i =>
    rw [boundary_end]
    unfold following
    split
    · exact lt_of_lt_of_le (lt_of_not_ge fun z => h (.inr (.inl z))) (by decide : 19 ≤ 34)
    · rename_i hn
      have t : (hits ((MiddleBand.physical k q).center r ⟨i.val-1,by omega⟩) a).card < 13 :=
        lt_of_not_ge fun z => h (.inr (.inr (.inl ⟨_,z⟩)))
      exact t.trans_le (by decide)

def tapeRecord (k : Fin 3) (a : Bucket q) (r : Ticket) (j : ℕ) :=
  recordOf (boundaryCount k a r) (arrivals11 (MiddleBand.physical k q) a r) (activity k a r j)

theorem tape_exits (k : Fin 3) (a : Bucket q) (r : Ticket) (j : ℕ)
    (h : allowed (MiddleBand.physical k q) a r) (b : Fin 11) :
    (tapeRecord k a r j).exits b =
      ∑ i ∈ range 4, (SweepMatrix.active k a r b i \ SweepMatrix.active k a r b (i+1)).card := by
  refine record_flow _ _ _ (boundary_limit k a r h) ?_ b _ ?_
  · exact fun i => lt_of_not_ge fun z => h (.inr (.inr (.inr ⟨i,z⟩)))
  · rw [boundary_start,boundary_end]
    exact count_balance k a r b

def Timeline.adjust (t : Timeline) (k : Fin 3) (b : Fin 9) :=
  t.exits ⟨b.val,by omega⟩ - (if k.val = 0 ∧ b.val = 0 then 2 else 0)

theorem tape_adjust (k : Fin 3) (a : Bucket q) (r : Ticket) (j : ℕ)
    (h : allowed (MiddleBand.physical k q) a r) (b : Fin 9) :
    (tapeRecord k a r j).adjust k b = MiddleBand.adjusted k a r b (MiddleBand.survivors k a r b) := by
  rw [Timeline.adjust,tape_exits k a r j h,adjusted_eq]
  rfl

theorem recorded_peak (k : Fin 3) (a : Bucket q) (r : Ticket) (j : ℕ)
    (h : allowed (MiddleBand.physical k q) a r) :
    univ.sup ((tapeRecord k a r j).adjust k) = peak k a r (MiddleBand.survivors k a r) := by
  unfold peak
  exact congrArg (fun f : Fin 9 → ℕ => univ.sup f) (funext (tape_adjust k a r j h))

#print axioms recorded_peak
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover

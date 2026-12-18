import Uniform2754OutsideTripleFuture
import Uniform2754OutsideTripleWindowTotal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Later
open Finset Contacts Batch Function Tensor Repair
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
variable {k : Fin 3} {t n j : ℕ} {x y : Ticket}

theorem prior (h : retained18 k t x = retained18 k t y) {u : ℕ} (l : u ≤ t-10)
    (b : u ≤ 44) : (Event.path k x).site u = (Event.path k y).site u := by
  have init := congrArg Prod.fst h
  have d := congrArg (fun z => z.2.2.1) h
  induction u with
  | zero =>
    have e := congrArg Fin.val init
    exact Fin.ext e
  | succ u ih =>
    have f := congrFun d ⟨u,by omega⟩
    try dsimp only [retained18] at f
    rw [if_pos (Or.inl (show u < t-10 by omega)),if_pos (Or.inl (show u < t-10 by omega))] at f
    have dir : (Event.path k x).dir u = (Event.path k y).dir u := f
    rw [Path.follows,Path.follows,ih (by omega) (by omega),dir]

theorem sameTag (h : retained18 k t x = retained18 k t y) (hi : t ≤ 26) :
    tag k x = tag k y := by
  have d := congrArg (fun z => z.2.2.1) h
  have endp : (Event.path k x).site (t+18) = (Event.path k y).site (t+18) :=
    congrArg (fun z => z.2.2.2) h
  have later (u : ℕ) (a : t+18 ≤ u) (b : u ≤ 44) :
      (Event.path k x).site u = (Event.path k y).site u := by
    induction u,a using Nat.le_induction with
    | base => exact endp
    | succ u hu ih =>
      have f := congrFun d ⟨u,by omega⟩
      try dsimp only [retained18] at f
      rw [if_pos (Or.inr hu),if_pos (Or.inr hu)] at f
      have dir : (Event.path k x).dir u = (Event.path k y).dir u := f
      rw [Path.follows,Path.follows,ih (by omega),dir]
  exact Prod.ext (later 44 (by omega) le_rfl) (congrArg (fun z => z.2.1.2.1) h)

theorem sameAssigned (h : retained18 k t x = retained18 k t y) (hj : j+12 ≤ t) (ht : t ≤ 26)
    (r : Ticket) (v : Names n) (i : Fin n) :
    assigned k j r v i x = assigned k j r v i y := by
  have u (a : ℕ) (ha : a ≤ 1) :
      (solo k x).pos () (j+1+a) = (solo k y).pos () (j+1+a) :=
    prior (u:=j+1+a) h (by omega) (by omega)
  simp only [assigned,FrameOf.marker,u 1 le_rfl,
    u (far v.1) (by unfold far; split <;> omega),
    u (Triple.near v.1) (by unfold Triple.near; split <;> omega)]

theorem bookedSame (hj : j+12 ≤ t) (ht : t ≤ 26)
    (r : Ticket) (v : Names n) (a : Bucket n) (l : Fin n) (x y : Ticket)
    (h : retained18 k t x = retained18 k t y) :
    booked k j r v (update a l x) = booked k j r v (update a l y) := by
  have d : tag k ∘ update a l x = tag k ∘ update a l y := by
    funext b
    by_cases eq : b=l
    · subst b; simp only [comp_apply,update_self,sameTag h ht]
    simp only [comp_apply,update_of_ne eq]
  unfold booked
  rw [d]
  apply congrArg Masks.ind
  apply propext
  refine and_congr (forall_congr' (fun b => ?_)) Iff.rfl
  by_cases eq : b=l
  · subst b; simp only [update_self,sameAssigned h hj ht]
  simp only [update_of_ne eq]

theorem bookedRepair (hj : j+12 ≤ t) (ht : t ≤ 26) (hn : n ≤ 28)
    (r : Ticket) (v : Names n) :
    mass (booked k j r v) (fun a => repair t k n a r) ≤
      (1/3700) * ∑ a,booked k j r v a :=
  repair18 (by omega) ht r (fun _ => indNN _) hn (bookedSame hj ht r v)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Later

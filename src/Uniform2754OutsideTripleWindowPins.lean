import Uniform2754OutsideTripleWindowOffer
import Uniform2754OutsideTripleTensorAssignment
import Uniform2754OrdinaryHistoryAdmission
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window
open Finset Contacts Batch Function Tensor Repair
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
variable {k : Fin 3} {t n j : ℕ} {x y : Ticket}

theorem prior (h : retained k t x = retained k t y) {u : ℕ} (l : u ≤ t-10)
    (b : u ≤ 44) : (Event.path k x).site u = (Event.path k y).site u := by
  have init := congrArg Prod.fst h
  have d := congrArg (fun z => z.2.2.1) h
  induction u with
  | zero =>
    have e := congrArg Fin.val init
    exact Fin.ext e
  | succ u ih =>
    have f := congrFun d ⟨u,by omega⟩
    try dsimp only [retained] at f
    rw [if_pos (Or.inl (show u < t-10 by omega)),if_pos (Or.inl (show u < t-10 by omega))] at f
    have dir : (Event.path k x).dir u = (Event.path k y).dir u := f
    rw [Path.follows,Path.follows,ih (by omega) (by omega),dir]

theorem sameTag (h : retained k t x = retained k t y) (hi : t ≤ 23) :
    tag k x = tag k y := by
  have d := congrArg (fun z => z.2.2.1) h
  have endp : (Event.path k x).site (t+21) = (Event.path k y).site (t+21) :=
    congrArg (fun z => z.2.2.2) h
  have later (u : ℕ) (a : t+21 ≤ u) (b : u ≤ 44) :
      (Event.path k x).site u = (Event.path k y).site u := by
    induction u,a using Nat.le_induction with
    | base => exact endp
    | succ u hu ih =>
      have f := congrFun d ⟨u,by omega⟩
      try dsimp only [retained] at f
      rw [if_pos (Or.inr hu),if_pos (Or.inr hu)] at f
      have dir : (Event.path k x).dir u = (Event.path k y).dir u := f
      rw [Path.follows,Path.follows,ih (by omega),dir]
  exact Prod.ext (later 44 (by omega) le_rfl) (congrArg (fun z => z.2.1.2.1) h)

theorem sameAssigned (h : retained k t x = retained k t y) (hj : j+12 ≤ t) (ht : t ≤ 23)
    (r : Ticket) (v : Names n) (i : Fin n) :
    assigned k j r v i x = assigned k j r v i y := by
  have u (a : ℕ) (ha : a ≤ 1) :
      (solo k x).pos () (j+1+a) = (solo k y).pos () (j+1+a) :=
    prior (u:=j+1+a) h (by omega) (by omega)
  simp only [assigned,FrameOf.marker,u 1 le_rfl,
    u (far v.1) (by unfold far; split <;> omega),
    u (Triple.near v.1) (by unfold Triple.near; split <;> omega)]

def booked (k : Fin 3) (j : ℕ) (r : Ticket) (v : Names n) (a : Bucket n) :=
  Masks.ind ((∀ i,assigned k j r v i (a i)) ∧ serves k r (tag k ∘ a))

theorem bookedSame (hj : j+12 ≤ t) (ht : t ≤ 23)
    (r : Ticket) (v : Names n) (a : Bucket n) (l : Fin n) (x y : Ticket)
    (h : retained k t x = retained k t y) :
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

theorem indNN (P : Prop) : 0 ≤ Masks.ind P := ite_nonneg zero_le_one le_rfl

theorem bookedPrice (hj : j+12 ≤ t) (ht : t ≤ 23) (hn : n ≤ 28)
    (r : Ticket) (v : Names n) (i : Fin n) :
    mass (booked k j r v) (fun a => repair t k n a r ∧
      Used (Event.tapes k a) (Event.path k r) (t+1) i) ≤
      1/64 * mass (booked k j r v) (fun a => Used (Event.tapes k a) (Event.path k r) (t+1) i) := by
  apply separatedOffer (by omega) ht r i (fun _ => indNN _) hn
  intro a l _ x y h
  exact bookedSame hj ht r v a l x y h

theorem bookedRepair (hj : j+12 ≤ t) (ht : t ≤ 23) (hn : n ≤ 28)
    (r : Ticket) (v : Names n) :
    mass (booked k j r v) (fun a => repair t k n a r) ≤
      (678/1000000) * ∑ a,booked k j r v a := by
  have nn : ∀ a,0 ≤ booked k j r v a := fun _ => indNN _
  have affordableAll (e : Token) (he : e ∈ tokens) :
      affordable k t r (booked k j r v) e := by
    refine ⟨fun _ => 1/2047,fun _ => by norm_num,?_,?_⟩
    · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      have b : (n:ℚ) ≤ 28 := by exact_mod_cast hn
      linarith only [b]
    intro l
    have lim := ((mem_tokens _).mp he).1
    refine stable (s:=t-10+e.1) (by omega) (by omega) nn ?_
    intro a x y _ h
    exact (bookedSame hj ht r v a l x y (keep h (by omega) (by omega) (by omega))).le
  let P : Budget k t r (booked k j r v) :=
    ⟨fun L => mass (booked k j r v) (realizes k t r L),fun _ => le_rfl,
      fun ok e he => poolRow nn ok (affordableAll e he)⟩
  have h := conditional nn P (by omega) hn
  rw [←emptyHistory k t r (booked k j r v)]
  exact h

#print axioms bookedRepair
#print axioms bookedPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window

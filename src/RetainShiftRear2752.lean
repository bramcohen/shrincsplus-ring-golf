import RetainShiftStep2752

namespace RetainShiftPack2752
open RetainRearFields2752 (positions)
set_option autoImplicit false
set_option maxHeartbeats 1600000

def verify (q z l D : Nat) (big : Bool) (p : Plans) (xs : List (Fin 4)) :=
  xs.all (ready q z l D big p)

def words (q z l D : Nat) (big : Bool) (p : Plans) : List (Fin 4) → Nat
  | [] => 1
  | i::is => combine q z l D big p i (words q z l D big p is)

def Correct (q z l D : Nat) (big : Bool) (p : Plans) (k : Nat) (xs : List (Fin 4)) :=
  verify q z l D big p xs = true →
    Packed D k (words q z l D big p xs) (RetainRearFields2752.fold q z 4 l big xs)

theorem prepend {q z l D a b : Nat} {big : Bool} {p : Plans} {i : Fin 4} {xs : List (Fin 4)}
    (hq : q ≤ 28) (mass : checkMass i.val a b = true)
    (prev : Correct q z l D big p a xs) (keep : Bool) :
    Correct q z l D big p b (if keep then i::xs else xs) := by
  cases keep with
  | false =>
    intro h
    have t := prev h
    have m := budget mass q
    exact ⟨WarmFeedBudget2752.raise t.bounded m.le,m.small,t.supported,t.exactWord⟩
  | true =>
    intro h
    have e : ready q z l D big p i = true ∧ verify q z l D big p xs = true := by
      simpa only [if_true,verify,List.all_cons,Bool.and_eq_true] using h
    exact step hq mass e.1 (prev e.2)

theorem complete (q z l v D : Nat) (big : Bool) (p : Plans) (hq : q ≤ 28) :
    Correct q z l D big p 16211 (positions v) := by
  have a : Correct q z l D big p 1024 [] := fun _ => start D
  unfold positions
  simp only [List.filter_cons,List.filter_nil]
  exact prepend (i := 0) hq first
    (prepend (i := 1) hq second (prepend (i := 2) hq third
      (prepend (i := 3) hq last a (v.testBit 3)) (v.testBit 2)) (v.testBit 1)) (v.testBit 0)

def actual (q l v : Nat) := RetainRearFields2752.count q l (positions v)

def rearCheck (q z l v D : Nat) (big : Bool) (p : Plans) :=
  verify q z (actual q l v) D big p (positions v)

def rearWord (q z l v D : Nat) (big : Bool) (p : Plans) :=
  words q z (actual q l v) D big p (positions v)

theorem rear_eq {q z l v D : Nat} {big : Bool} {p : Plans}
    (hq : q ≤ 28) (ok : rearCheck q z l v D big p = true)
    (n s i : Nat) (hn : n ≤ D) (hs : s ≤ n) (hi : i ≤ n) :
    WarmRead2752.entry (box D) (rearWord q z l v D big p) n s i =
      RetainRearFields2752.rows q z 4 l v big n s i := by
  have h := complete q z (actual q l v) v D big p hq ok
  rw [rearWord,h.exactWord]
  exact WarmRead2752.read_eval
    (WarmFeedBudget2752.small (b:=21) (g:=box D) (D:=D) h.bounded h.small rfl)
    hn s i hs hi (by simp [box, WarmQuadrant2752.axis]; omega) (by simp [box, WarmQuadrant2752.axis]; omega)

end RetainShiftPack2752

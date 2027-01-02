import Uniform2752FrontStream

/-! Carry each routing code through a stable split, retaining the whole key at a leaf. -/
namespace Uniform2752FrontBuckets
open Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveUpperRef
set_option autoImplicit false

variable {α β : Type}

def tag (code : α → Nat) (e : α × β) := (code e.1, e)

def scatter (n : Nat) : List (Nat × α × β) →
    List (Nat × α × β) × List (Nat × α × β)
  | [] => ([], [])
  | e :: es =>
    let out := scatter n es
    if e.1.testBit n then (e :: out.1, out.2) else (out.1, e :: out.2)

theorem scatter_tag (code : α → Nat) (n : Nat) (E : List (α × β)) :
    scatter n (E.map (tag code)) =
      ((E.filter fun e => (code e.1).testBit n).map (tag code),
       (E.filter fun e => !(code e.1).testBit n).map (tag code)) := by
  induction E with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, scatter, ih]
    cases h : (code e.1).testBit n <;> simp [List.filter_cons, tag, h]

variable [BEq α] [LawfulBEq α]

def routed (G : α → List β → Nat) : Nat → List (Nat × α × β) → Nat
  | 0, es => bucketSum (es.map Prod.snd) G
  | _+1, [] => 0
  | n+1, e :: es =>
    let out := scatter n (e :: es)
    routed G n out.1 + routed G n out.2

theorem routed_eq (G : α → List β → Nat) (code : α → Nat)
    (n : Nat) (E : List (α × β)) :
    routed G n (E.map (tag code)) = bucketSum E G := by
  rw [← splitSum_eq (fun j k => (code k).testBit j) G n E]
  induction n generalizing E with
  | zero =>
    have h : (E.map (tag code)).map Prod.snd = E := by
      simp [List.map_map, Function.comp_def, tag]
    rw [routed, h, splitSum]
  | succ n ih =>
    cases E with
    | nil => rfl
    | cons e es =>
      have hs := scatter_tag code n (e :: es)
      rw [List.map_cons] at hs
      rw [List.map_cons, routed, hs, splitSum]
      exact congr (congrArg Nat.add (ih _)) (ih _)

theorem extra_routed (code : BinKey → Nat) (n q r : Nat)
    (caps : List Nat) (i h col : Nat) :
    extraRef q r caps i h col =
      routed (rawG q r caps i h) n ((stream col).map (tag code)) := by
  rw [routed_eq, extra_stream (fun j k => (code k).testBit j) n, splitSum_eq]

#print axioms scatter_tag
#print axioms routed_eq
#print axioms extra_routed

end Uniform2752FrontBuckets

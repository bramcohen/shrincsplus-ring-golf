import ReaderMeasureSwap2752

/-! Direct exchange at matched physical queries. See ReaderMeasureSpace2752. -/
namespace Uniform2752.Reader.Prep.Measure
open ShrincsGolf Alias29.Shortage
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 17000

structure Pairing (S : Type) where
  send : S → Option Query
  slot : Query → Option S
  inverse : ∀ a q, send a = some q ↔ slot q = some a

namespace Pairing
variable {S : Type} (p : Pairing S) (x : S → Ans) (f : Query → Ans)

def write (a : S) : Ans := ((p.send a).map f).getD (x a)
def read (q : Query) : Ans := ((p.slot q).map x).getD 0

theorem hit {a : S} {q : Query} (h : p.send a = some q) : p.write x f a = f q := by
  simp only [write,h,Option.map_some,Option.getD_some]

theorem untouched {a : S} (h : p.send a = none) : p.write x f a = x a := by
  simp [write,h]

theorem lookup {q : Query} (h : (p.slot q).isSome = true) :
    p.read (p.write x f) q = f q := by
  cases e : p.slot q with
  | none => simp [e] at h
  | some a =>
    rw [read,e]
    exact p.hit x f ((p.inverse a q).mpr e)

theorem restore : p.write (p.write x f) (p.read x) = x := by
  funext a
  cases h : p.send a with
  | none => rw [p.untouched _ _ h,p.untouched _ _ h]
  | some q =>
    rw [p.hit _ _ h,read,(p.inverse a q).mp h] <;> rfl

theorem restrict {g : Query → Ans} (eq : ∀ q, (p.slot q).isSome = true → f q = g q) :
    p.write x f = p.write x g := by
  funext a
  cases h : p.send a with
  | none => rw [p.untouched _ _ h,p.untouched _ _ h]
  | some q =>
    rw [p.hit _ _ h,p.hit _ _ h]
    exact eq q (by rw [(p.inverse a q).mp h] <;> rfl)

#print axioms hit
#print axioms untouched
#print axioms lookup
#print axioms restore
#print axioms restrict
end Pairing
end
end Uniform2752.Reader.Prep.Measure

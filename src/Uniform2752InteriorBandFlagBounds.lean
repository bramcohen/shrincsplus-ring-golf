import Uniform2752InteriorBandFlagMask

/-! Keep a scalar upper bound with every encoded vector. See InteriorSlotCost2752.md. -/
namespace Uniform2752InteriorBandRates.Word
open Cache
set_option autoImplicit false

abbrev Bundle := Nat × Nat

def Valid (p : Bundle) (v : Nat → Nat) : Prop :=
  p.1 = encode 8 v ∧ ∀ f, v f ≤ p.2

def join (p q : Bundle) : Bundle := (Nat.add p.1 q.1,Nat.add p.2 q.2)

def shared (x : Nat) : Bundle := (Nat.mul x (lit .full),x)

def term (b i x : Nat) : Bundle := (gate b i x,x)

theorem Valid.join_ok {p q : Bundle} {u v : Nat → Nat} (hp : Valid p u) (hq : Valid q v) :
    Valid (join p q) (fun f => u f + v f) :=
  ⟨by change p.1 + q.1 = _; rw [hp.1,hq.1,plus],fun f => Nat.add_le_add (hp.2 f) (hq.2 f)⟩

theorem shared_ok (x : Nat) : Valid (shared x) (fun _ => x) := by
  refine ⟨?_,fun _ => Nat.le_refl x⟩
  change x * lit .full = _
  rw [lit_eq,times]
  simp [onFlag]

theorem term_ok (b i x : Nat) :
    Valid (term b i x) (fun f => if active b f i then x else 0) := by
  refine ⟨gate_eq b i x,?_⟩
  intro f
  change (if _ then x else 0) ≤ x
  split <;> omega

def tripleTerm (T : Tables) (s b : Nat) : Bundle :=
  let a := Nat.div (Nat.sub s 10) 4
  let p := T.1.getD (Nat.sub s 10) (0,0,0)
  (select b a (Nat.sub a 1) p.1 p.2.1 p.2.2,Nat.add (Nat.add p.1 p.2.1) p.2.2)

theorem tripleTerm_ok (T : Tables) (s b : Nat) :
    Valid (tripleTerm T s b) (fun f => smallShort T s b f) := by
  refine ⟨select_eq _ _ _ _ _ _,?_⟩
  intro f
  let p := T.1.getD (Nat.sub s 10) (0,0,0)
  let a := Nat.div (Nat.sub s 10) 4
  change (if active b f a then (if active b f (Nat.sub a 1) then p.2.2 else p.1)
      else if active b f (Nat.sub a 1) then p.2.1 else 0) ≤ p.1 + p.2.1 + p.2.2
  split <;> split <;> omega

def lateTerm (T : Tables) (s b k : Nat) :=
  let t := Nat.sub s (Nat.add 14 k)
  if Nat.ble (Nat.add 14 k) s then term b (Nat.div t 4) ((T.2.getD t []).getD k 0)
  else shared 0

theorem lateTerm_ok (T : Tables) (s b k : Nat) :
    Valid (lateTerm T s b k) (fun f => smallLong T s b f k) := by
  cases h : Nat.ble (Nat.add 14 k) s
  · simp only [lateTerm,smallLong,h,Bool.false_eq_true,if_false,Bool.false_and]
    exact shared_ok _
  · simp only [lateTerm,smallLong,h,if_true,Bool.true_and]
    exact term_ok _ _ _

#print axioms tripleTerm_ok
#print axioms lateTerm_ok
end Uniform2752InteriorBandRates.Word

import Uniform2752InteriorBandFlagBounds

/-! One packed transport sum with a checked carry bound. See InteriorSlotCost2752.md. -/
namespace Uniform2752InteriorBandRates.Word
open Cache
set_option autoImplicit false

theorem Valid.cast_value {p : Bundle} {u v : Nat → Nat} (hp : Valid p u)
    (e : ∀ f, u f = v f) : Valid p v := by
  rw [← funext e]
  exact hp

def immediate (v : Donors) (b t : Nat) :=
  let r := v.getD t zero10
  term b (Nat.div t 4) (Nat.add (r.getD 0 0) (Nat.mul 3 (r.getD 1 0)))

theorem immediate_ok (v : Donors) (b t : Nat) :
    Valid (immediate v b t) (fun f =>
      let r := smallTake v b f t
      r.getD 0 0 + 3*r.getD 1 0) := by
  unfold immediate
  dsimp only
  apply Valid.cast_value (term_ok _ _ _)
  intro f
  unfold smallTake
  split <;> rfl

def prior (v : Donors) (b s : Nat) :=
  let t := Nat.sub s 11
  if s < 11 then shared 0 else term b (Nat.div t 4) ((v.getD t zero10).getD 1 0)

theorem prior_ok (v : Donors) (b s : Nat) :
    Valid (prior v b s) (fun f =>
      (if s < 11 then zero10 else smallTake v b f (Nat.sub s 11)).getD 1 0) := by
  by_cases h : s < 11
  · simp only [prior,h,if_true]
    exact shared_ok _
  · simp only [prior,h,if_false]
    apply Valid.cast_value (term_ok _ _ _)
    intro f
    unfold smallTake
    split <;> rfl

def combined (T : Tables) (v : Donors) (s b : Nat) :=
  let a := join (immediate v b (Nat.sub s 10)) (prior v b s)
  let q := lateTerm T s b
  let d := join (join (join (shared 0) (q 0)) (q 1)) (q 2)
  join (join a (tripleTerm T s b)) (join (join (join d (q 3)) (q 4)) (q 5))

theorem combined_ok (T : Tables) (v : Donors) (s b : Nat) :
    Valid (combined T v s b) (fun f => scalar T v s b f) := by
  have a := (immediate_ok v b (Nat.sub s 10)).join_ok (prior_ok v b s)
  have q := lateTerm_ok T s b
  have d := (((shared_ok 0).join_ok (q 0)).join_ok (q 1)).join_ok (q 2)
  exact (a.join_ok (tripleTerm_ok T s b)).join_ok (((d.join_ok (q 3)).join_ok (q 4)).join_ok (q 5))

theorem Valid.extract {p : Bundle} {v : Nat → Nat} (hp : Valid p v) (lim : p.2 < radix)
    (f : Nat) (hf : f < 8) : read p.1 f = v f := by
  rw [hp.1]
  exact read_eq 8 v (fun i _ => Nat.lt_of_le_of_lt (hp.2 i) lim) f hf

#print axioms combined_ok
#print axioms Valid.extract
end Uniform2752InteriorBandRates.Word

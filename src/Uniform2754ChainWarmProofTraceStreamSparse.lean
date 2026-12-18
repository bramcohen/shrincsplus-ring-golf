import Uniform2754ChainWarmProofTraceStream

namespace WarmCore.Intake.Light.Stream.Sparse
open Token
set_option exponentiation.threshold 65536

def times (x : Nat) (y : Unit → Nat) := if x=0 then 0 else x*y ()
theorem times_eq (x : Nat) (y : Unit → Nat) : times x y = x*y () := by
  cases x <;> simp [times]

def fold (W : Occupancy) (q a b R k i g F G : Nat) :=
  accumulate (fun c => accumulate (fun C =>
    times (W k i g c F G C) fun _ => a^c *
      ((1+4*R)^C * ((1+2*R)^(c-C) * (a+b*R)^(q-(k+i+g+c)))))
    (min c 1+1)) (q-(k+i+g)+1)

theorem fold_eq (W : Occupancy) (q a b R : Nat) :
    fold W q a b R = foldAge W q a b R := by
  funext k i g F G
  simp only [fold,foldAge,times_eq]

def dotProd (l : Nat) (W A : Sheet) :=
  accumulate (fun n => accumulate (fun t => times (W n t) fun _ => A n t) (n+1)) (l+1)

theorem dot_eq (l : Nat) (W A : Sheet) :
    dotProd l W A = dot l W A := by
  simp only [dotProd,dot,times_eq]

def sample (W : Occupancy) (q a b : Nat) : Samples := fun k i g F G m =>
  let d := a^(q-(k+i+g))
  let ac := Flow.memo (fold W q a b large) k i g F G
  (Bits.part 1024 ac m + (d-1))/d

theorem sample_eq (W : Occupancy) (q a b : Nat) :
    sample W q a b = Flow.sample W q a b := by
  funext k i g F G m
  simp only [sample,Flow.sample,Flow.aged,fold_eq]

def guard (s : Setup) (n : Nat) (W : Occupancy) (l i : Nat) :=
  let a := (Setup.age s.u n).1
  let b := (Setup.age s.u n).2
  (List.range (s.q-l-i+1)).all fun g =>
    (List.range (min i 1+1)).all fun F =>
      (List.range (min g 1+1)).all fun G =>
        decide (fold W s.q a b 1 l i g F G < large) &&
          (decide (9 < l) ||
            decide (dotProd l (entries (sample W s.q a b) l i g F G) (bounds (s.stage n) l) + 2^500 ≤ large))

theorem guard_eq (s : Setup) (n : Nat) (W : Occupancy) :
    limits s n W = (List.range (s.q+1)).all fun l =>
      (List.range (s.q-l+1)).all (fun i => guard s n W l i) := by
  simp only [limits,guards,guard,Flow.enough,dot_eq,sample_eq,fold_eq]

#print axioms guard_eq

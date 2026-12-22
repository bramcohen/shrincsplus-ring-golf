import Uniform2754OrderedGapDot
import Uniform2754OrderedGapSeed
namespace Alias29.PairLite.Replay

def fastPack (bits : Nat) (f : Nat → Nat) :=
  Nat.rec (motive := fun _ => Nat) 0 (fun j v => Nat.add v (Nat.shiftLeft (f j) (Nat.mul bits j)))

def fastDot (bits stride x : Nat) (f : Nat → Nat) :=
  Nat.rec (motive := fun _ => Nat) 0 (fun j v => Nat.add v
    (Nat.mul (Nat.land (Nat.shiftRight x (Nat.mul stride j)) (Nat.sub (Nat.shiftLeft 1 bits) 1))
      (f j)))

def stepHead (D h : Nat) (A : Nat → Nat) (p : Nat) :=
  Nat.casesOn (motive := fun _ => Nat) p (A 0) (fun j =>
    Nat.add (A (Nat.add j 1)) (Book.rounded (Nat.mul (A j) (Nat.mul 32 h)) D))

def steps (D h : Nat) (A : Nat → Nat) :=
  Nat.rec (motive := fun _ => Nat → Nat) A (fun _ v => stepHead D h v)

def fastHeads (D h l n z a : Nat) :=
  steps D (4*l) (steps D l (steps D h first n) z) a

def keyed (n : Nat) (f : Nat → Nat) :=
  Nat.casesOn (motive := fun _ => Nat) (Nat.add n 1) 0 f

def headTable (D h l n z a s m : Nat) :=
  keyed n fun N => keyed z fun Z => keyed a fun A =>
    keyed s fun S => keyed m fun M => fastPack (Nat.mul 256 S) (fastHeads D h l N Z A) M

theorem fastPack_eq (bits : Nat) (f : Nat → Nat) (n : Nat) :
    fastPack bits f n = pack bits f n := by
  induction n with
  | zero => rfl
  | succ j ih =>
    rw [pack,←ih]
    rfl

theorem fastDot_eq (bits stride x : Nat) (f : Nat → Nat) (n : Nat) :
    fastDot bits stride x f n = dot bits stride x f n := by
  induction n with
  | zero => rfl
  | succ j ih =>
    rw [dot,←ih]
    rfl

theorem steps_eq (D h : Nat) (A : Nat → Nat) (n : Nat) :
    steps D h A n = extend D h A n := by
  induction n with
  | zero => rfl
  | succ j ih =>
    rw [extend,←ih]
    funext p
    cases p <;> rfl

theorem fastHeads_eq (D h l n z a : Nat) :
    fastHeads D h l n z a = heads D h l n z a := by
  simp only [fastHeads,heads,steps_eq]

theorem keyed_eq (x : Nat) (f : Nat → Nat) : keyed x f = f x := by rfl

theorem headTable_eq (D h l n z a s m : Nat) :
    headTable D h l n z a s m = pack (256*s) (heads D h l n z a) m := by
  simp only [headTable,keyed_eq,fastPack_eq,fastHeads_eq]
  rfl

#print axioms fastDot_eq
#print axioms headTable_eq
end Alias29.PairLite.Replay

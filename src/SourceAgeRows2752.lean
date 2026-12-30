import SourceAgeClip2752

/-! SourceOldAge2752.md. -/
namespace RetainPacked2752.AgeRows
set_option autoImplicit false
set_option maxHeartbeats 1000000
structure Trio where
  plain : Nat
  single : Nat
  double : Nat

def Trio.read (t : Trio) (E : Nat) := t.plain + E*t.single + E*E*t.double

def Trio.bump (F : Nat) (t u : Trio) : Trio :=
  ⟨F*t.plain+u.plain, F*t.single+u.single, F*t.double+u.double⟩

theorem Trio.read_bump (E F : Nat) (t u : Trio) :
    (bump F t u).read E = F*t.read E + u.read E := by
  simp only [bump,read,Nat.mul_add]
  ac_rfl

structure Mass where
  zero : Nat
  one : Nat
  two : Nat
  three : Nat

def insertAge (B v : Nat) (w : Mass) : Nat → Trio
  | 0 => ⟨w.zero, 0, 0⟩
  | 1 => ⟨B*(w.zero+w.one+w.two+w.three),
          v*(w.one+3*w.two+3*w.three), 0⟩
  | z+2 => ⟨B^(z+2)*(w.zero+w.one+w.two+w.three),
            v*B^(z+1)*(w.one+4*w.two+3*w.three),
            3*v*v*B^z*w.two⟩

def explicitAge (B v E : Nat) (w : Mass) : Nat → Nat
  | 0 => w.zero
  | 1 => B*w.zero + (B+v*E)*w.one + (B+3*v*E)*w.two + (B+3*v*E)*w.three
  | z+2 => B^(z+2)*w.zero + B^(z+1)*(B+v*E)*w.one +
      B^z*(B+3*v*E)*(B+v*E)*w.two + B^(z+1)*(B+3*v*E)*w.three

theorem read_insertAge (B v E : Nat) (w : Mass) (z : Nat) :
    (insertAge B v w z).read E = explicitAge B v E w z := by
  match z with
  | 0 => simp [insertAge,Trio.read,explicitAge]
  | 1 =>
    simp only [insertAge,Trio.read,explicitAge,Nat.mul_add,Nat.add_mul,Nat.mul_zero,Nat.add_zero]
    ac_rfl
  | z+2 =>
    have h : 4*w.two = w.two + 3*w.two := by omega
    simp only [insertAge,Trio.read,explicitAge,h,Nat.pow_succ,Nat.mul_add,Nat.add_mul]
    ac_rfl

def oldest (B v F : Nat) (w : Nat → Mass) : Nat → Trio
  | 0 => insertAge B v (w 0) 0
  | z+1 => Trio.bump F (oldest B v F w z) (insertAge B v (w (z+1)) (z+1))

def literal (B v F E : Nat) (w : Nat → Mass) : Nat → Nat
  | 0 => explicitAge B v E (w 0) 0
  | z+1 => F*literal B v F E w z + explicitAge B v E (w (z+1)) (z+1)

theorem read_oldest (B v F E : Nat) (w : Nat → Mass) (d : Nat) :
    (oldest B v F w d).read E = literal B v F E w d := by
  induction d with
  | zero => rw [oldest, literal, read_insertAge]
  | succ d ih => rw [oldest, literal, Trio.read_bump, read_insertAge, ih]

theorem badge_four (v E H : Nat) :
    1 + v*(4*E+H) = (1+v*(E+H))+3*v*E := by
  rw [Nat.mul_add,Nat.mul_add v E H,
    show v*(4*E) = 4*(v*E) by ac_rfl,Nat.mul_assoc 3]
  omega

theorem badge_two (v E H : Nat) :
    1 + v*(2*E+H) = (1+v*(E+H))+v*E := by
  rw [Nat.mul_add,Nat.mul_add v E H,
    show v*(2*E) = 2*(v*E) by ac_rfl]
  omega

#print axioms Trio
#print axioms Trio.read
#print axioms Trio.bump
#print axioms Trio.read_bump
#print axioms Mass
#print axioms insertAge
#print axioms explicitAge
#print axioms read_insertAge
#print axioms oldest
#print axioms literal
#print axioms read_oldest
#print axioms badge_four
#print axioms badge_two
end RetainPacked2752.AgeRows

import Uniform2754IncompleteSidePlaneRound
import Uniform2754IncompleteSideNumbers
namespace Uniform2754.SideEval.Wide

def upward (a d : Nat) := (a+d-1)/d

theorem upLe {a d v : Nat} (hd : 0 < d) : upward a d ≤ v ↔ a ≤ v*d := by
  rw [upward,←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hd,Nat.succ_mul]
  omega

theorem basicPos (j x p : Nat) : 0 < (base j x p).2 := by
  simp only [base]
  split
  · exact Nat.mul_pos (by decide) (by omega)
  split
  · exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  exact (by decide : 0 < (1000:Nat))

/-- Round the base and the price per return unit separately. -/
theorem costLe {a d p s : Nat} (hd : 0 < d) (hp : 0 < p) (hs : 0 < s)
    (v z u : Nat) (hv : v ≤ z) :
    upward (a * (2048*p+u*1000) * v) (d*2048*p) ≤
      upward (upward (a*s) d * z + upward (1000*a*s) (d*2048*p) * (z*u)) s := by
  have den := Nat.mul_pos (Nat.mul_pos hd (by decide : 0 < 2048)) hp
  have f := (upLe (a := a*s) hd).mp (Nat.le_refl _)
  have g := (upLe (a := 1000*a*s) den).mp (Nat.le_refl _)
  let x := upward (a*s) d * z + upward (1000*a*s) (d*2048*p) * (z*u)
  have y := (upLe (a := x) hs).mp (Nat.le_refl _)
  rw [upLe den]
  refine (Nat.mul_le_mul_left _ hv).trans ?_
  apply le_of_mul_le_mul_right _ hs
  calc
    _ = a*s*(2048*p*z) + 1000*a*s*(z*u) := by ring
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ f) (Nat.mul_le_mul_right _ g)
    _ = x*(d*2048*p) := by unfold x; ring
    _ ≤ _ := Nat.mul_le_mul_right (d*2048*p) y
    _ = upward x s * (d*2048*p) * s := by ring

def rounded (j x p s u z : Nat) :=
  let a := base j x p
  upward (upward (a.1*s) a.2 * z + upward (1000*a.1*s) (a.2*2048*p) * (z*u)) s

theorem feeLe (m L h c p stop b v z s : Nat) (hp : 0 < p) (hs : 0 < s) (hv : v ≤ z) :
    let j := 10-(radius b).log2
    let x := b / radius b / 2
    fee m L h c p stop b v ≤
      if m ≤ j then rounded j x p s (paid L stop j x h 0 c) z else 0 := by
  simp only [fee,rounded]
  split
  · exact costLe (basicPos _ _ _) hp hs _ _ _ hv
  exact le_rfl

theorem baseLimit (j x p : Nat) (hp : 0 < p) :
    1000*(base j x p).1 ≤ 43*(base j x p).2*p := by
  simp only [base]
  split
  · generalize he : max 24 _ = k
    have hk : 24 ≤ k := by omega
    have e := Nat.mul_le_mul_left k hp
    nlinarith
  split
  · let r := 2^(10-j)
    have h : 0 < r := by unfold r; positivity
    have e : max r 24 ≤ 43*r := by omega
    change 1000*(p*max r 24) ≤ 43*(1000*r)*p
    nlinarith [Nat.mul_le_mul_left p e]
  simp only
  omega

theorem coeffLimit {j x p u shift : Nat} (hp : 0 < p) (hi : p ≤ 12)
    (hu : u < 32768) (hs : 15 ≤ shift) :
    let a := base j x p
    let s := 2^shift
    upward (a.1*s) a.2 + upward (1000*a.1*s) (a.2*2048*p) * u ≤ 1024*s := by
  let a := base j x p
  let s := 2^shift
  let d := 2^(shift-15)
  have eq : s = 32768*d := by
    unfold s d
    rw [show (32768:Nat) = 2^15 by decide,←pow_add,Nat.add_sub_of_le hs]
  have lim : 1000*a.1 ≤ 43*a.2*p := baseLimit j x p hp
  have le : a.1 ≤ a.2 := by
    have := Nat.mul_le_mul_left (43*a.2) hi
    omega
  have l : upward (a.1*s) a.2 ≤ s := by
    rw [upLe (basicPos _ _ _),mul_comm s]
    exact Nat.mul_le_mul_right _ le
  have r : upward (1000*a.1*s) (a.2*2048*p) ≤ 1023*d := by
    rw [upLe (Nat.mul_pos (Nat.mul_pos (basicPos _ _ _) (by decide : 0 < 2048)) hp),eq]
    nlinarith [Nat.mul_le_mul_right d lim]
  refine (Nat.add_le_add l (Nat.mul_le_mul r (show u ≤ 32768 by omega))).trans ?_
  change s + _ ≤ 1024*s
  omega

theorem costSize {j x p u shift work z : Nat} (hp : 0 < p) (hi : p ≤ 12)
    (hu : u < 32768) (hs : 15 ≤ shift) (hz : z < 2^work) :
    let a := base j x p
    let s := 2^shift
    upward (a.1*s) a.2 * z + upward (1000*a.1*s) (a.2*2048*p) * (z*u) +
      (s-1) < 2^(work+10+shift) := by
  dsimp only
  rw [mul_comm z u,←mul_assoc _ u z,←add_mul]
  have h := Nat.mul_le_mul_right z (coeffLimit hp hi hu hs (j := j) (x := x))
  refine lt_of_le_of_lt (Nat.add_le_add_right h _) ?_
  rw [pow_add,pow_add]
  have r := Nat.mul_le_mul_left (1024*2^shift) (show z+1 ≤ 2^work from hz)
  have pos : 0 < (2:Nat)^shift := by positivity
  have h' : 2^shift - 1 < 1024*2^shift := by omega
  calc
    _ < 1024*2^shift*z + 1024*2^shift := Nat.add_lt_add_left h' _
    _ = 1024*2^shift*(z+1) := (Nat.mul_succ _ _).symm
    _ ≤ 1024*2^shift*2^work := r
    _ = 2^work * 2^10 * 2^shift := by ring

#print axioms costSize

#print axioms feeLe
#print axioms baseLimit
#print axioms costLe
end Uniform2754.SideEval.Wide

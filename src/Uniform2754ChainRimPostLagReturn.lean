import Uniform2754OutsideTripleRepairProbe
import Uniform2754OutsideTriplePhysicalDelay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag
open Finset Contacts Cover Batch Paths Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 8500000
set_option maxRecDepth 20000

def Exception (c x d : ℕ) :=
  (d=c ∧ x=2^c) ∨ (c<d ∧ d=9 ∧ x=0) ∨ (d<c ∧ c=9 ∧ x<2^(8-d))

private theorem lift {x z h y : ℕ} (le : x*(h*2)+z < 2049) (small : h ≤ 1024)
    (land : ((1024+x)*(h*2)+z)%2049 = y) :
    (x*(h*2)+z = y+h) ∨ (x*(h*2)+z+2049 = y+h) := by
  have lim : y < 2049 := land ▸ Nat.mod_lt _ (by decide)
  have pair : (y+h)%2049 = x*(h*2)+z := by
    rw [←land,Nat.mod_add_mod,show (1024+x)*(h*2)+z+h=x*(h*2)+z+h*2049 by ring,
        Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt le]
  by_cases v : y+h<2049
  · rw [Nat.mod_eq_of_lt v] at pair;omega
  rw [Nat.mod_eq_sub_mod (by omega : 2049 ≤ y+h),Nat.mod_eq_of_lt (by omega)] at pair
  omega

private theorem forward {c x d y z : ℕ}
    (hc : c≤9) (hx : x ≤ 2^c) (hd : d≤9) (cd : c≤d)
    (hz : z < 2^(d-c)) (land : ((1024+x)*2^(d-c)+z)%2049 = y) :
    (alternate d y → Exception c x d) ∧
    (2^d ≤ y → y < 2^(d+1) → c<d ∧ x=2^c) := by
  unfold alternate Exception
  by_cases eq : c=d
  · subst d
    interval_cases c <;> norm_num at * <;> rw [Nat.mod_eq_of_lt (by omega)] at land <;> omega
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d-c ≠ 0)
  rw [ha,pow_succ] at land hz
  have lim : (x+1)*(2^a*2) ≤ 1024 := by
    rw [add_mul,one_mul]
    have l := Nat.mul_le_mul_right (2^a*2) hx
    rw [←pow_succ,←pow_add,show c+(a+1)=d by omega,pow_succ _ a] at l
    have u : 2^d ≤ 512 := (Nat.pow_le_pow_right (by decide : 0<2) hd).trans (by decide)
    have v : 2^a ≤ 256 := (Nat.pow_le_pow_right (by decide : 0<2) (show a≤8 by omega)).trans (by decide)
    omega
  rw [add_mul,one_mul] at lim
  have h := lift (by omega : x*(2^a*2)+z < 2049) (by omega) land
  clear land
  have align : 2^c*(2^a*2)=2^d := by rw [←pow_succ,←pow_add,show c+(a+1)=d by omega]
  have upper : 2^d ≤ 512 := (Nat.pow_le_pow_right (by decide : 0<2) hd).trans (by decide)
  rw [pow_succ]
  constructor
  · intro h'
    have h9 : d=9 := by
      by_contra ne
      have small : 2^d ≤ 256 := (Nat.pow_le_pow_right (by decide : 0<2) (show d≤8 by omega)).trans (by decide)
      omega
    have zero : x=0 := by
      by_contra ne
      have lower := Nat.mul_le_mul_right (2^a*2) (by omega : 1≤x)
      rw [one_mul] at lower
      omega
    exact Or.inr (Or.inl ⟨by omega,h9,zero⟩)
  intro low high
  have unit : 0 < 2^a := by positivity
  by_contra ne
  have g := Nat.mul_le_mul_right (2^a*2) (show x+1≤2^c by omega)
  rw [add_mul,one_mul,align] at g
  omega

private theorem backward {c x d y z : ℕ}
    (hc : c≤9) (hx : x ≤ 2^c) (hd : d≤9) (cd : d<c)
    (hz : z < 2^(c-d)) (land : (y*2^(c-d)+z)%2049 = 1024+x) :
    (alternate d y → Exception c x d ∧ y=1024+2^(d+1)) ∧
    (2^d ≤ y → y < 2^(d+1) → False) := by
  unfold alternate Exception
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c-d ≠ 0)
  rw [ha,pow_succ] at land hz
  have align : 2^d*(2^a*2)=2^c := by rw [←pow_succ,←pow_add,show d+(a+1)=c by omega]
  have upper : 2^c ≤ 512 := (Nat.pow_le_pow_right (by decide : 0<2) hc).trans (by decide)
  have small : 2^a ≤ 256 := (Nat.pow_le_pow_right (by decide : 0<2) (show a≤8 by omega)).trans (by decide)
  rw [pow_succ]
  constructor
  · intro win
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1024 ≤ y)
    have g := Nat.mul_le_mul_right (2^a*2) (show u≤2^d*2 by omega)
    rw [mul_right_comm,align] at g
    have h := lift (by omega : u*(2^a*2)+z < 2049) (by omega) land
    clear land
    have lim : 0 < 2^a := by positivity
    have g9 : c=9 := by
      by_contra ne
      have small' : 2^c ≤ 256 := (Nat.pow_le_pow_right (by decide : 0<2) (show c≤8 by omega)).trans (by decide)
      omega
    have exactEnd : u=2^d*2 := by
      by_contra ne
      have b := Nat.mul_le_mul_right (2^a*2) (show u+1≤2^d*2 by omega)
      rw [add_mul,one_mul,mul_right_comm (2^d) 2,align] at b
      omega
    exact ⟨Or.inr (Or.inr ⟨cd,g9,by rw [show 8-d=a by omega];omega⟩),by omega⟩
  intro _ hi
  have g := Nat.mul_le_mul_right (2^a*2) (show y+1 ≤ 2^d*2 by omega)
  rw [add_mul,one_mul,mul_right_comm (2^d) 2,align] at g
  rw [Nat.mod_eq_of_lt (by omega)] at land
  omega

variable {k : Fin 3} {j d y : ℕ} {e : Token} {a r : Ticket}

theorem windowCases (tok : e ∈ tokens) (hit : At k j r e a) (hd : d ≤ 9)
    (hw : window d y)
    (stop : (firstFrame k r j).atSite d ((Event.path k a).site (j+1+d)) y) :
    (alternate d y → Exception e.1 e.2 d ∧ (d<e.1 → y=1024+2^(d+1))) ∧
    (2^d ≤ y → y < 2^(d+1) → e.1<d ∧ e.2=2^e.1) := by
  obtain ⟨hc,hx⟩ := (mem_tokens _).mp tok
  have h := hit.2.2
  have hy : y < 2049 := by
    have le : 2^d ≤ 512 := (Nat.pow_le_pow_right (by decide : 0<2) hd).trans (by decide)
    unfold window at hw
    rw [pow_succ] at hw
    omega
  by_cases cd : e.1 ≤ d
  · have land := landing (y:=y) (n:=d-e.1) h
      (by rw [show e.1+(d-e.1)=d by omega,show j+1+e.1+(d-e.1)=j+1+d by omega];exact stop) hy
    have h1 := forward (by omega : e.1≤9) hx hd cd (index ..).isLt land
    exact ⟨fun s => ⟨h1.1 s,fun _ => by omega⟩,h1.2⟩
  have ey : 1024+e.2<2049 := by
    have le : 2^e.1 ≤ 512 := (Nat.pow_le_pow_right (by decide : 0<2)
      (show e.1 ≤ 9 by omega)).trans (by decide)
    omega
  have land := landing (y:=1024+e.2) (n:=e.1-d) stop
    (by rw [show d+(e.1-d)=e.1 by omega,show j+1+d+(e.1-d)=j+1+e.1 by omega];exact h) ey
  have h1 := backward (by omega : e.1≤9) hx hd (by omega : d<e.1) (index ..).isLt land
  exact ⟨fun s => ⟨(h1.1 s).1,fun _ => (h1.1 s).2⟩,fun l hi => (h1.2 l hi).elim⟩

theorem demandCases (tok : e ∈ tokens) (hit : At k j r e a)
    (lo : 1 ≤ d) (hd : d ≤ 9) (ask : Demand (Event.path k a) (Event.path k r) (j+1+d)) :
    Exception e.1 e.2 d := by
  obtain ⟨y,hw,stop⟩ := demandAlternate (anchor k r j) lo ask
  exact ((windowCases tok hit hd (Or.inr hw) stop).1 hw).1

def visits (k : Fin 3) (j : ℕ) (r a : Ticket) (d : ℕ) :=
  ∃ y, alternate d y ∧ (firstFrame k r j).atSite d ((Event.path k a).site (j+1+d)) y

theorem usedVisit (u : Used (unitTape (Event.path k a)) (Event.path k r) (j+1+d) ()) :
    visits k j r a d := by
  generalize hf : firstFrame k r j = f
  have h := anchor k r j
  unfold visits
  rw [hf] at h ⊢
  have l : AliasSite ((Event.path k a).site (j+1+d)) ((Event.path k r).site (j+1+d)) :=
    usedAlias _ _ u
  obtain ⟨x,m,n,e⟩ := cone h d
  have g : f.atSite d ((Event.path k a).site (j+1+d)) (↑(x+1024:ℕ)) ∨
      f.atSite d ((Event.path k a).site (j+1+d)) (↑(x+1025:ℕ)) := by
    cases z : f.reverse <;> simp [AliasSite,FrameOf.atSite,Geometry.same,orient,z] at l e ⊢ <;> omega
  rcases g with g|g
  · exact ⟨x+1024,by unfold alternate;omega,g⟩
  exact ⟨x+1025,by unfold alternate;omega,g⟩

theorem uniqueVisit {b : ℕ} (tok : e ∈ tokens) (hit : At k j r e a)
    (hd : d ≤ 9) (hb : b ≤ 9) (v : visits k j r a d) (u : visits k j r a b) :
    d=b := by
  wlog db : d < b generalizing d b
  · by_cases q : d=b
    · exact q
    exact (this hb hd u v (by omega)).symm
  obtain ⟨x,fx,sx⟩ := v
  obtain ⟨y,fy,sy⟩ := u
  obtain ⟨hx,ex⟩ := (windowCases tok hit hd (Or.inr fx) sx).1 fx
  obtain ⟨hy,ey⟩ := (windowCases tok hit hb (Or.inr fy) sy).1 fy
  have pos : 0 < 2^e.1 := by positivity
  have small : b < e.1 := by
    unfold Exception at hx hy
    have p : 2^(8-d) ≤ 2^8 := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
    by_cases z : e.1 = 9
    · rw [z] at hx hy ⊢
      norm_num at hx hy p
      omega
    omega
  have hi := (mem_tokens _).mp tok
  specialize ex (by omega)
  specialize ey small
  subst x y
  have lim : 2^(b+1) ≤ 512 := (Nat.pow_le_pow_right (by decide : 0<2)
      (show b+1≤9 by omega)).trans (by decide)
  have z := landing (y:=1024+2^(b+1)) (n:=(b+1)-(d+1)) sx
    (by rw [show d+(b+1-(d+1))=b by omega,show j+1+d+(b+1-(d+1))=j+1+b by omega];exact sy)
    (by omega)
  have test := (forward (c:=d+1) (x:=2^(d+1)) (d:=b+1) (by omega)
    le_rfl (by omega) (by omega) (index ..).isLt z).1
      (by unfold alternate;rw [pow_succ _ (b+1)];omega)
  have pos' : 0 < 2^(d+1) := by positivity
  unfold Exception at test
  omega

#print axioms uniqueVisit

#print axioms demandCases
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag

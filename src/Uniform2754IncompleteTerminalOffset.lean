import Uniform2754IncompleteTerminalContact
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
variable {c d j : ℕ} {x : Ticket} {v : Role} {y : ℤ}

def offset (rev : Bool) (d : ℕ) (q y : ℤ) :=
  if rev then size d * (q+1) - y else size d*q+y

theorem interval (rev : Bool) {q : ℤ} (l : 0 ≤ q) (u : q < size c)
    (a : 0 ≤ y) (b : y ≤ size d) :
    0 ≤ offset rev d q y ∧ offset rev d q y ≤ size (c+d) := by
  rw [size_add,mul_comm]
  have z := Int.mul_nonneg (show 0 ≤ size d by have := size_pos d;omega) l
  have w := Int.mul_le_mul_of_nonneg_left (show q+1 ≤ size c by omega) (show 0 ≤ size d by have := size_pos d;omega)
  rw [mul_add,mul_one] at w
  unfold offset
  rw [mul_add,mul_one]
  split <;> omega

theorem translate {s u p : Site} {rev : Bool} {q : ℤ}
    (m : Geometry.same (size c*s.val + q) u.val)
    (a : (FrameOf.mk u rev).atSite d p (1024+y)) :
    (FrameOf.mk s false).atSite (c+d) p (1024 + offset rev d q y) := by
  have scaled : Geometry.same (size d * (size c*s.val + q)) (size d*u.val) := by
    unfold Geometry.same at *
    rw [Int.mul_emod,m,←Int.mul_emod]
  rw [mul_add,←mul_assoc,mul_comm (size d) (size c)] at scaled
  unfold Geometry.same at scaled
  cases rev <;>
    simp only [FrameOf.atSite,orient,Geometry.same,Bool.false_eq_true,if_false,if_true,
      size_add,mul_assoc,offset,mul_add,mul_one] at a ⊢ <;>
    rw [mul_assoc] at scaled <;> omega

theorem repairRole (lo : 36 ≤ B) (lj : B ≤ j) (hd : j+1+d ≤ 45)
    (z : contact k B r x v) (m : Partial.markAt (Event.path k x) (Event.path k r) j d y) :
    ∃ q : ℤ, 0 ≤ q ∧ q < size (j+1-B) ∧
      Geometry.same (size (j+1-B)*((Event.path k r).site B).val+q)
        (Sibling (Event.path k r) j).val ∧
      v = ⟨j+1-B+d,1024+offset (!(Event.path k r).dir j) d q y,
        readBits x (j+1+d) (46-(j+1+d))⟩ := by
  obtain ⟨q,a,b,w⟩ := next (b:= !((Event.path k r).dir j)) lj (primaryReach k r lj)
  have eq : B+(j+1-B+d) = j+1+d := by omega
  have range := interval (!(Event.path k r).dir j) a b m.1 m.2.1
  refine ⟨q,a,b,w,?_⟩
  have atS := translate (s:=(Event.path k r).site B) (u:=Sibling (Event.path k r) j)
    (p:=(Event.path k x).site (j+1+d)) (rev:= !((Event.path k r).dir j)) w m.2.2
  have t := exactRole lo z (i:=j+1-B+d) (y:=1024+offset (!(Event.path k r).dir j) d q y)
    (by omega) (Or.inr ⟨by omega,by omega⟩) (by rw [eq];exact atS)
  rwa [eq] at t

#print axioms repairRole
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

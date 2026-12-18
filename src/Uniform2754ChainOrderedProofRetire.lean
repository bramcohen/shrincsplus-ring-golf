import Uniform2754ChainOrderedProofForward
import Uniform2754ChainOrderedProofReverse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Cover
variable {a w : Contacts.Path} {f : FrameOf} {t g i y d : ℕ} {bitX : Bool}

theorem tracked (base : f.atSite 0 (w.site t) 1) (n : ℕ) (dir : f.turnBit (w.dir (t+n)) = true)
    (h : n < i) : ∃ x : ℕ, 2^i+2^(i-(n+1)) ≤ x ∧ x < 2^(i+1) ∧ f.atSite i (w.site (t+i)) x := by
  induction i with
  | zero => omega
  | succ l ih =>
    by_cases he : n=l
    · subst l
      obtain ⟨x,xl,xu,xp⟩ := cone base n
      have q := f.stepSite xp (f.turnBit (w.dir (t+n)))
      rw [unturn,←w.follows,Nat.add_assoc t,dir] at q
      refine ⟨2*x+1,?_,?_,?_⟩
      · rw [Nat.sub_self,pow_zero,pow_succ]; omega
      · rw [pow_succ _ (n+1)]; omega
      · push_cast; simpa using q
    obtain ⟨x,xl,xu,xp⟩ := ih (by omega)
    have q := f.stepSite xp (f.turnBit (w.dir (t+l)))
    rw [unturn,←w.follows,Nat.add_assoc t] at q
    let b := (f.turnBit (w.dir (t+l))).toNat
    have bh : b ≤ 1 := by unfold b;cases f.turnBit (w.dir (t+l)) <;> decide
    refine ⟨2*x+b,?_,?_,?_⟩
    · rw [show l+1-(n+1)=l-(n+1)+1 by omega,pow_succ,pow_succ]; omega
    · rw [pow_succ _ (l+1)]; omega
    · push_cast; exact q

theorem retire (a0 : f.atSite g (a.site (t+g)) (↑(1024+2^g:ℕ))) (u : g ≤ 8)
    (b : f.atSite 0 (w.site t) 1) (n : ℕ) (ha : n < g) (h : i < 10)
    (dir : f.turnBit (w.dir (t+n))=true) :
    _root_.Short2755.Primary.RootGame.Alias29.step (a.site (t+i)) bitX ≠ Sibling w (t+i) := by
  intro hit
  have helper (x : ℕ) (xl : 2^i ≤ x) (xu : x < 2^(i+1)) (xp : f.atSite i (w.site (t+i)) x) :
      g ≤ i ∧ 2*x < 2^(i+1)+2^(i-g) := by
    let v := f.turnBit (!(w.dir (t+i)))
    have vh : v.toNat ≤ 1 := by cases v <;> decide
    have s := f.stepSite xp (f.turnBit (!(w.dir (t+i))))
    unfold Sibling at hit
    rw [unturn,←hit] at s
    have e : f.atSite (i+1) (_root_.Short2755.Primary.RootGame.Alias29.step (a.site (t+i)) bitX)
        (↑(2*x+v.toNat:ℕ)) := by push_cast;exact s
    have low : 2^(i+1) ≤ 2*x+v.toNat := by rw [pow_succ]; omega
    have high : 2*x+v.toNat < 2^(i+2) := by rw [pow_succ _ (i+1)];omega
    have gi : g ≤ i := by by_contra bad; exact earlier a0 (by omega) u e low high
    exact ⟨gi,lt_of_le_of_lt (by omega) (later a0 gi h e high)⟩
  obtain ⟨x,xl,xu,xp⟩ := cone b i
  have gi := (helper x xl xu xp).1
  obtain ⟨y,yl,yu,yp⟩ := tracked b n dir (by omega : n < i)
  have o := (helper y ((Nat.le_add_right _ _).trans yl) yu yp).2
  have pos := Nat.zero_le (2^(i-(n+1)))
  have := Nat.pow_le_pow_right (by decide : 0<2) (show i-g ≤ i-(n+1) by omega)
  rw [pow_succ] at o
  omega
#print axioms retire
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

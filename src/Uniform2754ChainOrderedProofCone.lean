import Uniform2754ChainOrderedProofRetire
import Uniform2754ChainOrderedProofLaw
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Cover
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {a w : Contacts.Path} {f : FrameOf} {t g i y d : ℕ} {bitX : Bool}

abbrev move := _root_.Short2755.Primary.RootGame.Alias29.step

/-- At height h an owner at generation g cannot affect a point in the
target cone outside its initial interval of width 2^(h-g-1). -/
theorem noChild (a0 : f.atSite g (a.site (t+g)) (↑(1024+2^g:ℕ))) (u : g ≤ 8)
    (h : i < 10) (p : f.atSite (i+1) (move (a.site (t+i)) bitX) y)
    (l : 2^(i+1) ≤ y) (r : y < 2^(i+2)) (q : 2^(i+1)+2^(i-g) ≤ y) : False := by
  by_cases e : i < g
  · exact earlier a0 e u p l r
  exact (not_lt_of_ge q) (later a0 (by omega) h p r)

def away (f : FrameOf) (n i : ℕ) (p : Site) :=
  ∃ y : ℕ, 2^(i+1)+2^(i-n) ≤ y ∧ y < 2^(i+2) ∧ f.atSite (i+1) p y

theorem away.notChild {p : Site} {n : ℕ} (c : away f n i p)
    (a0 : f.atSite g (a.site (t+g)) (↑(1024+2^g:ℕ))) (u : g ≤ 8)
    (h : i < 10) (ng : n < g) : move (a.site (t+i)) bitX ≠ p := by
  rintro rfl
  obtain ⟨z,l,r,s⟩ := c
  exact noChild a0 u h s ((Nat.le_add_right ..).trans l) r
    ((Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0<2) (by omega)) _).trans l)

theorem away.descend {p : Site} {n : ℕ} (c : away f n i p) (ni : n ≤ i) (b : Bool) :
    away f n (i+1) (move p b) := by
  obtain ⟨z,l,r,s⟩ := c
  have q := f.stepSite s (f.turnBit b)
  rw [unturn] at q
  have v : (f.turnBit b).toNat ≤ 1 := by cases f.turnBit b <;> decide
  refine ⟨2*z+(f.turnBit b).toNat,?_,?_,by push_cast;exact q⟩
  · rw [show i+1-n=i-n+1 by omega,pow_succ _ (i+1),pow_succ _ (i-n)]
    omega
  rw [pow_succ _ (i+2)]
  omega

theorem deferred {n : ℕ} (base : f.atSite 0 (w.site t) 1)
    (dir : f.turnBit (w.dir (t+n))=true) (h : n < i) :
    away f n i (Sibling w (t+i)) := by
  obtain ⟨x,l,r,s⟩ := tracked base n dir h
  have q := f.stepSite s (f.turnBit (!(w.dir (t+i))))
  rw [unturn] at q
  let b := f.turnBit (!(w.dir (t+i)))
  have v : b.toNat ≤ 1 := by cases b <;> decide
  refine ⟨2*x+b.toNat,?_,?_,by push_cast;exact q⟩
  · rw [show i-n=i-(n+1)+1 by omega,pow_succ,pow_succ]
    omega
  rw [pow_succ _ (i+1)]
  omega
#print axioms deferred
#print axioms away.descend
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

import Uniform2754HighSourceOrderedEventOrdResetLog
import Uniform2754OrdinaryHistoryWindow

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

namespace Reset
variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop) (z : Ticket)

open Reentry.Ordinary2754.Triple DepartedGeo

theorem position (j d : ℕ) (v : ℤ) (hd : d ≤ 6) (hl : 0 ≤ v) (hv : v ≤ 2^d) :
    ∃ e : ℤ, ((897 ≤ e ∧ e ≤ 1024) ∨ (-1024 ≤ e ∧ e ≤ -897)) ∧
      ∀ y, occupied k x j (d,v) y →
        ∃ q : ℤ, off (Event.path k y).site (Event.path k x).site (j+1+d) = e+2049*q := by
  let f := firstFrame k x j
  let p := Event.path k x
  let Z := 2^d + encode d (turned f p (j+1) d)
  have ht : f.atSite d (p.site (j+1+d)) Z := by
    simpa only [Z,p,f,zero_add,one_mul] using
      Reentry.Ordinary2754.Triple.flight (x := 1) (anchor k x j) d
  have hp : 2^d ≤ (64 : ℕ) := Nat.pow_le_pow_right (by decide) hd
  have hq : v ≤ ((2^d : ℕ) : ℤ) := by simpa using hv
  have hn := small d (turned f p (j+1) d)
  have he : 897 ≤ 1024+v-Z ∧ 1024+v-Z ≤ 1024 := by unfold Z; omega
  let e := if f.reverse then -(1024+v-Z) else 1024+v-Z
  refine ⟨e,by unfold e; split <;> omega,?_⟩
  intro y hy
  change f.atSite d ((Event.path k y).site (j+1+d)) (1024+v) at hy
  unfold FrameOf.atSite Geometry.same Geometry.orient at ht hy
  unfold off
  change ∃ q : ℤ, ((Event.path k y).site (j+1+d)).val - ((p.site (j+1+d)).val : ℤ) = e+2049*q
  refine ⟨(((Event.path k y).site (j+1+d)).val - ((p.site (j+1+d)).val : ℤ) - e)/2049,?_⟩
  cases hf : f.reverse <;> simp only [e,hf,Bool.false_eq_true,if_false,if_true] at * <;> omega

#print axioms position
end Reset
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

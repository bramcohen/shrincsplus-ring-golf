import Uniform2754HighSourceJointStart
import Uniform2754HighSourceJointResult
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Contacts Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2400000
def relative (f : FrameOf) (d : ℕ) (r : Site) :=
  orient f.reverse f.site.val r.val d

theorem atParent {f : FrameOf} {d : ℕ} {r a : Site} {c : Bool}
    (g : cone (size d) (relative f d a)) (e : Pair r (step a c)) :
    aimed (relative f d r) d := by
  by_cases eq : r=a
  · subst r;exact .inl g
  obtain ⟨y,l,u,h⟩ := g
  have m : f.atSite d a y := h.symm
  have b : f.turnBit (f.turnBit c)=c := by unfold FrameOf.turnBit;cases f.reverse <;> simp
  obtain ⟨z,q⟩ : ∃ z, step r z=step a c := by
    rcases e with e|e
    · exact ⟨false,e.symm⟩
    exact ⟨true,e.symm⟩
  have w := f.otherSite m (f.turnBit c) z eq (by rw [b];exact q)
  have k := bitNat (f.turnBit c)
  unfold bit at k
  exact .inr ⟨y+(f.turnBit c).toNat,by omega,by omega,w.symm⟩

theorem along {f : FrameOf} {j : ℕ} {a : Site} (g : cone (size j) (relative f j a)) (c : Bool) :
    cone (size (j+1)) (relative f (j+1) (step a c)) := by
  obtain ⟨y,l,u,h⟩ := g
  have m : f.atSite j a y := h.symm
  have b : f.turnBit (f.turnBit c)=c := by unfold FrameOf.turnBit;cases f.reverse <;> simp
  have w := f.stepSite m (f.turnBit c)
  rw [b] at w
  have k := bitNat (f.turnBit c)
  unfold bit at k
  rw [size_succ]
  exact ⟨2*y+(f.turnBit c).toNat,by omega,by omega,w.symm⟩

theorem aimedRole (s : Shape) (k : Fin 3) (x : Ticket) (i d : ℕ) {r : Site} {c : Bool}
    (lo : 2≤d) (hi : i+1+d≤44)
    (e : Pair r (step ((Event.path k x).site (i+1+d)) c)) :
    Role (starts s (firstFrame k x i) k (i+1)) d r := by
  apply startRole s _ k _ lo hi
  intro _
  obtain ⟨z,l,u,m⟩ := Deck.targetBand k x i d
  exact atParent ⟨z,l,u,m.symm⟩ e
#print axioms aimedRole
#print axioms fixedRoles
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return

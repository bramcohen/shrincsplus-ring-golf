import Uniform2754ChainRepairPaid
import Alias29PinTerminal
import Uniform2754ChainRepairChart
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

private theorem chainReach {x y z : ℤ} {m n : ℕ}
    (a : Geometry.reaches x m y) (b : Geometry.reaches y n z) : Geometry.reaches x (m+n) z := by
  induction n generalizing z with
  | zero =>
    obtain ⟨v,l,u,e⟩ := a
    exact ⟨v,l,u,Eq.trans e (zeroReach b)⟩
  | succ n ih =>
    obtain ⟨v,d,t,c,e⟩ := oneStep.mp b
    exact oneStep.mpr ⟨v,d,ih t,c,e⟩

namespace Plan
open PhysicalRanks Paired
variable {b : Bucket n}
def awake36 (k : Fin 3) (x : Ticket) (b : Bucket n) (i : Fin n) :=
    ∃ d : Fin 8, Reentry.event (Event.path k (b i)) (Event.path k x) (36+d.val) ≠ .silent

def selected36 (k : Fin 3) (x : Ticket) (b : Bucket n) (l : Rows (Fin n))
    (f : Fin 4 → Fin n) (i : Fin n) :=
    awake36 k x b i ∨ (∃ d, ∃ m∈l d,m.key=i) ∨ ∃ d,f d=i

def pinned36 (k : Fin 3) (x : Ticket) (b : Bucket n) (T : Finset (Fin n)) :=
  ∃ l : Rows (Fin n), ∃ f : Fin 4 → Fin n,
    exactRows (Event.path k ∘ b) (Event.path k x) (Wide.Repair.ranks b x) l ∧
    (∀ d, Masks.supplies (Event.terminal k (b (f d))) (Event.terminal k x) d) ∧
    T = univ.filter (selected36 k x b l f)

theorem anchor (h : Event.regular k b x) :
    ∃ T : Finset (Fin n),T.Nonempty ∧ pinned36 k x b T := by
  have get (d : Fin 4) : ∃ i,Masks.supplies (Event.terminal k (b i)) (Event.terminal k x) d :=
    (Masks.splitGuard _ _).mp h.2 d
  choose f good using get
  have yes (i : Fin 8) : Joined (paths (Event.path k ∘ b)) (45-(36+i.val)) (36+i.val+1)
      (Sibling (Event.path k x) (36+i.val)) ∨
      covered (Event.path k x) (Event.path k ∘ b) (Wide.Repair.ranks b x) (36+i.val) := by
    rcases h.1 (36+i.val) (by omega) with j|m
    · exact Or.inl j
    exact Or.inr (Or.inr m)
  obtain ⟨l,e⟩ := visitRows yes
  exact ⟨_,⟨f 0,mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inr ⟨0,rfl⟩)⟩⟩,l,f,e,good,rfl⟩

theorem lateStamp (l : B≤36) {d : Fin 8} (h : outerAt a w 36 d.val) : visible B w a := by
  obtain ⟨j,hj,g,x,b,hx,_,u⟩ := h
  let i := 36+d.val
  let f := Reentry.Partial.frame w i
  let c := if f.reverse then size j-1-x else x
  let y := size j * (f.site.val : ℤ) + c
  let z : Site := ⟨(y%2049).toNat,by omega⟩
  have hv := size_pos j
  have e₁ : Geometry.reaches (w.site B).val (i+1-B) f.site.val :=
    next (w:=w) (s:=w.site i) (b:= !(w.dir i)) (by unfold i;omega)
      (by simpa only [Nat.add_sub_of_le (show B ≤ i by unfold i;omega)] using
        tapeReach w.site w.dir w.follows B (i-B))
  have e₂ : Geometry.reaches f.site.val j z.val := by
    refine ⟨c,?_,?_,?_⟩
    · unfold c;split <;> omega
    · unfold c;split <;> omega
    change Geometry.same y ((y%2049).toNat:ℤ)
    unfold Geometry.same;omega
  refine Or.inr ⟨i+1+j,by unfold i;omega,by unfold i;omega,z,?_,?_⟩
  · rw [show i+1+j-B=i+1-B+j by unfold i;omega]
    exact chainReach e₁ e₂
  change f.atSite j (a.site (i+1+j)) (1024+x) at u
  cases r : f.reverse
  · left
    simp only [z,y,c,FrameOf.atSite,Geometry.orient,r,Bool.false_eq_true,if_false,Geometry.same] at u ⊢
    omega
  · right
    simp only [z,y,c,FrameOf.atSite,Geometry.orient,r,if_true,Geometry.same] at u ⊢
    omega

theorem captured {T : Finset (Fin n)} (h : pinned36 k x b T) (l : B≤36) (i : Fin n) (m : i∈T) :
    visible B (Event.path k x) (Event.path k (b i)) := by
  obtain ⟨L,f,e,y,rfl⟩ := h
  rcases (mem_filter.mp m).2 with ⟨d,c⟩|⟨d,t,v,rfl⟩|⟨d,rfl⟩
  · by_contra bad
    have neq : (Event.path k (b i)).site (36+d.val) ≠ (Event.path k x).site (36+d.val) :=
      fun p => bad (together (by omega) (by omega) p)
    have diff (a u) : step ((Event.path k (b i)).site (36+d.val)) a ≠
        step ((Event.path k x).site (36+d.val)) u :=
      fun p => bad (localHit (by omega) (by omega) (aliasNeeded neq p))
    exact c (by simp [Reentry.event,emit,neq,diff])
  · rcases e d with a|a
    · rw [a.2] at v;contradiction
    exact lateStamp l (lastMark a.2 v)
  exact byProbe (by omega) (q:=.last d) trivial (y d)
#print axioms captured
#print axioms anchor
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

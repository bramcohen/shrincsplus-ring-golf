import Uniform2754OutsideTripleEdgeLoose
import Uniform2754OutsideTripleEdgeSeven
import Uniform2754OutsideTripleEdgeRefresh
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
open Contacts Batch Finset Uniform2754.HighSource Cover Terminal
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 18000
variable {k : Fin 3} {n i h N : ℕ} {x : Ticket} {H : Fin n → Ticket → Prop}

theorem tapesSame (b : Bucket n) (z : Fin n → Bid) :
    Event.tapes k (fun j => putRank (b j) (z j))=Event.tapes k b := by
  have e (j : Fin n) : Event.turn (putRank (b j) (z j))=Event.turn (b j) := by
    funext t
    simp only [Event.turn,putRank] <;> rfl
  simp only [Event.tapes,putSite,e]

theorem frameSame (x : Ticket) (v : Bid) (s : Bits N) (hi : i < 46) :
    firstFrame k (putRank (Wide.replace x (i+1) s) v) i = firstFrame k x i := by
  unfold firstFrame Sibling
  rw [putSite,Wide.start k x (i+1) s (by omega : i ≤ i+1) hi.le]
  have w : (Event.path k (Wide.replace x (i+1) s)).dir i=(Event.path k x).dir i :=
    Wide.before x (i+1) s (by omega : i < i+1) hi
  rw [w]

def resampled (i h N : ℕ) : Occurrence := fun k n b x =>
  ∃ v : Fresh n N, let y := newDraw (i+1) (b,x) v
                  large i h k n y.1 y.2

theorem realized {b : Bucket n} (e : resampled i h N k n b x) (hh : h≤11) (hi : i < 46) :
    ∃ xs, realization k x i h b xs ∧ Uniform2754.HighSource.shape k (Event.path k x) i xs b ∧ 7≤xs.length := by
  obtain ⟨⟨r,v,s⟩,z⟩ := e
  let y := putRank (Wide.replace x (i+1) s) v
  let a : Bucket n := fun j => putRank (b j) (r j)
  change large i h k n a y at z
  obtain ⟨xs,m,sh⟩ := inMenu k n i h hh y a z.1
  obtain ⟨_,_,_,_,c,_,w⟩ := menuValid k n i h hh y xs m
  have p := replayShape (k:=k) (x:=y) (i:=i) (h:=h) (a:=c) w sh
  refine ⟨xs,?_,?_,z.2 xs p⟩
  · unfold realization at p ⊢
    unfold y a at p
    rw [frameSame x v s hi,tapesSame] at p
    exact p
  · intro u hu
    have q := sh u hu
    unfold matchesAt at q ⊢
    have f : siblingFrame (Event.path k y) i = siblingFrame (Event.path k x) i :=
      frameSame (k:=k) x v s hi
    unfold a at q
    rw [f,putSite] at q
    exact q

theorem localSeven (v : Incoming k n i x H) (ht : h=10 ∨ h=11) (last : i+h ≤ 44)
    (excess : ∑ a,max 0 (2048 * v.fee a - 2) ≤ 24) :
    probability (fun b => resampled i h N k n b x ∧ history H b) ≤
      probability (history H) * orderedCost univ v.fee 7 * majorant n := by
  have hh : h≤11 := by omega
  rw [majorant,mul_add]
  refine orPrice ?_ (earlyPrice v ht last excess) (tailPrice v ht last excess)
  intro b e
  obtain ⟨xs,p,z,t⟩ := realized e.1 hh (by omega)
  rcases le_or_gt xs.length 11 with l|l
  · exact Or.inl ⟨xs.length,mem_Icc.mpr ⟨t,l⟩,_,List.mem_toFinset.mpr (enumerated p hh),e.2,xs,p,rfl,rfl,z⟩
  exact Or.inr ⟨e.2,xs,p,z,l⟩

#print axioms localSeven
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge

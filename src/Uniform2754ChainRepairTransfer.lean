import Uniform2754ChainRepairSequence
import Uniform2754ChainRepairRerank
import Uniform2754ChainRepairSealed
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
variable {H K : Type}
def relabel (f : H → K) (m : Mark H) : Mark K := ⟨m.i,m.x,f m.key⟩
def remap (f : H → K) (l : Rows H) : Rows K := fun d => (l d).map (relabel f)

theorem sameShape (f : H → K) (l : Rows H) :
    pattern (remap f l)=pattern l ∧
    Reentry.Partial.counts (remap f l)=Reentry.Partial.counts l := by
  constructor
  · funext d; simp only [remap,pattern,List.map_map]; rfl
  funext d; exact List.length_map (relabel f)

def reslot (f : H → K) (l : Rows H) : Slot l → Slot (remap f l) :=
  fun d => ⟨d.1,Fin.cast (congrFun (sameShape f l).2 d.1).symm d.2⟩

theorem rekey (f : H → K) (l : Rows H) (i : Slot l) :
    item (remap f l) (reslot f l i)=relabel f (item l i) := by
  simp only [item,remap,reslot,List.get_eq_getElem,List.getElem_map]; rfl

theorem keysOf {f : H → K} {l : Rows H}
    (h : Function.Injective (fun i : Slot (remap f l) => (item (remap f l) i).key)) :
    Function.Injective (fun i : Slot l => (item l i).key) := by
  rintro ⟨d,i⟩ ⟨e,j⟩ u
  have z := h (a₁:=reslot f l ⟨d,i⟩) (a₂:=reslot f l ⟨e,j⟩) (by
    simp only [rekey,relabel];exact congrArg f u)
  have a : d=e := congrArg Sigma.fst z
  subst e
  exact congrArg (Sigma.mk d) (Fin.ext (congrArg (fun y : Slot (remap f l) => y.2.val) z))

theorem trimRows {T : Finset H} {l : Rows H} (h : ∀ d,∀ m∈l d,m.key∈T) :
    ∃ o : Rows ↥T, l=remap Subtype.val o := by
  let lift := fun m : Mark H => fun e : m.key∈T => (⟨m.i,m.x,⟨m.key,e⟩⟩ : Mark ↥T)
  refine ⟨fun d => (l d).pmap lift (h d),?_⟩
  funext d
  suffices ∀ (L : List (Mark H)) (a : ∀ m∈L,m.key∈T),
      L=(L.pmap lift a).map (relabel Subtype.val) from this _ _
  intro L
  induction L with
  | nil => intro; rfl
  | cons m L ih =>
    intro a
    simp only [List.pmap_cons,List.map_cons]
    exact congrArg (List.cons m) (ih _)
end Coins
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
open PhysicalRanks Paired
structure Switched (a w : Contacts.Path) (x : Aux) : Prop where
  agree : same44 a w
  hi : a.dir 44=x.1
  lo : a.dir 45=x.2.1

theorem switchedSeed (x : Seed) (b : Aux) : Switched (play (rotate x (fstBits b))) (play x) b :=
  ⟨sameSeed _ _,rfl,rfl⟩

theorem switchedGoal (t : Tape) (b : Aux) (h : B≤44) :
    Switched (goal B (swapEnds t (fstBits b))) (goal B t) b :=
  ⟨sameGoal _ _ h,rfl,rfl⟩

variable {y z : Contacts.Path} {b c : Aux} {i : ℕ}

theorem Switched.done (h : Switched a w b) (j : i≤45) :
    a.site i=(completePath w b).site i := by
  by_cases l : i≤44
  · rw [unchangedSite _ _ l,h.agree.1 _ l]
  rw [show i=44+1 by omega,a.follows,(completePath w b).follows,h.hi,h.agree.1 _ le_rfl,
    unchangedSite _ _ (by decide : 44≤44)]
  rfl

theorem Switched.stamp {t : ℕ} {d : ℤ} (h : Switched a w b) (k : Switched y z c)
    (j : i<44) (l : i+1+t≤45) (m : markAt a y i t d) :
    markAt (completePath w b) (completePath z c) i t d := by
  rw [markAt,extFrame _ _ j,←k.agree.frame j]
  exact ⟨m.1,m.2.1,by
    change (Reentry.Partial.frame y i).atSite t ((completePath w b).site (i+1+t)) _
    rw [←h.done l];exact m.2.2⟩

theorem Switched.at44 (h : Switched a w b) (u : AnyCut.Rank) :
    endAt a (column (setTag u b.2.2))=realize (w.site 44) b := by
  have e : column (setTag u b.2.2)=PhysicalRanks.word b.2.2.1 :=
    congrArg (fun x : PhysicalRanks.Rank => PhysicalRanks.word x.1) (tagNew u _)
  rw [endAt,e,h.hi,h.lo,h.agree.1 _ le_rfl];rfl
end Coins
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
open Paths
variable {v : DrawRanks n} {t : Tape} {x : Fin n → Seed} {T : Finset (Fin n)} {b : Bonus n}
def ordinaryRanks (v : DrawRanks n) (T : Finset (Fin n)) : Paired.Ranks ↥T :=
  (fun i j => (splitRanks (v.2 j.val)).1 i,(splitRanks v.1).1)

theorem transfer (h : B≤44) {l : Rows (Fin n)} {f : Fin 4 → Fin n}
    (u : Finish (goal B (shift b t)) (play ∘ shifts b x) (refresh v b) T l f) :
    ∃ L F,Sealed (goal B t) (fun i : ↥T => play (x i.val)) b.1
      (fun i => b.2 i.val) (ordinaryRanks v T) L F := by
  obtain ⟨L,rfl⟩ := trimRows u.marked
  let F : Fin 4 → ↥T := fun d => ⟨f d,(u.team d).1⟩
  have key := keysOf u.keys
  have shape := sameShape Subtype.val L
  have w := switchedGoal t b.1 h
  have a (i : Fin n) := switchedSeed (x i) (b.2 i)
  refine ⟨L,F,?_,key,?_,?_,?_,?_⟩
  · rw [←shape.1,←shape.2]; exact u.layout
  · intro d
    rw [←shape.2,u.gaps]
    have e (i : Fin n) :
        sends ((play ∘ shifts b x) i) (goal B (shift b t)) (36+d.val)
          (digit (refresh v b).1 (36+d.val)) (digit ((refresh v b).2 i) (36+d.val)) ↔
        digit v.1 (36+d.val)<(Reentry.event (play (x i)) (goal B t) (36+d.val)).bid
          (digit v.1 (36+d.val)) (digit (v.2 i) (36+d.val)) := by
      simp only [sends,Function.comp_apply,shifts,shift,refresh,digitsSame,
        same44.events (by omega : 36+d.val<44) (a i).agree w.agree]
    constructor
    · rintro ⟨i,m,p⟩
      exact ⟨⟨i,m⟩,(e i).mp p⟩
    rintro ⟨i,p⟩
    exact ⟨i.val,i.property,(e _).mpr p⟩
  · intro d m p
    obtain ⟨i,g,y⟩ := u.markers d _ (List.mem_map_of_mem (f:=relabel Subtype.val) p)
    change m.i≤8-d.val at i
    exact ⟨i,g,(a m.key.val).stamp w (by omega) (by omega) y⟩
  · intro i
    rcases u.active i.val i.property with ⟨d,m⟩|⟨d,y,m,j⟩|⟨d,p⟩
    · exact Or.inl ⟨d,fun e => m ((same44.events (by omega : 36+d.val<44) (a i.val).agree w.agree).trans e)⟩
    · obtain ⟨g,r,rfl⟩ := List.mem_map.mp m
      exact Or.inr (Or.inl ⟨d,g,r,Subtype.ext j⟩)
    exact Or.inr (Or.inr ⟨d,Subtype.ext p⟩)
  intro d
  have j := (u.team d).2
  simp only [Function.comp_apply,shifts,shift,refresh,(a (f d)).at44,w.at44] at j
  exact j
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

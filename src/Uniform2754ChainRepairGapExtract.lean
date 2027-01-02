import Uniform2754ChainRepairGapCaps
import Uniform2754ChainRepairGapShortSource
import Uniform2754ChainRepairGapInner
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


namespace Forest
open Paired Paired.Forest
variable {c b u : ℕ} {m : Paired.Mask} {f : Fin 4 → Bool} {l : Paired.Labeling m (Fin n)}
    {g : Fin n → Status} {r : Fin n → Choice}

def activeChoices (r : Fin n → Choice) := univ.filter fun a => (r a).shape≠.dark

theorem markedHigh (a : Fin n) (e : (r a).shape≠.dark)
    (h : 2<tier b c (afterwards b g mark4 r a)) : four r a := by
  unfold afterwards Status.after at h
  rw [if_neg e] at h
  split at h
  · contradiction
  by_contra u
  simp [tier,premium,mark4,u] at h

theorem changed (p : Limit4 b g) (x : Paired.Choices g u b f (Paired.role l)) (c : ℕ) :
    Change b c g (afterwards b g mark4 (Paired.picked x)) (activeChoices (Paired.picked x)) := by
  refine ⟨p.1,?_,?_⟩
  · intro i h
    have e : (Paired.picked x i).shape=.dark := by simpa [activeChoices] using h
    exact ⟨by simp [afterwards,Status.after,e],noIdle (y:=Paired.picked x i) (s:=g i)
      (u:=u) (f:=f) (l:=Paired.role l i) (List.get_mem ..) e⟩
  intro a h i q y z
  exact onlyFour x a i (markedHigh _ (mem_filter.mp h).2 y) (markedHigh _ (mem_filter.mp q).2 z)

theorem validBadge (p : Limit4 b g) (x : Paired.Choices g u b f (Paired.role l)) (a : Fin n) :
    badge (afterwards b g mark4 (Paired.picked x) a)≠2 :=
  (keep4 p (onlyFour x) (fun i => noIdle (y:=Paired.picked x i) (s:=g i)
    (u:=u) (f:=f) (l:=Paired.role l i) (List.get_mem ..))).2 a
end Forest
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


namespace Forest
open Paired Paired.Forest
variable {b c : ℕ} {z : Core k} {A S T : Fin n → Finset (Core k)}
    {M : Fin n → ℚ} {g : Fin n → Status} {m : Paired.Mask} {l : Paired.Labeling m (Fin n)}
    {f : Fin 4 → Bool}

theorem singleInner (t : Status) {B : Finset (Core k)}
    {m : Bool} {q : Choice} {x : Core k} (h : Short b c z x q)
    (u : t.after b q m≠.centered) (v : t.after b q m≠.pending)
    (clock : atTime (4*b+c+1) (t.after b q m)=4*b+c+1)
    (off : Offset k (B) (routeOf k z) (4*b+c) (t.after b q m) 1)
    (mem : x∈B) (old : atTime (4*b+c+1) t ≤ 4*b ∨ t=.centered) :
    ∃ d,q=.muted c false d := by
  unfold Short at h
  unfold Status.after at u v clock off
  split_ifs at h u v clock off
  · exact (u (old.resolve_left (by omega))).elim
  · contradiction
  rename_i lit gone
  have p := (Run.span (Choice.valid h.2.2) lit).2.1
  simp only [atTime] at clock
  have e : q.shape.finalBit=c+1 := by omega
  have s := (off _ _ _ _ rfl).2.2.2 x mem
  rw [show q.shape.finalBit-1=c by omega] at s
  exact onlyInner h.2.2 lit gone e s

theorem built (hn : 0<n) (hb : b<11) (p : Limit4 b g)
    (u : ∀ a,Package (routeOf k) Prod.fst (routeOf k z) (S a) (A a) b (M a) (g a))
    (ne : ∀ a,(T a).Nonempty) (sub : ∀ a,T a⊆S a)
    (i : Paired.Choices g (Event.width k) b f (Paired.role l))
    (fit : ∀ a,∀ x∈T a,Short b c z x (Paired.picked i a)) :
    let q := Paired.picked i
    let D := fun a => includeSlice b c z (A a) (q a)
    let N := fun a => M a*shortCost (Event.width k) b c (g a) (mark4 q a) (q a)
    (∀ a,T a⊆D a) ∧ ∃ d inner,Packet k D (routeOf k z) (4*b+c) N (afterwards b g mark4 q) d inner := by
  intro q D N
  have inc (a) : T a⊆D a := fun x h =>
    includeMem ((u a).carry.1 (sub a h)) (fit a x h)
  have v (a) : Slice k (D a) (routeOf k z) (4*b+c) (N a) (afterwards b g mark4 q a) :=
    deliver (u a) (ne a) (sub a) (fit a) hb _ (safe4 q a)
  choose d off using fun a => (v a).select ((ne a).mono (inc a))
  let P := fun a => ∃ x,q a=.muted c false x
  have pick : ∃ j,∀ a,P a → a=j := by
    by_cases e : ∃ j,P j
    · obtain ⟨j,y,e⟩ := e
      have r : ∀ a,P a → ∃ t : Fin 4,Paired.role l a=some (t,false) ∧ t.val=c := by
        rintro a ⟨x,m⟩
        have r : q a∈Paired.offers (g a) (Event.width k) b f (Paired.role l a) := List.get_mem .. 
        rw [m] at r
        exact innerRole r
      obtain ⟨t,k,s⟩ := r j ⟨_,e⟩
      refine ⟨j,fun a h => ?_⟩
      obtain ⟨w,m,t'⟩ := r a h
      exact roleUnique l _ _ _ _ _ m k (t'.trans s.symm)
    exact ⟨⟨0,hn⟩,fun a h => (e ⟨a,h⟩).elim⟩
  obtain ⟨j,hj⟩ := pick
  refine ⟨inc,d,j,v,off,?_,validBadge p i⟩
  intro a h₁ h₂ t e
  obtain ⟨x,m⟩ := ne a
  have o := off a
  rw [e] at o
  apply hj
  refine singleInner (g a) (fit a x m) h₁ h₂ t o (inc a m) ?_
  have f := (u a).carry.depth
  generalize g a=t at f ⊢
  cases t <;> simp [atTime,Paired.Forest.stop] at f ⊢ <;> exact f
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

import Uniform2754ChainRepairGapCaps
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
#print axioms changed
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut


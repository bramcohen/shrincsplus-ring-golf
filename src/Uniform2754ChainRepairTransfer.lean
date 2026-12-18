import Uniform2754ChainRepairSwitched
import Uniform2754ChainRepairSealed
import Uniform2754ChainRepairTrim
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
#print axioms transfer
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut


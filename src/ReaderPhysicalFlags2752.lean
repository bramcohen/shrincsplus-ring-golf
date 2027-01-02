import ReaderPhysicalControl2752
import SignLogA5CacheReads2752

/-! ReaderPhysicalFlags2752.md. Observe only flags, active links and root pointers. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open ShrincsGolf
open Short2755.Primary.RootGame.FitsCert (P)
open _root_.Alias29.U2752.Signer.Scan.Reveal.Opening (Row)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
  (Hot Paired addrOf halfSlot Slot)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000

namespace Snapshot
variable {p : P} {sk sk' : SecretKey} {q g : Hash} {r s : Snapshot p}

theorem hot_iff (real : r.Realized sk q) (z : Slot r.height) :
    Hot r.after z ↔ z ∈ r.kept := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,view,_⟩ := real
  exact view.hot z

structure SameFlags (r s : Snapshot p) : Prop where
  flags : ∀ (o : Owner p) (j : Fin 70),
    Hot (d := r.height) r.after (r.owner o,j) ↔ Hot (d := s.height) s.after (s.owner o,j)
  child : ∀ (o : Owner p) (u : Fin 2) (k : Fin 25),
    Hot r.after (halfSlot (r.owner o) u k) → ∀ b,
    Row.quarter.child r.after (addrOf (halfSlot (r.owner o) u k)) b =
    Row.quarter.child s.after (addrOf (halfSlot (s.owner o) u k)) b
  roots : ∀ o u, r.pointer o u = s.pointer o u

theorem sameOfPaired (pair : Paired r.kept r.after s.after)
    (roots : ∀ o u, r.pointer o u = s.pointer o u) : r.SameFlags s := by
  refine ⟨fun o j => (pair.left (r.owner o,j)).trans (pair.right _).symm,?_,roots⟩
  intro o u k hot b
  have pay := pair.live _ ((pair.left _).mp hot)
  obtain ⟨_,_,_,l,m⟩ := pay.children (by simp only [halfSlot]; omega) b
  exact l.trans m.symm

namespace SameFlags
variable (same : r.SameFlags s) (left : r.Realized sk q) (right : s.Realized sk' g)
include same left right

theorem member (o : Owner p) (j : Fin 70) :
    (r.owner o,j) ∈ r.kept ↔ (s.owner o,j) ∈ s.kept :=
  (hot_iff left _).symm.trans ((same.flags o j).trans (hot_iff right _))

theorem quarterMem (o : Owner p) {t : Fin 6} (h : 2 ≤ t.val) (i : Rank p t) :
    r.quarter o h i ∈ r.kept ↔ s.quarter o h i ∈ s.kept :=
  same.member left right o (r.quarter o h i).2

theorem link (o : Owner p) {t : Fin 6} (h : t.val < 2) (i : Rank p t) (ptr : BitVec 64) :
    r.linked o h i ptr ↔ s.linked o h i ptr := by
  have first : (∃ k : Fin 25, halfSlot (r.owner o) ⟨t.val,h⟩ k ∈ r.kept ∧
      ptr = addrOf (halfSlot (r.owner o) ⟨t.val,h⟩ k)) ↔
      (∃ k : Fin 25, halfSlot (s.owner o) ⟨t.val,h⟩ k ∈ s.kept ∧
      ptr = addrOf (halfSlot (s.owner o) ⟨t.val,h⟩ k)) :=
    exists_congr fun k => and_congr
      (same.member left right o (halfSlot (r.owner o) ⟨t.val,h⟩ k).2) Iff.rfl
  unfold linked
  rw [← first]
  apply and_congr_right
  rintro ⟨k,hk,rfl⟩
  apply forall_congr'
  intro b
  dsimp only
  refine and_congr (same.quarterMem left right o _ _) ?_
  exact ⟨fun e => (same.child o ⟨t.val,h⟩ k ((hot_iff left _).mpr hk) b).symm.trans e,
    fun e => (same.child o ⟨t.val,h⟩ k ((hot_iff left _).mpr hk) b).trans e⟩

theorem presentEq (o : Owner p) (t : Fin 6) (i : Rank p t) :
    r.present o t i ↔ s.present o t i := by
  unfold present
  by_cases h : t.val < 2
  · rw [dif_pos h,dif_pos h]
    exact exists_congr (same.link left right o h i)
  · rw [dif_neg h,dif_neg h]
    exact same.quarterMem left right o _ i

theorem matchesEq (o : Owner p) (t : Fin 6) :
    r.matchesPointer o t = s.matchesPointer o t := by
  funext i
  apply propext
  unfold matchesPointer
  by_cases h : t.val < 2
  · rw [dif_pos h,dif_pos h,← same.roots]
    exact same.link left right o h i _
  · rw [dif_neg h,dif_neg h]
    let u : Fin 2 := ⟨(t.val-2)/2,by omega⟩
    obtain ⟨k,hk,ptr⟩ := r.pointerLive left o u
    refine and_congr (same.quarterMem left right o _ i) ?_
    have kids (b : Bool) : Row.quarter.child r.after (r.pointer o u) b =
        Row.quarter.child s.after (s.pointer o u) b := by
      rw [← same.roots,ptr]
      exact same.child o u k ((hot_iff left _).mpr hk) b
    let b := decide ((t.val-2)%2 = 1)
    exact ⟨fun e => (kids b).symm.trans e,fun e => (kids b).trans e⟩

theorem pickEq (o : Owner p) (t : Fin 6) : r.pick o t = s.pick o t := by
  unfold pick
  rw [same.matchesEq left right o t]

end SameFlags
#print axioms hot_iff
#print axioms sameOfPaired
#print axioms SameFlags.member
#print axioms SameFlags.quarterMem
#print axioms SameFlags.link
#print axioms SameFlags.presentEq
#print axioms SameFlags.matchesEq
#print axioms SameFlags.pickEq
end Snapshot

theorem Vectors.controlOfFlags {p : P} {a b : Reading p}
    (left : a.2.2.Realized a.1 a.2.1)
    (right : b.2.2.Realized b.1 b.2.1)
    (same : a.2.2.SameFlags b.2.2) : Vectors.SameControl a b :=
  ⟨same.presentEq left right,same.pickEq left right⟩

#print axioms Vectors.controlOfFlags
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count

import ReaderPhysicalReturn2752
import SignMenuMiss2752

/-! Control at an untyped endpoint. See NonceEndpointControl2752. -/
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

open RiscvZkvm.Rv64
open _root_.Alias29.U2752.Signer.Scan.Attached.Route (height)
open _root_.Alias29.U2752.Signer (MenuMiss)
namespace Ordered
def endpoint (p : P) (b i : MachineState) : Snapshot p :=
  ⟨height p,snapshotSize p,b,i,MenuMiss.header b,Finset.univ.filter (Hot i)⟩

theorem returns (p : P) (b i : MachineState) : (endpoint p b i).Returns i :=
  ⟨fun _ _ => Iff.rfl,fun _ _ _ _ _ => rfl,fun _ _ => rfl⟩

theorem kept (p : P) (b i : MachineState) (z : Slot (height p)) :
    Hot i z ↔ z ∈ (endpoint p b i).kept := by
  simp [endpoint]

#print axioms returns
#print axioms kept
end Ordered

namespace Snapshot
variable {p : P} {r s : Snapshot p}
namespace SameFlags
variable (same : r.SameFlags s) (left : ∀ z, Hot r.after z ↔ z ∈ r.kept)
    (right : ∀ z, Hot s.after z ↔ z ∈ s.kept)
include same left right

theorem memberHot (o : Owner p) (j : Fin 70) :
    (r.owner o,j) ∈ r.kept ↔ (s.owner o,j) ∈ s.kept :=
  (left _).symm.trans ((same.flags o j).trans (right _))

theorem quarterMemHot (o : Owner p) {t : Fin 6} (h : 2 ≤ t.val) (i : Rank p t) :
    r.quarter o h i ∈ r.kept ↔ s.quarter o h i ∈ s.kept :=
  same.memberHot left right o (r.quarter o h i).2

theorem linkHot (o : Owner p) {t : Fin 6} (h : t.val < 2) (i : Rank p t) (ptr : BitVec 64) :
    r.linked o h i ptr ↔ s.linked o h i ptr := by
  have first : (∃ k : Fin 25, halfSlot (r.owner o) ⟨t.val,h⟩ k ∈ r.kept ∧
      ptr = addrOf (halfSlot (r.owner o) ⟨t.val,h⟩ k)) ↔
      (∃ k : Fin 25, halfSlot (s.owner o) ⟨t.val,h⟩ k ∈ s.kept ∧
      ptr = addrOf (halfSlot (s.owner o) ⟨t.val,h⟩ k)) :=
    exists_congr fun k => and_congr
      (same.memberHot left right o (halfSlot (r.owner o) ⟨t.val,h⟩ k).2) Iff.rfl
  unfold linked
  rw [← first]
  apply and_congr_right
  rintro ⟨k,hk,rfl⟩
  apply forall_congr'
  intro b
  dsimp only
  refine and_congr (same.quarterMemHot left right o _ _) ?_
  exact ⟨fun e => (same.child o ⟨t.val,h⟩ k ((left _).mpr hk) b).symm.trans e,
    fun e => (same.child o ⟨t.val,h⟩ k ((left _).mpr hk) b).trans e⟩

theorem presentEqHot (o : Owner p) (t : Fin 6) (i : Rank p t) :
    r.present o t i ↔ s.present o t i := by
  unfold present
  by_cases h : t.val < 2
  · rw [dif_pos h,dif_pos h]
    exact exists_congr (same.linkHot left right o h i)
  · rw [dif_neg h,dif_neg h]
    exact same.quarterMemHot left right o _ i

variable (cov : r.Covered)
include cov

theorem matchesEqHot (o : Owner p) (t : Fin 6) :
    r.matchesPointer o t = s.matchesPointer o t := by
  funext i
  apply propext
  unfold matchesPointer
  by_cases h : t.val < 2
  · rw [dif_pos h,dif_pos h,← same.roots]
    exact same.linkHot left right o h i _
  · rw [dif_neg h,dif_neg h]
    let u : Fin 2 := ⟨(t.val-2)/2,by omega⟩
    obtain ⟨j,hj⟩ := cov o ⟨u.val,by omega⟩ u.isLt
    have wit : ∃ k : Fin 25, halfSlot (r.owner o) u k ∈ r.kept ∧
        r.pointer o u = addrOf (halfSlot (r.owner o) u k) := hj.1
    obtain ⟨k,hk,ptr⟩ := wit
    refine and_congr (same.quarterMemHot left right o _ i) ?_
    have kids (b : Bool) : Row.quarter.child r.after (r.pointer o u) b =
        Row.quarter.child s.after (s.pointer o u) b := by
      rw [← same.roots,ptr]
      exact same.child o u k ((left _).mpr hk) b
    let b := decide ((t.val-2)%2 = 1)
    exact ⟨fun e => (kids b).symm.trans e,fun e => (kids b).trans e⟩

theorem pickEqHot (o : Owner p) (t : Fin 6) : r.pick o t = s.pick o t := by
  unfold pick
  rw [same.matchesEqHot left right cov o t]

end SameFlags

theorem controlOfHot {i : MachineState} (l : r.Returns i) (u : s.Returns i)
    (hl : ∀ z, Hot r.after z ↔ z ∈ r.kept)
    (hu : ∀ z, Hot s.after z ↔ z ∈ s.kept)
    (covered : r.Covered) :
    r.present = s.present ∧ r.pick = s.pick := by
  have same := l.same u
  exact ⟨funext fun o => funext fun t => funext fun j =>
    propext (same.presentEqHot hl hu o t j),funext fun o =>
    funext fun t => same.pickEqHot hl hu covered o t⟩

theorem coveredOfHot {i : MachineState} (l : r.Returns i) (u : s.Returns i)
    (hl : ∀ z, Hot r.after z ↔ z ∈ r.kept)
    (hu : ∀ z, Hot s.after z ↔ z ∈ s.kept) (covered : r.Covered) : s.Covered := by
  intro o t h
  obtain ⟨j,link⟩ := covered o t h
  have same := l.same u
  refine ⟨j,?_⟩
  rw [← same.roots]
  exact (same.linkHot hl hu o h j _).mp link

#print axioms SameFlags.memberHot
#print axioms SameFlags.quarterMemHot
#print axioms SameFlags.linkHot
#print axioms SameFlags.presentEqHot
#print axioms SameFlags.matchesEqHot
#print axioms SameFlags.pickEqHot
#print axioms controlOfHot
#print axioms coveredOfHot
end Snapshot
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count

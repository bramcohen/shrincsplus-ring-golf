import ReaderPhysicalPointers2752

/-! ReaderPhysicalPointers2752.md. Decode selected ranks by comparing actual links. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open ShrincsGolf
open Short2755.Primary.RootGame.FitsCert (P)
open MenuRisk (Width)
open _root_.Alias29.U2752.Signer.Scan.Reveal.Opening (Row)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live (ownerHalf)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (addrOf halfSlot)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

namespace Snapshot
variable {p : P} {sk : SecretKey} {q : Hash} (r : Snapshot p)

def pointer (o : Owner p) (side : Fin 2) := ownerHalf p r.after o.val side

theorem pointerLive (real : r.Realized sk q) (o : Owner p) (side : Fin 2) :
    ∃ k : Fin 25, halfSlot (r.owner o) side k ∈ r.kept ∧
      r.pointer o side = addrOf (halfSlot (r.owner o) side k) := by
  obtain ⟨_,_,x,_,_,_,_,_,_,_,ep,_,view,_⟩ := real
  have size := (snapshotSize p).symm.trans r.size
  subst p
  exact view.halfPointer size (r.owner o) side

def matchesPointer (o : Owner p) (t : Fin 6) (i : Rank p t) :=
  if h : t.val < 2 then r.linked o h i (r.pointer o ⟨t.val,h⟩)
  else
    let slot := r.quarter o (Nat.le_of_not_lt h) i
    let side : Fin 2 := ⟨(t.val-2)/2,by omega⟩
    slot ∈ r.kept ∧ Row.quarter.child r.after (r.pointer o side)
      (decide ((t.val-2)%2 = 1)) = addrOf slot

def pick (o : Owner p) (t : Fin 6) : Option (Rank p t) :=
  if e : ∃ i, r.matchesPointer o t i then some e.choose else none

theorem pickMatches (o : Owner p) (t : Fin 6) (i : Rank p t)
    (eq : r.pick o t = some i) : r.matchesPointer o t i ∧ r.present o t i := by
  have matchI : r.matchesPointer o t i := by
    unfold pick at eq
    split at eq
    · rename_i ex
      exact Option.some.inj eq ▸ ex.choose_spec
    · contradiction
  refine ⟨matchI,?_⟩
  unfold present
  unfold matchesPointer at matchI
  split
  · rename_i h
    rw [dif_pos h] at matchI
    exact ⟨_,matchI⟩
  · rename_i h
    rw [dif_neg h] at matchI
    exact matchI.1

theorem childMatch (o : Owner p) {t : Fin 6} (h : t.val < 2) (i : Rank p t)
    (link : r.linked o h i (r.pointer o ⟨t.val,h⟩)) (b : Bool) :
    r.matchesPointer o (Width.child t h b) ⟨Width.coord i.val b,Width.fits _ _ h i b⟩ := by
  have low : ¬ (Width.child t h b).val < 2 := by simp only [Width.child]; omega
  have side : ((Width.child t h b).val-2)/2 = t.val := by
    cases b <;> simp [Width.child] <;> omega
  have bit : decide (((Width.child t h b).val-2)%2 = 1) = b := by
    cases b <;> simp [Width.child] <;> omega
  have side' : (⟨((Width.child t h b).val-2)/2,by omega⟩ : Fin 2) = ⟨t.val,h⟩ :=
    Fin.ext side
  rw [matchesPointer,dif_neg low]
  dsimp only
  rw [side',bit]
  exact link.2 b

def Covered : Prop :=
  ∀ (o : Owner p) (t : Fin 6) (h : t.val < 2),
    ∃ i : Rank p t, r.linked o h i (r.pointer o ⟨t.val,h⟩)

theorem pickExists (covered : r.Covered) (o : Owner p) (t : Fin 6) :
    ∃ i : Rank p t, r.pick o t = some i ∧ r.present o t i := by
  have ex : ∃ i, r.matchesPointer o t i := by
    by_cases h : t.val < 2
    · obtain ⟨i,link⟩ := covered o t h
      exact ⟨i,by rw [matchesPointer,dif_pos h]; exact link⟩
    · let u : Fin 6 := ⟨(t.val-2)/2,by omega⟩
      have hu : u.val < 2 := by dsimp [u]; omega
      let b := decide ((t.val-2)%2 = 1)
      have eq : Width.child u hu b = t := by
        apply Fin.ext
        by_cases e : (t.val-2)%2 = 1 <;> simp [Width.child,u,b,e] <;> omega
      obtain ⟨i,link⟩ := covered o u hu
      have got := r.childMatch o hu i link b
      exact eq ▸ (show ∃ j, r.matchesPointer o (Width.child u hu b) j from ⟨_,got⟩)
  have eq : r.pick o t = some ex.choose := by rw [pick,dif_pos ex]
  exact ⟨_,eq,(r.pickMatches o t _ eq).2⟩

#print axioms pointerLive
#print axioms pickMatches
#print axioms childMatch
#print axioms pickExists
end Snapshot

def physicalPick (p : P) : PointerChoice p := fun r => r.pick

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count

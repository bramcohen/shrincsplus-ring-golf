import Uniform2754OrdinaryHistoryProbeSweep
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Observe
def owner : Atom → ℕ
  | .pair t _ | .turn t => t/4
  | _ => 11

variable (k : Fin 3) (r a : Ticket) (q : Atom)
theorem uniqueBlock (i : Fin 11) (e : owner q ≠ i.val) : passesBlock k r {q} a i := by
  intro d
  dsimp only
  unfold safeTurn skipPairs
  have f (x : Site) : Atom.pair (4*i.val+d.val) x ≠ q := by
    rintro rfl
    simp only [owner] at e
    omega
  have g : Atom.turn (4*i.val+d.val) ≠ q := by
    rintro rfl
    simp only [owner] at e
    omega
  simp [f,g]

theorem uniqueEnd (e : owner q < 11) : endSafe k r {q} (Event.terminal k a) := by
  have f (x : Site) : Atom.pair 44 x ≠ q := by
    rintro rfl
    simp only [owner] at e
    omega
  have g (x : Site) : Atom.pair 45 x ≠ q := by
    rintro rfl
    simp only [owner] at e
    omega
  have h (i) : Atom.last i ≠ q := by
    rintro rfl
    simp only [owner] at e
    omega
  simp [endSafe,skipPairs,f,g,h]

def hit : Factors where
  block i x v z := if owner q=i.val then Masks.ind (¬slotSafe k r {q} i x v z) else 1
  last x y := if owner q<11 then 1 else Masks.ind (¬endSafe k r {q} (PhysicalRanks.realize x y))

theorem hitAmount (j : ℕ) (hq : allowedAtom q) :
    (hit k r q).amount k a = Masks.ind (fires k j r a q) := by
  have e := smoothIff k r {q} j a (by simpa)
  simp only [mem_singleton,forall_eq] at e
  have b : fires k j r a q ↔ ¬((∀ i,passesBlock k r {q} a i) ∧ endSafe k r {q} (Event.terminal k a)) := by
    rw [e,not_not]
  rw [b]
  unfold Factors.amount Factors.factorsAt hit
  dsimp only
  rw [sameEnd]
  by_cases h : owner q < 11
  · let i : Fin 11 := ⟨owner q,h⟩
    have g : (∀ z,passesBlock k r {q} a z) ↔ passesBlock k r {q} a i := by
      refine ⟨fun p => p _,fun p z => ?_⟩
      by_cases l : owner q=z.val
      · rwa [show z=i from Fin.ext l.symm]
      exact uniqueBlock k r a q z l
    rw [if_pos h,mul_one,g,and_iff_left (uniqueEnd k r a q h),prod_eq_single i]
    · rw [if_pos (show owner q=i.val from rfl)]
      rfl
    · intro z _ hz
      exact if_neg (fun l => hz (Fin.ext l.symm))
    simp
  have g (i : Fin 11) : owner q ≠ i.val := by omega
  have l : ∀ i,passesBlock k r {q} a i := fun i => uniqueBlock k r a q i (g i)
  simp only [if_neg h,if_neg (g _),prod_const_one,one_mul,and_iff_right l]

#print axioms hitAmount
end Observe
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

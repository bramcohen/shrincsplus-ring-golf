import SignGuardDomain2752

/-! Replay on a finite enlargement of the ambient table.
See docs/reduction/SignTargetStages2752.md. -/
namespace Alias29.U2752.Signer.Scan.TargetStages.Guard
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2752 Uniform2752.GiveUp Uniform2752.GiveUp.Phys
open Uniform2752.Digest (Place)
open Uniform2752.Loop (History)
open Uniform2752.SignRows (Within within_mono within_bind within_pure)
open ShrincsGolfCandidate.Match
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
attribute [local irreducible] run message tableBound

variable {D : Finset Query} (v s : MachineState) (cover : Covers D)
include cover

theorem tree_within {L : Type} (l : Attached.Layer) (t : ℕ) (x : L → Place) (i : L)
    (g : Hash) :
    Within (↑D : Set Query) g (fromLeaf (fun j => run v l t (x j)) i l) := by
  have site : Sites (stop l) g (start v (x i) t l) (↑D : Set Query) :=
    fun z _ _ _ _ _ => cover z
  exact fromLeaf_within (f := fun j => run v l t (x j)) (base := i) (l := l)
    (site.trace CYCLE_LIMIT)

theorem regions : (guardCalls.model v).Regions s (C s (freeCells s D)) (R D) where
  top x p := within_row s p 3 (by decide) ((program v).ht2 p.2.2.2)
    (tree_within v cover .ht2 0 (fun c : Fin 512 => (0,0,c,p.2.2.2)) 0)
  middle x p t := by
    have w := within_row (D := D) (h := RetryPrefix.table s x) s p 2 (by decide)
      ((program v).ht1 p.2.2 t)
      (tree_within v cover .ht1 t (fun b : Fin 992 => (0,b,p.2.2)) 0)
    refine within_mono (liftD_mono ?_) _ w
    rintro d (e|e)
    · exact Or.inl (Or.inl e)
    · exact Or.inr e
  bottom x p t := by
    have w := within_row (D := D) (h := RetryPrefix.table s x) s p 1 (by decide)
      ((program v).ht0 p.2 t)
      (tree_within v cover .ht0 t (fun a : Fin 512 => (a,p.2)) 0)
    refine within_mono (liftD_mono ?_) _ w
    rintro d (e|e)
    · exact Or.inl (Or.inl (Or.inl e))
    · exact Or.inr e
  noMsgC := (fixed s D).noMsgC
  noMsgR := noMsgR s

theorem replay : ReplayFacts s (visit v) (S v) (C s (freeCells s D)) (R D) :=
  (guardCalls.model v).replay s _ _ (regions v s cover)

theorem rowsCover (mark : Digest.Mark) (lost : OracleComp HashSpec Bool)
    (rows : ∀ (n k : ℕ) (fs : History Place) (x : RetryPrefix.Env D (2^25)),
      ReadyPhys s mark (visit v) (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
        (n+1) (k+1) fs x →
      ∀ a p, selectPhys mark fs a = some p →
        StageRows (s := s) (S := S v) (C := C s (freeCells s D)) (R := R D) n fs x a p) :
    RowsCover2752 s mark (visit v) lost (C s (freeCells s D)) (R D) :=
  rowsCover_of_tail (replay v s cover) (tail_of_stageRows rows)

end
end Alias29.U2752.Signer.Scan.TargetStages.Guard

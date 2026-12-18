import Uniform2754HighSourceRecover
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
open Contacts Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2800000
variable (t : Fin 46) (cut : ℕ) (out : Bool)
theorem replayBridge (y z : Ticket) : bridge t cut out (replay t cut out y z) y z := by
  obtain ⟨⟨a,b⟩,e⟩ := (couple t cut out).surjective (y,z)
  have q := swapLaw t cut out a b
  rw [e] at q
  exact (restored t cut out q).symm ▸ q

variable (k : Fin 3) {n : ℕ} (x : Ticket) (i : ℕ)
    (g : List Cover.Tile) (f : Fin g.length ↪ Fin n) (p : Fin g.length)

theorem swapEqual (tr : g ∈ Cover.triples) (ts : t.val=i+1+(g.get p).1)
    (cc : t.val/4≤cut) :
    probability (fixedRole k x i g f) = probability (resumedSuffix t cut out k x i g f p) := by
  refine le_antisymm (resumePrice t cut out k x i g f p tr ts cc) ?_
  let T := transport (f p) (couple t cut out)
  have eq : probability (resumedSuffix t cut out k x i g f p) =
      probability (fun z => resumedSuffix t cut out k x i g f p (T z)) := by
    unfold probability avg
    rw [←Equiv.sum_comp T]
  rw [eq,bucketLift]
  apply probMono
  rintro ⟨b,c⟩ ⟨h,w⟩
  let y := (couple t cut out (b (f p),c)).1
  let z := (couple t cut out (b (f p),c)).2
  let B := Function.update b (f p) y
  have m : bridge t cut out (b (f p)) (B (f p)) z := by
    simpa only [B,Function.update_self] using swapLaw t cut out (b (f p)) c
  have inv : known t cut (b (f p)) (B (f p)) :=
    ⟨m.1.1.symm,fun j l => (m.1.2.1 j l).symm,fun j l => (m.1.2.2 j l).symm⟩
  have a := preserveFront k x i g f p t cut tr ts cc B (b (f p)) h inv
  change suffix k n x i (Function.update B (f p) (replay t cut out (B (f p)) z)) at w
  rw [restored t cut out m] at w
  have original : Function.update B (f p) (b (f p))=b := by simp [B]
  rw [original] at w a
  exact ⟨⟨a.1,w⟩,a.2⟩
#print axioms swapEqual
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck

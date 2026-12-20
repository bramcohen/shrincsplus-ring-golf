import Uniform2754IncompleteTerminalSlotSets
import Uniform2754IncompleteTerminalNamedRows
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
def coveredRows (B : ℕ) (bs : List Bool) (w : ℕ) (u : Finset (Fin n))
    (e : Shape n) : List ℕ → Finset (Fin n) → Prop
  | [], a => a = ∅
  | i::I, a => ∃ v ⊆ a, 1 ≤ v.card ∧ v.card ≤ 28 ∧
      (∃ z ∈ layouts B bs (w+i) v.card v u, Layout.fits z e) ∧
      coveredRows B bs w u e I (a \ v)

theorem Lists.cover (L : Lists B k r b s) (lo : 36 ≤ B) (small : n ≤ 28)
    {e : Shape n} (eq : e.1 = readBits r B (46-B))
    (cs : ∀ i ∈ s, contact k B r (b i) (e.2 i))
    (w : ℕ) (u : Finset (Fin n)) (I : List ℕ) (nd : I.Nodup)
    (bad : ∀ i ∈ I, missed B k r b s (w+i)) :
    coveredRows B e.1 w u e I (L.owners w I) := by
  induction I with
  | nil => simp [coveredRows,Lists.owners]
  | cons i I ih =>
    have a := bad i (by simp)
    have h := L.present _ a
    have sz := labelsCard (lo.trans a.1) h
    have sub : labels (L.row (w+i)) ⊆ L.owners w (i::I) :=
      fun _ hx => mem_biUnion.mpr ⟨i,by simp,hx⟩
    rw [coveredRows]
    refine ⟨_,sub,?_,?_,?_,?_⟩
    · rw [sz]
      exact repairPositive (lo.trans a.1) a.2.1 h
    · exact (card_le_univ _).trans (by simpa using small)
    · rw [sz]
      exact layoutExists lo a.1 a.2.1 h eq (fun x hx =>
        cs x (L.ownersSub w (i::I) (sub hx))) u
    · rw [L.ownersCons lo w i (List.nodup_cons.mp nd).1]
      exact ih (List.nodup_cons.mp nd).2 (fun j hj => bad j (List.mem_cons_of_mem _ hj))

#print axioms Lists.cover
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

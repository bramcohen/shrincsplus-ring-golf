import Uniform2754ChainLateProofDpNode
import Uniform2754ChainLateProofDpConditional
import Uniform2754ChainLateProofGeometry
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

def pairMatches (a : Schedule n j) (t : ℕ) (q : Option (Bool → Fin n)) :=
  ∀ r, q = some r ↔ ∃ d : Fin j, d.val+1 = t ∧ a d = .inr r

def describes (coarse : Bool) (t : ℕ) (b : Node n j) (x : Ticket) (y : Bucket n)
    (a : Schedule n j) (z : Trace n j) :=
  b.history = stateAt coarse k x y a t ∧ b.live = retained k x y a t ∧
    pairMatches a t b.pair ∧ b.cell.target = pathPrefix k x t ∧
    ∀ i, b.cell.lane i =
      if i ∈ b.live ∪ pending a t then pathPrefix k (y i) t
      else inactive k x (y i) (previous z i t)

def compatible (coarse : Bool) (t : ℕ) (b : Node n j) (d : Sample n j) :=
  t ≤ j → ∃ u a, witnesses k p d.1 d.2.1 d.2.2.1 d.2.2.2 u a ∧
    describes k coarse t b (rerank k d.1 u.2) (rerankBucket k d.2.1 u) a d.2.2.1

theorem seed_swap (x : Ticket) (y : Bucket n) (u : Ranks (Fin n)) :
    seedOf k (rerank k x u.2) (rerankBucket k y u) = seedOf k x y := by
  apply Prod.ext
  · exact swapSite _ _ _ _ (by decide : 0 ≤ 44)
  · ext i
    change i ∈ initialSet k (rerank k x u.2) (rerankBucket k y u) ↔ i ∈ initialSet k x y
    have mem (v : Ticket) (b : Bucket n) : i ∈ initialSet k v b ↔ together k v (b i) 0 :=
      ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨mem_univ _,h⟩⟩
    rw [mem,mem]
    simp [together,rerankBucket,swapSite]

theorem describe_zero (coarse : Bool) (x : Ticket) (y : Bucket n) (a : Schedule n j)
    (z : Trace n j) (plan : admissibleStops k x y a (finish z)) :
    describes k coarse 0 (rootNode k j (seedOf k x y)) x y a z := by
  have live : initialSet k x y = retained k x y a 0 := by
    simp [retained,reached,initialSet,selectedSet]
  refine ⟨(initial_state plan coarse).symm,live,?_,?_,?_⟩
  · simp [pairMatches,rootNode]
  · funext v
    simp [rootNode,seedCell,seedOf,pathPrefix]
  · intro i
    funext v
    apply propext
    have hi : i ∈ initialSet k x y ↔ together k x (y i) 0 := by
      simp [initialSet,selectedSet]
    have empty : pending a 0 = ∅ := by simp [pending,pendingAt]
    change ((Event.path k v).site 0 = (Event.path k x).site 0 ↔ i ∈ initialSet k x y) ↔ _
    by_cases m : i ∈ initialSet k x y
    · have yes : i ∈ (rootNode k j (seedOf k x y)).live ∪ pending a 0 := mem_union.mpr (.inl m)
      rw [if_pos yes,iff_true_intro m,iff_true]
      simp [pathPrefix,show (Event.path k (y i)).site 0 = (Event.path k x).site 0 from hi.mp m]
    · have no : i ∉ (rootNode k j (seedOf k x y)).live ∪ pending a 0 := by
        rw [empty,union_empty]
        exact m
      rw [if_neg no,iff_false_intro m,iff_false,previous,inactive,if_pos rfl,offOwner,firstSite k x]

theorem compatible_zero (coarse : Bool) (d : Sample n j) (hd : d ∈ samples k p n j) :
    compatible k p coarse 0 (rootNode k j (seedOf k d.1 d.2.1)) d := by
  intro _
  obtain ⟨u,a,h⟩ := paid_witness k p ((mem_samples k p d).mp hd)
  refine ⟨u,a,h,?_⟩
  rw [←seed_swap k d.1 d.2.1 u]
  exact describe_zero k coarse _ _ _ _ h.2.1

#print axioms compatible_zero
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full

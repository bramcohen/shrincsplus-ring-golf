import Uniform2752NonceReachedPairs

/-! See ReaderPickedWords2752 and NonceLowerCallback2752. -/
namespace Alias29.U2752.LogHeap.Logical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan
open Attached (Layer lower)
open Attached.Route (Picked depth row)
open Attached.Route.LowerCall (Trail)
open Uniform2752.Digest (Place)
open Traverse (Won)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
variable {l : Layer} {I J : Inputs} {G : Heap} {v x : MachineState}
    {p : Place} {a b : Lower.Pairs}

theorem picked_on_trail (av : Picked p l a v) (bv : Trail p l b v) :
    ∀ j ≤ depth p l, a j = b j := by
  have aux (n : ℕ) : ∀ j ≤ depth p l, depth p l - j = n → a j = b j := by
    induction n with
    | zero =>
      intro j hj e
      have eq : j = depth p l := by omega
      rw [eq]
      exact Prod.ext (av.left.symm.trans bv.left) (av.right.symm.trans bv.right)
    | succ n ih =>
      intro j hj e
      have lt : j < depth p l := by omega
      have next := ih (j+1) lt (by omega)
      have same : Lower.chosen (lower l) (row p l) (j+1) a =
          Lower.chosen (lower l) (row p l) (j+1) b := by
        unfold Lower.chosen
        rw [next]
      exact (av.trail.next j lt).symm.trans
        ((congrArg (Lower.children v) same).trans (bv.trail.next j lt))
  exact fun j hj => aux _ j hj rfl

theorem picked_words (left : Won l I G v) (right : Won l J G x)
    (av : Picked p l a v) (bx : Picked p l b x) :
    ∀ j ≤ depth p l, a j = b j ∧
      ∀ c ∈ [(a j).1,(a j).2], ∀ d ∈ ([0,8,16] : List Word),
        v.getMem (c+d) = x.getMem (c+d) := by
  obtain ⟨t,r,vt⟩ := left.view
  obtain ⟨u,s,xu⟩ := right.view
  obtain ⟨e17,e18⟩ := Traverse.RootHit.same r s
  have tr := trail_pairs p r left.links
  have tv : Trail p l (pairsOf l p t) v := by
    apply trail_move tr vt.1 vt.2.1
    intro j hj
    obtain ⟨_,slot⟩ := chosen_slot r left.links p (j := j+1) hj
    exact (view_words r.real vt slot).2.2
  have tx : Trail p l (pairsOf l p t) x := by
    apply trail_move tr (xu.1.trans e17.symm) (xu.2.1.trans e18.symm)
    intro j hj
    obtain ⟨_,slot⟩ := chosen_slot r left.links p (j := j+1) hj
    exact (view_words s.real xu slot).2.2.trans (words_eq r.real s.real slot).2.2.symm
  intro j hj
  have aa := picked_on_trail av tv j hj
  have bb := picked_on_trail bx tx j hj
  refine ⟨aa.trans bb.symm,?_⟩
  rw [aa]
  obtain ⟨fst,snd⟩ := pairs_slots r left.links p hj
  intro c hc d hd
  have occupied : ∃ i, Slot l G i c := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl
    · exact fst
    · exact snd
  obtain ⟨i,slot⟩ := occupied
  have lft := view_words r.real vt slot
  have mid := words_eq r.real s.real slot
  have rgt := view_words s.real xu slot
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl
  · rw [add_zero]
    exact lft.1.trans (mid.1.trans rgt.1.symm)
  · exact lft.2.1.trans (mid.2.1.trans rgt.2.1.symm)
  · exact lft.2.2.trans (mid.2.2.trans rgt.2.2.symm)

#print axioms picked_on_trail
#print axioms picked_words
end Alias29.U2752.LogHeap.Logical

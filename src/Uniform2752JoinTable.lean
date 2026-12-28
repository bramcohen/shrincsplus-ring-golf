import Uniform2752JoinNetwork
import Uniform2752JoinSplit

/-! Apply the two-pass bound on the original reply table. Each consumer
names its own embedding and a bounded list computed outside that embedding.
The event uses actual list membership and equality of the full node values. -/

namespace Uniform2752.JoinTable
open Alias29.Contest ShrincsGolfCandidate.Match
open Uniform2752.JoinSplit
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {X I : Type} {n : ℕ}

/-- The list may contain repeated slots and may be empty. -/
structure Selection (X I : Type) (n : ℕ) where
  addr : I ↪ X
  calls : Outside addr → List I
  bound : ∀ v, (calls v).length ≤ n

namespace Selection

def clash (s : Selection X I n) (l : ℕ) (g : X → Answer) : Prop :=
  let A := s.calls (fun x => g x.val)
  ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ value l (g (s.addr y)) = value l (g (s.addr x))

variable [Nonempty I]

def pad (s : Selection X I n) (v : Outside s.addr) (i : Fin n) : I :=
  (s.calls v)[i.val]?.getD (Classical.arbitrary I)

theorem hit (s : Selection X I n) (v : Outside s.addr) {x : I} (hx : x ∈ s.calls v) :
    ∃ i, s.pad v i = x := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
  refine ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt (s.bound v)⟩, ?_⟩
  unfold pad
  simp only [List.getElem?_eq_getElem i.isLt, Option.getD_some]
  rfl

def rootSeen (s : Selection X I 43952) (p : Prefix s.addr 120)
    (k : JoinNetwork.Slot) : I := s.pad p.1 (finProdFinEquiv k)

theorem root_hit (s : Selection X I 43952) (v : Outside s.addr) {x : I}
    (hx : x ∈ s.calls v) : ∃ k : JoinNetwork.Slot, s.pad v (finProdFinEquiv k) = x := by
  obtain ⟨i,hi⟩ := s.hit v hx
  obtain ⟨k,hk⟩ := (finProdFinEquiv (m := 8) (n := 5494)).surjective i
  exact ⟨k, by rw [hk]; exact hi⟩

theorem root_imp (s : Selection X I 43952) (g : X → Answer) (bad : s.clash 120 g) :
    JoinNetwork.twin (split (by decide : 120 ≤ 128) s.addr) s.rootSeen g := by
  obtain ⟨x,hx,y,hy,ne,e⟩ := bad
  obtain ⟨a,ha⟩ := s.root_hit (fun z => g z.val) hx
  obtain ⟨b,hb⟩ := s.root_hit (fun z => g z.val) hy
  refine ⟨a,b,?_,Fin.ext ?_⟩
  · simpa only [rootSeen, outside, ha, hb] using ne
  · rw [denotes, denotes]
    simpa only [rootSeen, outside, ha, hb] using e

variable [Fintype X] [Fintype I] [DecidableEq I]

def smallGroup (s : Selection X I 10988) {l : ℕ} (h : l ≤ 128) :=
  group h s.addr s.pad (by simp)

theorem small_imp (s : Selection X I 10988) {l : ℕ} (h : l ≤ 128)
    (g : X → Answer) (bad : s.clash l g) : (s.smallGroup h).clash g := by
  obtain ⟨x,hx,y,hy,ne,e⟩ := bad
  obtain ⟨a,ha⟩ := s.hit (fun z => g z.val) hx
  obtain ⟨b,hb⟩ := s.hit (fun z => g z.val) hy
  apply (group_iff h s.addr s.pad (by simp) g).mpr
  exact ⟨a,b,by rw [ha,hb]; exact ne,by rw [ha,hb]; exact e⟩

end Selection

variable {J : Type} (root : Selection X I 43952) (rest : J → Selection X I 10988)
  (width : J → ℕ)

def other (g : X → Answer) : Prop :=
  root.clash 120 g ∨ ∃ j, (rest j).clash (width j) g

theorem other_le [Fintype X] [Fintype I] [Nonempty I] [DecidableEq I] [Fintype J]
    [Fintype Answer] (count : Fintype.card J ≤ 990)
    (hl : ∀ j, width j = 119 ∨ width j = 120) :
    pr (other root rest width) ≤ 1 / 2^86 := by
  have fits (j : J) : width j ≤ 128 := by rcases hl j with h | h <;> omega
  refine (pr_mono ?_).trans (JoinNetwork.other_le (split (by decide : 120 ≤ 128) root.addr)
    root.rootSeen (fun j => (rest j).smallGroup (fits j)) count hl)
  intro g h
  rcases h with e | ⟨j,e⟩
  · exact Or.inl (root.root_imp g e)
  · exact Or.inr ⟨j,(rest j).small_imp (fits j) g e⟩

#print axioms Selection.hit
#print axioms Selection.root_imp
#print axioms Selection.small_imp
#print axioms other_le
end
end Uniform2752.JoinTable

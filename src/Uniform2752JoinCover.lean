import Uniform2752JoinSupply

/-! Construct the lower-tree shortage cover on the single answer table.
Failure includes a twin or too few matching pairs in the uncensored
recovery. Connecting completed scans to the register machine is separate. -/
namespace Uniform2752.JoinCover
open Uniform2752.Trees Uniform2752.JoinReplay Uniform2752.JoinClean
open Uniform2752.JoinProducer Uniform2752.JoinPackets Uniform2752.JoinReady
open Uniform2752.JoinHeap Uniform2752.JoinTails Uniform2752.JoinSupply
open ShrincsGolfCandidate.Match
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable (i : Fin 3) (w : PacketWord) (f : Tree.Prepare)

def tree : Tree := ⟨i.castSucc,w⟩

theorem shape : JoinRows.layout (tree i w).layer = ht i := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

def fail (g : G) :=
  ¬ NoTwins (tree i w) f g 1 (ht i) ∨
    ((scan (tree i w) f).run g 1 (ht i)).batch.length < (ht i).out

variable [Fintype PacketWord]

/-- A total lookup, including positions outside the charged sites. -/
def lookup (d : Fin 8) (z : ℕ × Shape) : Reads X i d :=
  let T := tree i w
  let fallback := draw T f ⟨1,by have h := sizes T.layer; omega⟩ (.leaf 0) (.leaf 0) i d
  match z with
  | (u,.join _ _ _ a b) =>
    if h : 1 ≤ u ∧ u < leaves T.layer then draw T f ⟨u,h⟩ a b i d else fallback
  | _ => fallback

def atSite (p : sites i) : Reads X i p.val.1 :=
  lookup i w f p.val.1 (locate 1 (ht i) p.val.1.val p.val.2.val)

theorem ready (g : G) (ok : ∀ p : sites i, ¬ (atSite i w f p).short g) :
    Ready (tree i w) f g 1 (ht i) := by
  intro d k u m n c a b hk here hm hu hi ul ur nl nr
  obtain ⟨p,hd,hk',eq⟩ := site_of hk (charged 1 (ht i) d k u m n c a b here hm)
  have full := ok p
  unfold atSite at full
  rw [hk',hd,here] at full
  simp only [lookup, dif_pos hu] at full
  have e := Nat.le_of_not_lt (mt (test (tree i w) f ⟨u,hu⟩ a b g i p.val.1 hi ul ur
    (nl.trans (congrArg (fun z : ℕ × ℕ × ℕ => z.2.1) eq).symm)
    (nr.trans (congrArg (fun z : ℕ × ℕ × ℕ => z.2.1) eq).symm)).mpr full)
  unfold profile at eq
  simp only [Prod.mk.injEq] at eq
  rw [eq.1,eq.2.2] at e
  exact e

theorem covers (g : G) (h : fail i w f g) :
    (∃ p : sites i, (atSite i w f p).short g) ∨
      JoinAll.other (tree i w) f (decode (tree i w)) combine g := by
  by_cases twins : NoTwins (tree i w) f g 1 (ht i)
  · left
    by_contra none
    have e := enough (tree i w) f g 1 (ht i) (layouts i) twins
      (ready i w f g (fun p bad => none ⟨p,bad⟩))
    exact (Nat.ne_of_lt (h.resolve_left (not_not.mpr twins))) e
  · right
    apply covered
    rwa [shape]

#print axioms ready
#print axioms covers
omit [Fintype PacketWord] in
private theorem uniform {Ω : Type} {a : Fintype Ω} {P : Ω → Prop} {c : ℝ}
    (h : @pr Ω a P ≤ c) (b : Fintype Ω) : @pr Ω b P ≤ c := by
  have e : b = a := Subsingleton.elim _ _
  subst b
  exact h

variable [Fintype X] [Fintype JoinSplit.Answer]

/-- The collision union ranges over all consumers, independently of
the charged sites used for the padded match-count draws. -/
def cover :=
  Reads.cover (sites i) (atSite i w f) (fail i w f)
    (JoinAll.other (tree i w) f (decode (tree i w)) combine)
    (by
      have bound := uniform (JoinAll.other_le (tree i w) f (decode (tree i w)) combine)
      exact bound _)
    (covers i w f)

#print axioms cover
end
end Uniform2752.JoinCover

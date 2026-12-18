import Alias29ColumnPhysical
import Alias29PkPhysical
namespace Alias29.Shortage.Final
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Alias29.Images Short2755.Primary.RootGame.Alias29.External.Experiment
open OracleComp OracleSpec Alias29.Contest
open scoped Classical
set_option maxRecDepth 14000
set_option maxHeartbeats 1050000
set_option exponentiation.threshold 10000
noncomputable section

def book : Finset Query := Finset.univ.image (Pk.repeatQ 1)
theorem mem_book (q : Query) : q ∈ book ↔ ∃ a, Pk.repeatQ 1 a = q := by
  simp only [book,Finset.mem_image,Finset.mem_univ,true_and]
attribute [local irreducible] book siteBook

theorem final_mem (a : Ans) : Pk.repeatQ 1 a ∈ book := (mem_book _).mpr ⟨_,rfl⟩
theorem first_out (a : Ans) : Pk.repeatQ 0 a ∉ book := by
  intro h
  obtain ⟨b,e⟩ := (mem_book _).mp h
  have eq := congrArg (fun q : Query => unpackWord q.2 0) e
  simp only [Pk.repeatQ,query_word 1 (by decide) _ (j:=0) (by decide)] at eq
  exact (by decide : Pk.header 1 ≠ Pk.header 0) eq

abbrev Pair := BitVec 128 × BitVec 128
theorem start_out (p : Pair) : Pk.merge p ∉ book := by
  intro h
  obtain ⟨b,e⟩ := (mem_book _).mp h
  have eq := congrArg (fun q : Query => unpackWord q.2 0) e
  simp only [Pk.repeatQ,Pk.merge,query_word 1 (by decide) _ (j:=0) (by decide)] at eq
  exact (by decide : Pk.header 1 ≠ 0x80003200) eq

theorem disjoint {q : Query} (h : q ∈ siteBook) : q ∉ book := by
  intro e
  obtain ⟨a,rfl⟩ := (mem_book _).mp e
  exact repeat_out 1 a h

variable {D : Finset Query}
def table (x : D → Ans) : Hash := extend D ∅ x
theorem on_table (x : D → Ans) (q : Query) (h : q ∈ D) : table x q = x ⟨q,h⟩ := by
  unfold table extend
  rw [dif_pos h]
  rfl

def Agree (x y : D → Ans) : Prop := ∀ d : D, d.val ∉ book → y d = x d
theorem Agree.same {x y : D → Ans} (e : Agree x y) (q : Query) (h : q ∉ book) :
    table y q = table x q := by
  unfold table extend
  split
  next hd => rw [e ⟨q,hd⟩ h]
  rfl

variable (tree : OracleComp HashSpec Pk.Top)
def pair (x : D → Ans) : Pair := (evalWithAnswerFn (table x) tree).getD (0,0)
def Stable (D : Finset Query) : Prop := ∀ x y : D → Ans, Agree x y → pair tree y = pair tree x
def address (x : D → Ans) :=
  Pk.repeatQ 1 (table x (Pk.repeatQ 0 (table x (Pk.merge (pair tree x)))))

theorem address_eq (st : Stable tree D) {x y : D → Ans} (h : Agree x y) :
    address tree y = address tree x := by
  unfold address
  rw [st x y h,h.same _ (start_out _),h.same _ (first_out _)]

def placement (inc : book ⊆ D) (st : Stable tree D) : Placement D Unit where
  pick x := ⟨fun _ => ⟨address tree x,inc (final_mem _)⟩,fun _ _ _ => rfl⟩
  fixed x y h := by
    apply Function.Embedding.ext
    intro u
    apply Subtype.ext
    change address tree y = address tree x
    apply address_eq tree st
    intro d hd
    apply h
    intro j eq
    apply hd
    rw [← eq]
    exact final_mem _

theorem eval_plan (x : D → Ans) : evalWithAnswerFn (table x) (Pk.kgPlan tree) =
    Pk.pkRootOf (pair tree x) (table x (address tree x)) := by
  simp only [Pk.kgPlan,Pk.root,Pk.repeats,ShrincsGolfCandidate.S2795.Scheme.hQuery,
    evalWithAnswerFn_bind,evalWithAnswerFn_pure]
  rfl

theorem actual {sk : SecretKey} (ht : Pk.Required tree sk) (inc : book ⊆ D) (st : Stable tree D)
    (x : D → Ans) (a : Ans) :
    let y := (placement tree inc st).install x (fun _ => a)
    (evalWithAnswerFn (table y) (candidate.run .keygen sk)).output =
      some (Pk.pkRootOf (pair tree x) a) := by
  intro y
  let p := placement tree inc st
  have eq : Agree x y := by
    intro d hd
    apply dif_neg
    rintro ⟨j,e⟩
    apply hd
    rw [← e]
    exact final_mem _
  rw [(Pk.kgPhysical ht (table y)).1,eval_plan,st x y eq,address_eq tree st eq,
    on_table y (address tree x) (inc (final_mem _))]
  exact congrArg (fun z => some (Pk.pkRootOf (pair tree x) z)) (p.fresh x (fun _ => a) ())
#print axioms actual
end
end Alias29.Shortage.Final

import Uniform2752Raw
import Uniform2752Tree
namespace Uniform2752.Reuse.Tree
open Alias29.Shortage (Ans)
open Uniform2752.Residues Uniform2752.Clash
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

structure Source (a : Shape) (n : ℕ) where
  J : Type
  A : Type
  [jf : Fintype J]
  [af : Fintype A]
  [ai : Inhabited A]
  xs : (J → Ans) → List A
  replay : ∀ {Ω E : Type} [Fintype E] [Nonempty E] (e : Ω ≃ E × (J → Ans)),
      Run Ω a (fun o => xs (e o).2)

namespace Source
variable {a b : Shape} {n : ℕ}

def tip (n : ℕ) (pos : 0 < n) : Source (.leaf n) n where
  J := Empty
  A := Fin n
  ai := ⟨⟨0,pos⟩⟩
  xs _ := List.finRange n
  replay _ := .leaf (fun _ => ⟨List.nodup_finRange _,List.length_finRange⟩)

theorem indices {A B : Type} [Inhabited A] (tag : A → B) (xs : List A)
    (len : xs.length = n) :
    List.ofFn (fun i : Fin n => tag (xs.getD i.val default)) = xs.map tag := by
  apply List.ext_getElem
  · simp [len]
  · intro i hi hi'
    have h : i < xs.length := by simpa using hi'
    rw [List.getElem_ofFn,List.getElem_map]
    exact congrArg tag (List.getD_eq_getElem _ _ h)

variable (L : Source a n) (R : Source b n)
abbrev Below := (L.J → Ans) × (R.J → Ans)
abbrev Keys := L.A ⊕ R.A
abbrev Addresses := (L.J ⊕ R.J) ⊕ Keys L R

def parse : (Addresses L R → Ans) ≃ Below L R × (Keys L R → Ans) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).prodCongr (Equiv.refl _))

def address (p : Below L R) : Fin n ⊕ Fin n → Keys L R :=
  let _ := L.ai
  let _ := R.ai
  Sum.elim (fun i => .inl ((L.xs p.1).getD i.val default))
           (fun i => .inr ((R.xs p.2).getD i.val default))

structure Early where
  cap : n ≤ 10988
  left : Below L R → List L.A
  right : Below L R → List R.A
  lenL : ∀ p, (left p).length ≤ n
  lenR : ∀ p, (right p).length ≤ n

variable {E Ω : Type} (f : Early L R)
def raw (e : Ω ≃ E × (Below L R × (Keys L R → Ans))) :
    Raw Ω (E × Below L R) (Keys L R) n := by
  exact {
    split := e.trans (Equiv.prodAssoc _ _ _).symm
    address := fun p => address L R p.2
    first := fun p => ((f.left p.2).map Sum.inl) ++ ((f.right p.2).map Sum.inr)
    fits := by
      intro p
      rw [List.length_append,List.length_map,List.length_map]
      exact Nat.add_le_add (f.lenL _) (f.lenR _)
    cap := by exact f.cap
  }
def leftPart : E × (Below L R × (Keys L R → Ans)) ≃
    (E × (R.J → Ans) × (Keys L R → Ans)) × (L.J → Ans) where
  toFun z := ((z.1,z.2.1.2,z.2.2),z.2.1.1)
  invFun z := (z.1.1,(z.2,z.1.2.1),z.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def rightPart : E × (Below L R × (Keys L R → Ans)) ≃
    (E × (L.J → Ans) × (Keys L R → Ans)) × (R.J → Ans) where
  toFun z := ((z.1,z.2.1.1,z.2.2),z.2.1.2)
  invFun z := (z.1.1,(z.1.2.1,z.2),z.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {l m : ℕ}
def eval (hl : l ≤ 128) (hm : 0 < m) (t : ℕ)
    (z : Below L R × (Keys L R → Ans)) : List (Fin (131*2^l) × Fin (131*2^l)) := by
  let _ := L.af
  let _ := R.af
  let _ := L.jf
  let _ := R.jf
  let e := Equiv.refl (Unit × (Below L R × (Keys L R → Ans)))
  exact ((raw L R f e).node hl hm t).twoPass ((),z)
    ((f.left z.1).map Sum.inl) ((f.right z.1).map Sum.inr)

def combine (width : l = 119 ∨ l = 120) (hm : 0 < m) (t : ℕ) :
    Source (.join m n t a b) t := by
  let _ := L.af
  let _ := R.af
  let _ := L.jf
  let _ := R.jf
  let _ := L.ai
  let _ := R.ai
  have hl : l ≤ 128 := by omega
  refine { J := Addresses L R
           A := Fin (131*2^l) × Fin (131*2^l)
           xs := fun h => eval L R f hl hm t (parse L R h)
           replay := ?_ }
  intro Ω E ef en e
  let z := e.trans ((Equiv.refl E).prodCongr (parse L R))
  let j := (raw L R f z).node hl hm t
  have left := L.replay (z.trans (leftPart L R))
  have right := R.replay (z.trans (rightPart L R))
  refine Run.join j width ?_ left right _ ?_
  · refine ⟨Function.Embedding.refl _,?_⟩
    intro o h k
    exact ⟨indices Sum.inl _ h.2,indices Sum.inr _ k.2⟩
  · intro o c
    apply j.twoPass_eq o ((f.left (z o).2.1).map Sum.inl) ((f.right (z o).2.1).map Sum.inr)
    · intro x hx
      exact (raw L R f z).includes hl hm t o x (List.mem_append_left _ hx)
    · intro x hx
      exact (raw L R f z).includes hl hm t o x (List.mem_append_right _ hx)
    · exact c
#print axioms Uniform2752.Reuse.Tree.Source.indices
#print axioms Uniform2752.Reuse.Tree.Source.combine
end Source
end
end Uniform2752.Reuse.Tree

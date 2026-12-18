import Uniform2754HighSourcePlace
import Uniform2754HighSourceRoles
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
open Contacts Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 3000000
variable (k : Fin 3) {n : ℕ} (x : Ticket) (i : ℕ)
    (g : List Cover.Tile) (f : Fin g.length ↪ Fin n)
    (p : Fin g.length) (t : Fin 46) (cut : ℕ) (out : Bool)

def beforeSuffix (b : Bucket n) :=
  First (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) i ∧
    ∀ l, occupied k x i (g.get l) (b (f l))

def shadow (z : PairDraw n) :=
  beforeSuffix k x i g f z.1 ∧
  ∃ a, bridge t cut out a (z.1 (f p)) z.2 ∧
    suffix k n x i (Function.update z.1 (f p) a)

theorem preserveFront (tr : g ∈ Cover.triples)
    (ts : t.val=i+1+(g.get p).1) (cc : t.val/4≤cut)
    (b : Bucket n) (y : Ticket) (u : beforeSuffix k x i g f b)
    (q : known t cut y (b (f p))) :
    beforeSuffix k x i g f (Function.update b (f p) y) := by
  have bound : ∀ r ∈ Cover.triples, ∀ z ∈ r, z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 2 := by decide
  obtain ⟨a,l,r⟩ := bound g tr _ (List.get_mem g p)
  have e (j) : clean k x i (b j) (Function.update b (f p) y j) := by
    by_cases h : j=f p
    · subst j
      rw [Function.update_self]
      exact Or.inr ⟨t,(g.get p).1,(g.get p).2,ts,a,l,r,u.2 p,q.1,q.2.1,
        fun j w => q.2.2 j (w.trans_le cc)⟩
    exact Or.inl (Function.update_of_ne h _ _).symm
  refine ⟨(cleanFirst k x i _ _ e).mpr u.1,?_⟩
  intro j
  by_cases h : j=p
  · subst j
    rw [Function.update_self,occupied,knownSite k q _ ts.ge]
    exact u.2 p
  rw [Function.update_of_ne (fun r => h (f.injective r))]
  exact u.2 j

theorem shadowPrice (tr : g ∈ Cover.triples)
    (ts : t.val=i+1+(g.get p).1) (cc : t.val/4≤cut) :
    probability (fixedRole k x i g f) ≤ probability (shadow k x i g f p t cut out) := by
  apply placeCost (f p) t cut out
  intro b y z h q
  refine ⟨preserveFront k x i g f p t cut tr ts cc b y ⟨h.1.1,h.2⟩ q.1,b (f p),?_,?_⟩
  · simpa only [Function.update_self] using q
  simpa using h.1.2
#print axioms shadowPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck

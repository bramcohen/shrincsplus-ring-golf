import Uniform2754CallsProducts

/-! Read the physical table through distinct keys. -/
namespace Uniform2754.Calls.Reader
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section
set_option maxHeartbeats 300000

variable {K L A B V : Type} [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
    [Fintype A] [Fintype B] [Fintype V] [Nonempty V]
    {D E U : K → Prop}

def observe (x : Reader K V A D) (f : A → B) (h : Fair f) : Reader K V B D where
  get t := f (x.get t)
  localRead _ _ e := congrArg f (x.localRead _ _ e)
  law F := (x.law (F ∘ f)).trans (h F)

def expand (x : Reader K V A D) (h : ∀ k, D k → U k) : Reader K V A U where
  get := x.get
  localRead _ _ e := x.localRead _ _ (fun k hk => e k (h k hk))
  law := x.law

def together (x : Reader K V A D) (y : Reader K V B E)
    (sep : ∀ k, D k → E k → False) : Reader K V (A × B) (fun k => D k ∨ E k) :=
  x.bind (fun _ => y) sep

variable [DecidableEq V]

def via (x : Reader K V A D) (e : K ↪ L) {R : L → Prop}
    (hr : ∀ k, D k → R (e k)) : Reader L V A R where
  get t := x.get (t ∘ e)
  localRead _ _ h := x.localRead _ _ fun k hk => h (e k) (hr _ hk)
  law F := (Fair.restrict e (F ∘ x.get)).trans (x.law F)

def table (e : L ↪ K) (h : ∀ l, D (e l)) : Reader K V (L → V) D where
  get t := t ∘ e
  localRead _ _ eq := funext fun l => eq _ (h l)
  law := Fair.restrict e

/-- With the product split fixed, the two factors are independent. -/
def two (e : (L ⊕ A) ↪ K) (h : ∀ l, D (e l)) [DecidableEq A] :
    Reader K V ((L → V) × (A → V)) D :=
  (table e h).observe _ (Fair.equiv (Equiv.sumArrowEquivProdArrow L A V))

def triple (e : ((L ⊕ L) ⊕ L) ↪ K) (h : ∀ l, D (e l)) :
    Reader K V (((L → V) × (L → V)) × (L → V)) D :=
  (two e h).observe _ ((Fair.equiv (Equiv.sumArrowEquivProdArrow L L V)).prod
    (g:=@id (L → V)) (fun _ => rfl))

def enumeration {T : Type} {a b : Fintype T}
    (x : @Reader K V T _ _ _ a D) : @Reader K V T _ _ _ b D :=
  ⟨@Reader.get _ _ _ _ _ _ a _ x, @Reader.localRead _ _ _ _ _ _ a _ x,
   by
     have e : a = b := Subsingleton.elim _ _
     subst b
     exact @Reader.law _ _ _ _ _ _ a _ x⟩

#print axioms triple
end
end Uniform2754.Calls.Reader

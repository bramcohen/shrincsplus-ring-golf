import Uniform2754CallsIndexed
import Uniform2754CallsUpper
import Uniform2754CallsAccess

/-! Keep the analytical completions in a separate summand. They cannot
change a physical packet or consume a signer call. -/
namespace Uniform2754.Calls.Wire
open Alias29.Shortage (Ans)
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section
set_option maxHeartbeats 370000
set_option maxRecDepth 2600
set_option exponentiation.threshold 600

abbrev ExtraKey := (Pair ⊕ Pair) ⊕ Pair
abbrev Cell := Packet ⊕ (Place × Fin 64 × ExtraKey)
abbrev Draw := Cell → Ans

def physical : Packet ↪ Cell := ⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩

def pad (p : Place) (o : Fin 64) : ExtraKey ↪ Cell :=
  ⟨fun j => .inr (p,o,j),fun _ _ e => congrArg (fun u => u.2.2) (Sum.inr.inj e)⟩

def actual (p : Place) (o : Fin 64) : Cell → Prop
  | .inl k => ownerRegion (widen p) o k
  | .inr _ => False

def extra (p : Place) (o : Fin 64) : Cell → Prop
  | .inl _ => False
  | .inr (q,i,_) => p = q ∧ o = i

def privateAt (p : Place) (o : Fin 64) (k : Cell) := actual p o k ∨ extra p o k

def key (p : Place) (c : Channel) : Pair ↪ Cell where
  toFun x := .inl ⟨upper p c x.1.toFin x.2.toFin,upper_bound ..⟩
  inj' := by
    intro a b h
    have e : upper p c a.1.toFin a.2.toFin = upper p c b.1.toFin b.2.toFin :=
      congrArg Fin.val (Sum.inl.inj h)
    obtain ⟨_,_,x,y⟩ := upper_unique e
    exact Prod.ext (BitVec.equivFin.injective x) (BitVec.equivFin.injective y)

def upperAt (p : Place) (c : Channel) (k : Cell) := ∃ x, key p c x = k

theorem upper_distinct {p q c d k} (a : upperAt p c k) (b : upperAt q d k) :
    p = q ∧ c = d := by
  obtain ⟨x,rfl⟩ := a
  obtain ⟨y,h⟩ := b
  have e : upper p c x.1.toFin x.2.toFin = upper q d y.1.toFin y.2.toFin :=
    congrArg Fin.val (Sum.inl.inj h.symm)
  exact ⟨(upper_unique e).1,(upper_unique e).2.1⟩

theorem private_distinct {p q o i k} (a : privateAt p o k) (b : privateAt q i k) :
    p = q ∧ o = i := by
  cases k with
  | inl k =>
    simp only [privateAt,actual,extra,or_false] at a b
    have h := owner_unique a b
    exact ⟨Fin.ext (congrArg (@Fin.val (2^48)) h.1),h.2⟩
  | inr u =>
    simp only [privateAt,actual,extra,false_or] at a b
    exact ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩

theorem distinct {p q o c k} (a : privateAt p o k) (b : upperAt q c k) : False := by
  obtain ⟨x,rfl⟩ := b
  have ha : ownerRegion (widen p) o ⟨upper q c x.1.toFin x.2.toFin,upper_bound ..⟩ :=
    a.resolve_right (fun h => h)
  rcases ha with ha|⟨r,_,_,e⟩
  · obtain ⟨r,_,_,e⟩ := belongs ha
    exact upper_ring _ _ _ _ _ e.symm
  · exact upper_root _ _ _ _ _ e.symm

variable (p : Place) (w : Width) (o : Fin 64)

def raw (l r : Base) : Reader Cell Ans (Bundle w) (actual p o) :=
  (owner w (widen p) o l r).via physical (fun _ h => h)

def fills : Reader Cell Ans Pads (extra p o) :=
  Reader.triple (pad p o) (fun _ => ⟨rfl,rfl⟩)

private def couple {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    {D E : Cell → Prop} (a : Reader Cell Ans A D) (b : Reader Cell Ans B E)
    (sep : ∀ k, D k → E k → False) (f : A × B → C)
    {t : Fintype (A × B)} (law : @Fair _ _ t _ f) :
    Reader Cell Ans C (fun k => D k ∨ E k) :=
  (Reader.enumeration (b:=t) (a.together b sep)).observe f law

def leaf (l r : Base) : Reader Cell Ans (Indexed (privateShape w)) (privateAt p o) :=
  couple (raw p w o l r) (fills p o) (by intro k; cases k <;> simp [actual,extra])
    (ownerTape w) (owner_law w)

def channel (c : Channel) : Reader Cell Ans Answers (upperAt p c) :=
  Reader.enumeration (Reader.table (key p c) (fun a => ⟨a,rfl⟩))

theorem leaf_eq (l r : Base) (h : Draw) :
    (leaf p w o l r).get h = ownerTape w
      ((owner w (widen p) o l r).get (h ∘ physical), (fills p o).get h) := rfl

theorem channel_eq (c : Channel) (h : Draw) (x : Pair) :
    (channel p c).get h x = h (key p c x) := rfl

#print axioms leaf
#print axioms distinct
#print axioms channel_eq
end
end Uniform2754.Calls.Wire

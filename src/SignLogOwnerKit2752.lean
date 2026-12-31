import SignLogOwnerRecode2752

/-! Disjoint nondraw packet sites. See SignLogOwnerModel2752.md. -/
noncomputable section
namespace Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open Alias29.Shortage (Ans)
open Uniform2754.Shortage (profile)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

structure Built {P Q V : Type} (e : P ↪ Q) (s : Shape) (dec : Ans → V) where
  tree : TreeModel Q V
  fits : Fits tree s
  inside : tree.region ⊆ Set.range e
  decoder : tree.outDec = dec

structure Kit (V : Type) (s : Shape) (dec : Ans → V) where
  Port : Type
  build : ∀ {Q : Type} (e : Port ↪ Q), Built e s dec

variable {A B Q V W : Type} {s : Shape} {d : Ans → V}

def lhs (e : (A ⊕ B) ↪ Q) : A ↪ Q :=
  ⟨fun a => e (.inl a),fun _ _ eq => Sum.inl.inj (e.injective eq)⟩

def rhs (e : (A ⊕ B) ↪ Q) : B ↪ Q :=
  ⟨fun b => e (.inr b),fun _ _ eq => Sum.inr.inj (e.injective eq)⟩

theorem separate (e : (A ⊕ B) ↪ Q) {L R : Set Q}
    (l : L ⊆ Set.range (lhs e)) (r : R ⊆ Set.range (rhs e)) : Disjoint L R := by
  apply Set.disjoint_left.mpr
  intro q h k
  obtain ⟨a,ha⟩ := l h
  obtain ⟨b,hb⟩ := r k
  have eq : Sum.inl a = (Sum.inr b : A ⊕ B) := e.injective (ha.trans hb.symm)
  cases eq

theorem includeBoth (e : (A ⊕ B) ↪ Q) {L R : Set Q}
    (l : L ⊆ Set.range (lhs e)) (r : R ⊆ Set.range (rhs e)) : L ∪ R ⊆ Set.range e := by
  rintro q (h|h)
  · obtain ⟨a,ha⟩ := l h
    exact ⟨.inl a,ha⟩
  · obtain ⟨b,hb⟩ := r h
    exact ⟨.inr b,hb⟩

def Kit.map (K : Kit V s d) (f : V → W) (g : W → V)
    (back : ∀ a, g (f (d a)) = d a) : Kit W s (fun a => f (d a)) where
  Port := K.Port
  build e :=
    let X := K.build e
    have inv : ∀ a, g (f (X.tree.outDec a)) = X.tree.outDec a := by rw [X.decoder]; exact back
    ⟨recode X.tree f g inv,recode_fits X.tree f g inv X.fits,X.inside,
      funext fun a => congrArg f (congrFun X.decoder a)⟩

variable [DecidableEq V]

def Kit.single (n : ℕ) (dec : Ans → V)
    (low : ∀ a b, dec a = dec b → lowBits 119 a = lowBits 119 b) : Kit V (.leaf n) dec where
  Port := Fin n
  build e := ⟨TreeModel.singleTip n e dec low,leaf n e dec low,Set.Subset.rfl,rfl⟩

def Kit.unary (K : Kit V s d) (same : s.old = s.cap) (done : s.extra = [])
    (dec : Ans → V) (low : ∀ a b, dec a = dec b → lowBits 119 a = lowBits 119 b) :
    Kit V (.step s) dec where
  Port := K.Port ⊕ V
  build e :=
    let X := K.build (lhs e)
    have away := separate e X.inside Set.Subset.rfl
    ⟨TreeModel.unaryStep X.tree (rhs e) away dec low,
      step X.fits same done (rhs e) away dec low,includeBoth e X.inside Set.Subset.rfl,rfl⟩

def Kit.pair (K : Kit V s d) {b : ℕ} (hb : b ≤ 256) (agree : V → V → Bool)
    (o n : ℕ) (le : o ≤ n)
    (bits : ∀ a y, agree (d a) (d y) = decide (lowBits b a = lowBits b y))
    (dec : Ans → V) (low : ∀ a y, dec a = dec y → lowBits 119 a = lowBits 119 y) :
    Kit V (.join b o n s) dec where
  Port := (K.Port ⊕ K.Port) ⊕ (V × V)
  build e :=
    let L := K.build (lhs (lhs e))
    let R := K.build (rhs (lhs e))
    have apart := separate (lhs e) L.inside R.inside
    have first := includeBoth (lhs e) L.inside R.inside
    have away := separate e first Set.Subset.rfl
    have matchesBits : ∀ a y, agree (L.tree.outDec a) (R.tree.outDec y) =
        decide (lowBits b a = lowBits b y) := by rw [L.decoder,R.decoder]; exact bits
    ⟨TreeModel.joinNode agree o n le L.tree R.tree apart (rhs e) away dec low,
      join L.fits R.fits hb agree o n le matchesBits apart (rhs e) away dec low,
      includeBoth e first Set.Subset.rfl,rfl⟩

#print axioms separate
#print axioms includeBoth
#print axioms Kit.map
#print axioms Kit.single
#print axioms Kit.unary
#print axioms Kit.pair
end Uniform2752.GiveUp.LogRows.Orders.OwnerModel
end

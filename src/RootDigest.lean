import RootDecode
namespace Placement.Decode
open ShrincsGolfCandidate.CodeW Finset Alt131
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 5000

abbrev Raw := Fin (2^RAW)
abbrev Six := Fin (255^6)
abbrev Body := (Raw × Fin base) × (Six × Six)
abbrev Fiber := Fin Q2 × Fin K_MSG
abbrev Accepted := Body × Fiber
abbrev Residue := Fin T_MSG
abbrev Location := Fin Z

-- Explicit pack order for a candidate parser. Split off the 29 raw
-- position bits and the two odd factors. The other raw bits hold the
-- route. The three rank groups contribute low, middle and high ranks.
def split : Body ≃ Location × Packet :=
  let raw : Raw ≃ Fin (2^29) × Fin (2^52) :=
    (finCongr (by decide : 2^RAW = 2^29*2^52)).trans finProdFinEquiv.symm
  let first : Fin base ≃ Fin (O1*O3) × Fin (255^3) :=
    (finCongr (by decide : base = O1*O3*255^3)).trans finProdFinEquiv.symm
  let pos : (Fin (2^29) × Fin (O1*O3)) ≃ Location :=
    finProdFinEquiv.trans (finCongr (by decide : 2^29*(O1*O3) = Z))
  let ranks : (Fin (255^3) × (Six × Six)) ≃ Fin (255^15) :=
    ((Equiv.prodComm _ _).trans ((Equiv.prodCongr
      ((Equiv.prodComm _ _).trans finProdFinEquiv) (Equiv.refl _)).trans finProdFinEquiv)).trans
        (finCongr (by decide : 255^6*255^6*255^3 = 255^15))
  let a := (Equiv.prodCongr raw first).trans (Equiv.prodProdProdComm _ _ _ _)
  let b := (Equiv.prodCongr a (Equiv.refl (Six × Six))).trans (Equiv.prodAssoc _ _ _)
  b.trans (Equiv.prodCongr pos ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) ranks)))

def acceptSplit : Accepted ≃ Location × (Packet × Fiber) :=
  (Equiv.prodCongr split (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)

-- Inject a bounded mixed-radix digit into a (possibly wider) field.
def fit {m n : ℕ} (h : m ≤ n) : Fin m ↪ Fin n :=
  ⟨fun x => ⟨x.val,x.isLt.trans_le h⟩,fun _ _ e => Fin.ext (congrArg (@Fin.val n) e)⟩

abbrev Limbs := Raw × Fin (2^W1) × Fin (2^W2) × Fin (2^W3)
def gate : Fin K_MSG × Residue ↪ Fin Q1 × Fin Q3 :=
  (finProdFinEquiv.toEmbedding.trans
    (fit (by decide : K_MSG*T_MSG ≤ Q1*Q3))).trans finProdFinEquiv.symm.toEmbedding

def limb1 : Fin Q1 × Fin base ↪ Fin (2^W1) :=
  finProdFinEquiv.toEmbedding.trans (fit (by decide))
def limb2 : Fin Q2 × Six ↪ Fin (2^W2) :=
  finProdFinEquiv.toEmbedding.trans (fit (by decide))
def limb3 : Fin Q3 × Six ↪ Fin (2^W3) :=
  finProdFinEquiv.toEmbedding.trans (fit (by decide))

def limbs : Accepted × Residue ↪ Limbs where
  toFun
    | (⟨⟨⟨a,b⟩,s,t⟩,i,k⟩,z) =>
      (a,limb1 ((gate (k,z)).1,b),limb2 (i,s),limb3 ((gate (k,z)).2,t))
  inj' := by
    rintro ⟨⟨⟨⟨a,b⟩,s,t⟩,i,k⟩,z⟩ ⟨⟨⟨⟨a',b'⟩,s',t'⟩,i',k'⟩,z'⟩ e
    simp only [Prod.mk.injEq,limb1.injective.eq_iff,limb2.injective.eq_iff,limb3.injective.eq_iff] at e
    have h := gate.injective (Prod.ext e.2.1.1 e.2.2.2.1)
    simp only [Prod.mk.injEq] at h
    rw [e.1,e.2.1.2,e.2.2.1.1,e.2.2.1.2,e.2.2.2.2,h.1,h.2]

abbrev Digest := Fin (2^256)
def combine : Limbs ≃ Digest :=
  let high := (Equiv.prodCongr (Equiv.refl (Fin (2^W1))) finProdFinEquiv).trans finProdFinEquiv
  ((Equiv.prodCongr (Equiv.refl Raw) high).trans finProdFinEquiv).trans
    (finCongr (by decide : 2^RAW*(2^W1*(2^W2*2^W3)) = 2^256))

def encode : Accepted × Residue ↪ Digest := limbs.trans combine.toEmbedding

def fixed (z : Residue) : Accepted ↪ Digest :=
  (⟨fun a => (a,z),fun _ _ e => congrArg Prod.fst e⟩ : Accepted ↪ Accepted × Residue).trans encode

def accepted (z : Residue) := univ.map (fixed z)
theorem separated {A B C : Type} [Fintype A] (e : A × B ↪ C)
    (f : B → A ↪ C) (he : ∀ b a, f b a = e (a,b))
    {a b : B} (ne : a ≠ b) : Disjoint (univ.map (f a)) (univ.map (f b)) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  obtain ⟨j,_,h⟩ := mem_map.mp hy
  rw [he,he] at h
  exact ne (congrArg Prod.snd (e.injective h.symm))

theorem disjoint {a b : Residue} (ne : a ≠ b) : Disjoint (accepted a) (accepted b) :=
  separated encode fixed (fun _ _ => rfl) ne

theorem probability (z : Residue) : ((accepted z).card : ℚ)/2^256 = Alt131.acc := by
  rw [accepted,card_map,card_univ,Fintype.card_congr acceptSplit]
  simp only [Location,Packet,Fiber,Fintype.card_prod,Fintype.card_fin]
  unfold Alt131.acc
  rw [Alt131.acc_nat.1,mul_assoc Z]

#print axioms encode
#print axioms disjoint
#print axioms probability
end Placement.Decode

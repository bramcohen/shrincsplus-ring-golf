import RootProfile
import Digest
namespace Placement.Decode
open ShrincsGolfCandidate.CodeW Finset Alt131
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

abbrev Words := Fin 15 → Fin 255
abbrev Packet := Fin (2^52) × Fin (255^15)
abbrev Tail (D : ℕ) := Fin D × Fin 8 × Words
abbrev Routed (U n r D : ℕ) := Tape U n r (Tail D)
structure Config (U n r D : ℕ) : Prop where
  owner : D * U = 64
  path : n * (2^r * (4 * 8)) = 2^46
  active : (U=16 ∧ n=128 ∧ r=34) ∨ (U=32 ∧ n=64 ∧ r=35)
theorem small : Config 16 128 34 4 := ⟨by decide,by decide,by decide⟩
theorem large : Config 32 64 35 2 := ⟨by decide,by decide,by decide⟩
variable {U n r D : ℕ}

-- Unused owner bits, owner, top leaf, intervening route bits,
-- first two bits of block 13, final route bit and guard leaf, ranks.
abbrev Fields (U n r D : ℕ) :=
  ((Fin D × Fin U) × (Fin n × (Fin (2^r) × (Fin 4 × Fin 8)))) × Words

def pack (cfg : Config U n r D) : Fields U n r D ≃ Packet :=
  let low : Fin n × (Fin (2^r) × (Fin 4 × Fin 8)) ≃ Fin (2^46) :=
    ((Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans
        finProdFinEquiv)).trans finProdFinEquiv).trans (finCongr cfg.path)
  let high : Fin D × Fin U ≃ Fin 64 := finProdFinEquiv.trans (finCongr cfg.owner)
  let route := ((Equiv.prodCongr high low).trans finProdFinEquiv).trans
    (finCongr (show 64*2^46 = 2^52 by decide))
  Equiv.prodCongr route finFunctionFinEquiv

-- Choose stream order explicitly so that index 0 is the most significant bit.
def bits (r : ℕ) : Fin (2^r) ≃ (Fin r → Fin 2) :=
  finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (Fin.revPerm) (Equiv.refl _))

def reorder : Fields U n r D ≃ Routed U n r D where
  toFun
    | (((d,u),i,b,f,g),w) => ((u,i),f,bits r b,d,g,w)
  invFun
    | ((u,i),f,b,d,g,w) => (((d,u),i,(bits r).symm b,f,g),w)
  left_inv := by rintro ⟨⟨⟨d,u⟩,i,b,f,g⟩,w⟩; simp
  right_inv := by rintro ⟨⟨u,i⟩,f,b,d,g,w⟩; simp

def decode (cfg : Config U n r D) : Packet ≃ Routed U n r D :=
  (pack cfg).symm.trans reorder

theorem cap (cfg : Config U n r D) (S : Finset Packet)
    (P : Finset (Fin 2049 × Fin 4))
    (incl : ∀ c ∈ S, profileKey Trace.rootLanding (decode cfg c) ∈ P) :
    S.card * 8192 ≤ P.card * Fintype.card Packet := by
  rw [Fintype.card_congr (decode cfg),←card_map (decode cfg).toEmbedding (s:=S)]
  apply Trace.rootProfile cfg.active
  intro t ht
  obtain ⟨c,hc,rfl⟩ := mem_map.mp ht
  exact incl c hc

theorem average {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℚ) :
    umean A (fun a => f (e a)) = umean B f := by
  unfold umean
  rw [e.sum_comp f,Fintype.card_congr e]

abbrev helpers (cfg : Config U n r D) (q : ℕ) :=
  Equiv.arrowCongr (Equiv.refl (Fin q)) (decode cfg)

theorem ordered (cfg : Config U n r D) (q : ℕ)
    (f : (Fin q → Routed U n r D) → ℚ) :
    umean (Fin q → Packet) (fun H => f (fun i => decode cfg (H i))) =
      umean (Fin q → Routed U n r D) f := average (helpers cfg q) f

#print axioms cap
#print axioms ordered
end Placement.Decode

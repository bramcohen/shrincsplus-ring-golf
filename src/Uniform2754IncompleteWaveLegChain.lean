import Uniform2754IncompleteWaveLegSeed
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteRows (Roots)
open Terminal

namespace Leg
variable {ι : Type} {R : Roots}

def closeFee (l : Leg n) (R : Roots) (x y : Entry n) :=
  l.fee 32 (l.endFee R x y)

def Distinct (A : Finset ι) (l : ι → Leg n) (x y : ι → Entry n) :=
  ∀ j ∈ A, ∀ i ∈ A, l j = l i → (x j).agrees (x i) → (y j).agrees (y i) → j = i

theorem closingLe (ok : Terminal.Rates R) (check : SeedChecks) (bs : List Bool)
    (small : n ≤ 28) (A : Finset ι) (l : ι → Leg n) (x y : ι → Entry n)
    (fits : ∀ j ∈ A, (l j).EndFits bs (x j) (y j)) (inj : Distinct A l x y)
    (C : Finset ι) (sub : C ⊆ A) (w : Leg n) (same : ∀ j ∈ C, l j = w) :
    ∑ j ∈ C, (l j).endFee R (x j) (y j) ≤ w.nextFee 32 := by
  refine le_trans ?_ (w.endLe ok check bs small C x y ?_ ?_)
  · exact le_of_eq (sum_congr rfl fun j hj => by rw [same j hj])
  · exact fun j hj => same j hj ▸ fits j (sub hj)
  exact fun j hj i hi => inj j (sub hj) i (sub hi) ((same j hj).trans (same i hi).symm)

theorem bill32 (ok : Terminal.Rates R) (check : SeedChecks) (bs : List Bool)
    (small : n ≤ 28) (I J : Finset (Fin n)) (A : Finset ι)
    (l : ι → Leg n) (x y : ι → Entry n)
    (valid : ∀ j ∈ A, (l j).Valid 32)
    (names : ∀ j ∈ A, (l j).early = I ∧ (l j).late = J)
    (fits : ∀ j ∈ A, (l j).EndFits bs (x j) (y j)) (inj : Distinct A l x y) :
    ∑ j ∈ A, (l j).closeFee R (x j) (y j) ≤ bill 32 I.card J.card :=
  billLe 32 (Or.inr rfl) small I J A l (fun j => (l j).endFee R (x j) (y j))
    valid names (closingLe ok check bs small A l x y fits inj)

theorem bill28 (ok : Terminal.Rates R) (check : SeedChecks) (bs : List Bool)
    (small : n ≤ 28) (I J : Finset (Fin n)) (A : Finset ι)
    (t l : ι → Leg n) (x y : ι → Entry n)
    (first : ∀ j ∈ A, (t j).Valid 28)
    (names : ∀ j ∈ A, (t j).early = I ∧ (t j).late = J)
    (valid : ∀ j ∈ A, (l j).Valid 32)
    (links : ∀ j ∈ A, (t j).Links (l j))
    (fits : ∀ j ∈ A, (l j).EndFits bs (x j) (y j))
    (inj : ∀ j ∈ A, ∀ i ∈ A, t j = t i → l j = l i →
      (x j).agrees (x i) → (y j).agrees (y i) → j = i) :
    ∑ j ∈ A, (t j).fee 28 ((l j).closeFee R (x j) (y j)) ≤ bill 28 I.card J.card := by
  refine billLe 28 (Or.inl rfl) small I J A t (fun j => (l j).closeFee R (x j) (y j))
    first names ?_
  intro C sub w same
  refine w.nextLe small C l (fun j => (l j).endFee R (x j) (y j))
    (fun j hj => valid j (sub hj)) (fun j hj => same j hj ▸ links j (sub hj)) ?_
  exact closingLe ok check bs small C l x y (fun j hj => fits j (sub hj))
    (fun j hj i hi => inj j (sub hj) i (sub hi) ((same j hj).trans (same i hi).symm))

#print axioms bill32
#print axioms bill28
end Leg
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

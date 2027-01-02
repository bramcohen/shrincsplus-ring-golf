import Uniform2752NonceGenuinePhysical
import Uniform2752NonceSlotMarginal

/-! NonceFreshLaw2752. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open ShrincsGolf
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace DirectColumn

open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open _root_.Alias29.U2754.Images (request Address RawTable install select scatter untouched)
open _root_.Alias29.Images.FieldTree (packHdr0)
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000
variable {D : Finset Query} (sk : SecretKey)

open _root_.Alias29.U2752 (SignerLog)
open _root_.Alias29.U2754.Images (unpackCoefficients)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Uniform2752.Reader.ConcreteKernel (DecodedKernel)
open _root_.Uniform2752.Reader.ConcreteKernel.Marginal (Flat slots splitSlots label)
open Uniform2754.Compiler
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000

abbrev SeedWords := Loc → BitVec 256
abbrev SaltWords := Message → BitVec 256
abbrev Words := SeedWords × SaltWords

def joinWords : Words ≃ (Index → BitVec 256) where
  toFun p := Sum.elim p.1 p.2
  invFun f := (fun l => f (.inl l),fun m => f (.inr m))
  left_inv _ := rfl
  right_inv f := by funext i; cases i <;> rfl

def rearrange (U : Type) (n : ℕ) :
    ((U × Words × Fin n) × Tables D) ≃
      (U × Fin n) × (Index → BitVec 256) × Tables D where
  toFun w := ((w.1.1,w.1.2.2),joinWords w.1.2.1,w.2)
  invFun w := ((w.1.1,joinWords.symm w.2.1,w.1.2),w.2.2)
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨u,i⟩,v,h⟩
    exact Prod.ext rfl (Prod.ext (joinWords.apply_symm_apply v) rfl)

def exchangeGenuine (U : Type) (n : ℕ) : Equiv.Perm ((U × Words × Fin n) × Tables D) :=
  let r := rearrange (D := D) U n
  (r.trans (Equiv.prodCongr (Equiv.refl _) (matching sk D).perm)).trans r.symm

variable {J Z : Type} [Fintype Z] [DecidableEq J]
    (T : Tags J Z) (a : Adversary SignerLog.sub.sizes) (R : Type)
    {B Y : Type} [Fintype B] [Fintype Y]
    {ker : B → Tables D → SeedWords × SaltWords × Y → ℚ} (dk : DecodedKernel ker)
    (flat : Flat ker)

abbrev FixedTickets :=
  Tickets T.p × Tickets (rawMass unpackCoefficients) × Tickets (coinSample a).law.wt × R

def unshuffle (n : ℕ) :
    Rows T a D (R × Fin n) ≃ FixedTickets T a R × Tables D × Fin n where
  toFun e := ((e.1,e.2.1,e.2.2.2.1,e.2.2.2.2.1),e.2.2.1,e.2.2.2.2.2)
  invFun w := (w.1.1,w.1.2.1,w.2.1,w.1.2.2.1,w.1.2.2.2,w.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

abbrev roomSize := dk.N / (Fintype.card SeedWords * Fintype.card SaltWords)

variable (base : FixedTickets T a R → B)

def splitRows : Rows T a D (R × Fin dk.N) ≃
    (FixedTickets T a R × Words × Fin (roomSize dk)) × Tables D :=
  (unshuffle T a R dk.N).trans (splitSlots dk flat base)

def decoded (e : Rows T a D (R × Fin dk.N)) : Words :=
  label (dk.dec (base (unshuffle T a R dk.N e).1) e.2.2.1 e.2.2.2.2.2)

theorem splitRows_label (e : Rows T a D (R × Fin dk.N)) :
    (splitRows T a R dk flat base e).1.2.1 = decoded T a R dk base e := rfl

#print axioms exchangeGenuine
#print axioms splitRows
#print axioms splitRows_label
end DirectColumn
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling

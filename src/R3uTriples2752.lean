import R3uLive2752

/-! See R3uIssue2752.md. -/
noncomputable section
namespace Uniform2752.Reuse.Mask.LogRows
open Alias29.Shortage (Ans)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

open ShrincsGolf Alias29.U2754.Images
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows (addr digit upperDigits payload)
open Uniform2752.GiveUp.LogRows.Orders.UpperModel (Atom index number model)
open Alias29.U2752.LogHeap.Logical (Inputs)
open Alias29.U2752.LogHeap.Logical.Upper (load)
open Alias29.U2752.OfferClass (packet word0_toNat)
open Alias29.U2752.SignerLog.Scan.TargetStages.Packets (w0)
open ShrincsGolfCandidate.S2795.Wire (query_word)
variable {D : Finset Query} (hb : Bank.book ⊆ D) (k : Fin 3) (p : Place)
open Uniform2752.GiveUp.LogRows.Orders (RootModel Label Upper)
open Uniform2752.GiveUp.LogRows.Orders.UpperModel (Fits Tracked root_upper sideShape
  slot_bound side Ports)
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel (labelDec lhs rhs)
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.LogHeap.Logical.Upper (layerNumber Loaded PaidMiss model_no_miss)
open Uniform2752.CountScreen (newCT)

def taggedWord {d : ℕ} (t : Tri d) (j b : ℕ) : BitVec 64 :=
  if h : j < leaves d then
    let x := t ⟨j,h⟩ ⟨b / 3 % 3,Nat.mod_lt _ (by decide)⟩
    BitVec.ofNat 64 (x.val / 2^(64*(b%3)))
  else 0

theorem tagged_bit {d : ℕ} (t : Tri d) (j b : ℕ) (hb : b ∈ [2,5,8]) :
    (taggedWord t j b).toNat < 2 := by
  have mod : b % 3 = 2 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    omega
  unfold taggedWord
  split
  · rename_i hj
    have lt := (t ⟨j,hj⟩ ⟨b / 3 % 3,Nat.mod_lt _ (by decide)⟩).isLt
    simp only [mod,BitVec.toNat_ofNat]
    omega
  · decide

def taggedInputs (t : Tri k.val) : Inputs :=
  ⟨taggedWord t,BitVec.ofNat 64 (upperDigits p k.castSucc)⟩

theorem tagged_loaded (l : Layer) (t : Tri (layerNumber l).val) :
    Loaded l (taggedInputs (layerNumber l) p t) p := by
  constructor
  · change (BitVec.ofNat 64 (upperDigits p (layerNumber l).castSucc)).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Uniform2752.GiveUp.LogRows.upper_bound p _)]
  · exact fun j _ b hb => tagged_bit t j b hb

def recordedZero (l : Layer) (t : Tri (layerNumber l).val)
    (c : Fin (newCT (layerNumber l).succ.val))
    (v : Cell D (addr (index (layerNumber l)).val p) → Ans) : Prop :=
  ∃ h, fullBlock v h ∧ PaidMiss l p (taggedInputs (layerNumber l) p t) h c.val

def taggedLive (l : Layer) (t : Tri (layerNumber l).val)
    (c : Fin (newCT (layerNumber l).succ.val))
    (zero : (Cell D (addr (index (layerNumber l)).val p) → Ans) → Prop)
    (projected : ∀ v, zero v → recordedZero p l t c v) :
    LiveRow (layerNumber l) (decoder hb (addr (index (layerNumber l)).val p)).split c zero :=
  machineLive hb p l _ (tagged_loaded p l t) c zero projected

#print axioms taggedLive

#print axioms tagged_bit
#print axioms tagged_loaded
end Uniform2752.Reuse.Mask.LogRows
end

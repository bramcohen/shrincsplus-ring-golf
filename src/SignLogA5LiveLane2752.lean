import SignLogA5LiveValues2752

/-! See SignLogA5OfferReads2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr Lazy)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {h : Height} {s t u v : MachineState} {A c d : ℕ → ℕ} {j i k m n b e : ℕ}
  {L M : Finset (Slot h)} {x : Word}

open PathWire (profile owner observed follow)
open OwnerPath (top chosen sibling)
open Reveal.Opening (Row half quarter)
open Attached.Route (height)
variable {K : Fin 4} {r : ℕ} {p : Paid}

structure Lane (A c : ℕ → ℕ) (L : Finset (Slot h)) (s : MachineState) : Prop where
  layout : Layout h A c s
  values : Values h A c s
  child : ∀ j, 1 ≤ j → j < 2*h.count → ∀ i < c j, ∀ e < 2, ∃ x, Target A c L j e x ∧
    (s.getWord32 (w (A j+32*i+4*e+16))).zeroExtend 64 = x
  quarters : ∀ z ∈ L, 20 ≤ z.2.val → ∀ side, ∃ y ∈ L, y.2.val < 20 ∧
    Row.quarter.child s (addrOf z) side = addrOf y
  marks : ∀ z ∈ L, (OwnerCodec.bytes (Reveal.Opening.record s (addrOf z))).toNat < 2^121*131
  nonce : ∀ z ∈ L, z.2.val < 20 → (s.getWord32 (addrOf z+48)).toNat < 5

theorem Book.lanes (a : Book A c L s t) (ok : Values h A c s) : Lane A c L s ∧ Lane A c L t := by
  constructor
  · refine ⟨a.left,ok,?_,?_,fun z hz => (a.cache.live z hz).marks.2.1,
      fun z hz q => ((a.cache.live z hz).nonce q).2.1⟩
    · intro j lo hi i lt e he
      obtain ⟨x,good,left,_⟩ := (a.rows j lo hi i lt).child a.left lo he
      exact ⟨x,good,left⟩
    · intro z hz half side
      obtain ⟨y,hy,lt,left,_⟩ := (a.cache.live z hz).children half side
      exact ⟨y,hy,lt,left⟩
  · refine ⟨a.right,a.values ok,?_,?_,fun z hz => (a.cache.live z hz).marks.2.2,
      fun z hz q => ((a.cache.live z hz).nonce q).2.2⟩
    · intro j lo hi i lt e he
      obtain ⟨x,good,_,right⟩ := (a.rows j lo hi i lt).child a.left lo he
      exact ⟨x,good,right⟩
    · intro z hz half side
      obtain ⟨y,hy,lt,_,right⟩ := (a.cache.live z hz).children half side
      exact ⟨y,hy,lt,right⟩

def At (A c : ℕ → ℕ) (j : ℕ) (x : Word) := ∃ i < c j, x = w (A j+32*i)

def Level (A c : ℕ → ℕ) (i : ℕ) (x : Word) :=
  ∃ j, 2^(i+1) ≤ j ∧ j < 2*2^(i+1) ∧ At A c j x

theorem At.occupied (a : At A c j x) (lay : Layout h A c s) (lo : 1 ≤ j) (hi : j < 2*h.count) :
    PathWire.Occupied h c s x := by
  obtain ⟨i,lt,rfl⟩ := a
  exact ⟨j,i,lo,hi,lt,(lay.address lo hi lt.le).symm⟩

theorem At.pair (a : At A c j x) (lane : Lane A c L s) (lo : 1 ≤ j) (hi : j < h.count) :
    At A c (2*j) (Lower.children s x).1 ∧ At A c (2*j+1) (Lower.children s x).2 := by
  obtain ⟨i,lt,rfl⟩ := a
  obtain ⟨al,_,_,lim⟩ := lane.layout.span lo (by omega) lt
  obtain ⟨l,hl,low⟩ := lane.child j lo (by omega) i lt 0 (by decide)
  obtain ⟨r,hr,high⟩ := lane.child j lo (by omega) i lt 1 (by decide)
  rw [Target,if_pos hi] at hl hr
  let b := A j+32*i
  have align : (w b).toNat%8 = 0 := by rw [small (by unfold b; omega)]; exact al
  have left : TopSeek.word s (w b) 16 = l := by
    rw [TopSeek.word_eq_getWord32 align]
    change (s.getWord32 (w b+w 16)).zeroExtend 64 = _
    unfold w
    rw [← BitVec.ofNat_add]
    exact low
  have right : TopSeek.word s (w b) 20 = r := by
    rw [TopSeek.word_eq_getWord32 align]
    change (s.getWord32 (w b+w 20)).zeroExtend 64 = _
    unfold w
    rw [← BitVec.ofNat_add]
    exact high
  have eq : Lower.children s (w b) = (l,r) := by rw [← left,← right]; rfl
  change At A c (2*j) (Lower.children s (w b)).1 ∧ At A c (2*j+1) (Lower.children s (w b)).2
  rw [eq]
  exact ⟨hl,hr⟩

theorem At.halves (a : At A c j x) (lane : Lane A c L s)
    (leaf : h.count ≤ j) (hi : j < 2*h.count) (side : Bool) :
    ∃ y ∈ L, 20 ≤ y.2.val ∧ Row.half.child s x side = addrOf y := by
  obtain ⟨i,lt,rfl⟩ := a
  let e := if side then 1 else 0
  obtain ⟨z,target,eq⟩ := lane.child j (by omega) hi i lt e (by unfold e; split <;> decide)
  rw [Target,if_neg (Nat.not_lt.mpr leaf)] at target
  obtain ⟨y,mem,half,rfl⟩ := target
  have addr : Row.half.addr (w (A j+32*i)) side = w (A j+32*i+4*e+16) := by
    unfold Row.addr e w
    cases side <;> simp only [BitVec.ofNat_add] <;> rfl
  exact ⟨y,mem,half,by rw [Row.child,addr]; exact eq⟩

#print axioms Book.lanes
#print axioms At.occupied
#print axioms At.pair
#print axioms At.halves
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live

import SignLogA5MatchPair2752

/-! See SignLogA5Descriptors2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

structure Fixed (h : Height) (p : Place) (s : MachineState) : Prop where
  headers : Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.JoinHeaders.Installed h s
  installed : ∀ i, 1 ≤ i → i < h.count → word s (framePtr i) 12 =
    ((Stores.atByte (Stores.Owner.Heap.rowModulus (Stores.Owner.moduli h) 1 i)).truncate 32).zeroExtend 64
  control : (s.getMem 0x100008).toNat = Packets.pos p
  tree : (s.getMem 0x2008).toNat = Packets.pos p

structure Descriptors (h : Height) (p : Place) (s t : MachineState) : Prop where
  left : Fixed h p s
  right : Fixed h p t
  limits : ∀ i, 1 ≤ i → i < 2*h.count → limitAt t i = limitAt s i
  root : word s (framePtr 1) 12 = Uniform2752.JoinLabel.divisor 128
  divisors : ∀ i, 1 ≤ i → i < h.count → word t (framePtr i) 12 = word s (framePtr i) 12

theorem firstFixed (start : SearchStart h s t) (hdr : Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.JoinHeaders.Installed h t)
    (atPos : OfferAt p t) : Fixed h p t := by
  obtain ⟨_,ready,eq⟩ := start.installed
  have tree := (congrArg BitVec.toNat eq).trans atPos.pos
  exact ⟨hdr,fun i lo hi => congrArg (BitVec.zeroExtend 64) (ready.innerAt i lo hi).modulus,(congrArg BitVec.toNat (ready.position.trans ready.posCopy.symm)).trans tree,tree⟩

theorem rootAt (start : SearchStart h s t) :
    word t (framePtr 1) 12 = Uniform2752.JoinLabel.divisor 128 := by
  obtain ⟨_,ready,_⟩ := start.installed
  have e := (ready.innerAt 1 le_rfl (by cases h <;> decide)).modulus
  have m : Stores.Owner.Heap.rowModulus (Stores.Owner.moduli h) 1 1 = 128 := by cases h <;> rfl
  rw [m] at e
  exact congrArg (BitVec.zeroExtend 64) e

theorem descriptors {x : Paid} {d w a b : MachineState} {y : ℕ}
    (f : Front x d w y a b s t) : Descriptors (height x.p) x.p s t :=
  ⟨firstFixed f.pair.first f.headers.1 f.offers.1,firstFixed f.pair.second f.headers.2 f.offers.2,
    fun i lo hi => congrArg BitVec.toNat (f.initial.limits i lo hi),rootAt f.pair.first,f.initial.divisors⟩

def StaticWords (h : Height) (s u : MachineState) :=
  ∀ i, 1 ≤ i → i < 2*h.count → ∀ z : Word, z = 8 ∨ z = 32 →
    u.getMem (framePtr i+z) = s.getMem (framePtr i+z)

structure Transfer (h : Height) (s u : MachineState) : Prop where
  words : StaticWords h s u
  control : u.getMem 0x100008 = s.getMem 0x100008
  packet : u.getMem 0x2008 = s.getMem 0x2008 ∨ u.getMem 0x2008 = s.getMem 0x100008

theorem Fixed.move (f : Fixed h p s) (l : Transfer h s u) : Fixed h p u := by
  refine ⟨fun j lo hi => (l.words j lo (by omega) _ (.inr rfl)).trans (f.headers j lo hi),
    ?_,(congrArg BitVec.toNat l.control).trans f.control,?_⟩
  · intro i lo hi
    rw [← f.installed i lo hi,word,word,show alignToDword (12#64) = 8#64 from rfl,
      l.words i lo (by omega) _ (.inl rfl)]
  rcases l.packet with tree|control
  · rw [tree,f.tree]
  · rw [control,f.control]

theorem Transfer.limit (l : Transfer h s u) (lo : 1 ≤ i) (hi : i < 2*h.count) :
    limitAt u i = limitAt s i := by
  rw [limitAt,limitAt,word,word,show alignToDword (8#64) = 8#64 from rfl,
    l.words i lo hi _ (.inl rfl)]

theorem Transfer.divisor (l : Transfer h s u) (lo : 1 ≤ i) (hi : i < h.count) :
    word u (framePtr i) 12 = word s (framePtr i) 12 := by
  rw [word,word,show alignToDword (12#64) = 8#64 from rfl,
    l.words i lo (by omega) _ (.inl rfl)]

theorem Descriptors.move (d : Descriptors h p s t) (l : Transfer h s u) (r : Transfer h t v) :
    Descriptors h p u v :=
  ⟨d.left.move l,d.right.move r,
    fun i lo hi => (r.limit lo hi).trans ((d.limits i lo hi).trans (l.limit lo hi).symm),
    (l.divisor (i := 1) le_rfl (by cases h <;> decide)).trans d.root,
    fun i lo hi => (r.divisor lo hi).trans ((d.divisors i lo hi).trans (l.divisor lo hi).symm)⟩

theorem spanStatic (hi : i < 128) (z : Word) (off : z = 8 ∨ z = 32) :
    0x101000 ≤ (framePtr i+z).toNat ∧ (framePtr i+z).toNat < 0x103000 ∧
      ((framePtr i+z).toNat%64 = 8 ∨ (framePtr i+z).toNat%64 = 32) := by
  have val : z.toNat = 8 ∨ z.toNat = 32 := by rcases off with rfl|rfl <;> decide
  have := Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.frame_nat hi
  rw [BitVec.toNat_add_of_lt (by omega)]
  omega

theorem Transfer.off (h : Height) (l : OffCursor s u) : Transfer h s u := by
  refine ⟨?_,l _ (by decide),.inl (l _ (by decide))⟩
  intro i lo hi z off
  have := width h
  have span := spanStatic (i := i) (by omega) z off
  apply l
  intro eq
  rw [eq] at span
  exact absurd span (by decide)

theorem Transfer.scan (hi : j < 128) (l : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Change (Deep.linked h s) u j) :
    Transfer h s u := by
  refine ⟨?_,l.outside hi _ (by decide),.inl (l.outside hi _ (by decide))⟩
  intro i lo high z off
  have := width h
  have span := spanStatic (i := i) (by omega) z off
  apply l.mem
  intro eq
  rw [eq] at span
  have := Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.frame_nat hi
  have val : (24 : Word).toNat = 24 := rfl
  rw [BitVec.toNat_add_of_lt (by omega)] at span
  omega

#print axioms firstFixed
#print axioms rootAt
#print axioms descriptors
#print axioms Fixed.move
#print axioms Transfer.limit
#print axioms Transfer.divisor
#print axioms Descriptors.move
#print axioms spanStatic
#print axioms Transfer.off
#print axioms Transfer.scan
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live

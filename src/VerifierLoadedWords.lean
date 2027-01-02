import VerifierUnpack2752
import VerifierGuard2752
import VerifierForwardPositions2752

/-! The digest supplies the header and guard digit. The first
ring HASH uses all three limbs of the decoded guard, including
its possible 129th bit. -/
namespace Alias29.U2752.Verifier.Unpack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Accepted good)
open OracleComp
attribute [local irreducible] Forward.item Forward.serial
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

variable {z s t y : MachineState} {input : ShrincsGolf.Input size .verify}
  {a : Accepted} {k : Fin 4} {sig : Wire.Sig2752 k}
  {w : Wire.Sig2752 (Descriptors.profileIndex a)}

private theorem readSlot {p : Word} {a b : Nat} (lo : a ≤ p.toNat) (hi : p.toNat + 24 < b)
    (cap : b ≤ 2^64)
    (same : ∀ q : Word, a ≤ q.toNat → q.toNat < b → t.getMem q = s.getMem q) :
    Combine.record t p = Combine.record s p ∧ t.getMem (p+24) = s.getMem (p+24) := by
  have off (i : Word) (lt : i.toNat ≤ 24) : t.getMem (p+i) = s.getMem (p+i) := by
    apply same <;> rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)] <;> omega
  rw [Combine.record, Combine.record, same p lo (by omega), off 8 (by decide),
    off 16 (by decide), off 24 (by decide)]
  exact ⟨rfl,rfl⟩

/-- The decoder writes between the 143 fixed records and 36 path
records. Preservation of these two ranges suffices. -/
theorem Records.keep_regions (r : Records s sig)
    (fields : ∀ q : Word, 8192 ≤ q.toNat → q.toNat < 12768 → t.getMem q = s.getMem q)
    (path : ∀ q : Word, 20480 ≤ q.toNat → q.toNat < 21632 → t.getMem q = s.getMem q) :
    Records t sig := by
  have fixed {v : Nat} {p : Word} (f : FixedWire.Record s p v)
      (lo : 8192 ≤ p.toNat) (hi : p.toNat + 24 < 12768) : FixedWire.Record t p v := by
    obtain ⟨x,y⟩ := readSlot lo hi (by decide) fields
    exact ⟨x.trans f.field,y.trans f.modulus⟩
  refine ⟨⟨fixed r.fixed.guard (by decide) (by decide), ?_,
    fixed r.fixed.lastTip (by decide) (by decide), ?_,
    fixed r.fixed.ringNonce (by decide) (by decide),
    fixed r.fixed.top (by decide) (by decide), ?_⟩, ?_⟩
  · intro i
    apply fixed (r.fixed.marks i) <;>
      rw [Combine.slot, bv_ofNat_toNat_of_lt (by omega)] <;> omega
  · intro i
    apply fixed (r.fixed.leafNonce i) <;>
      rw [Combine.slot, bv_ofNat_toNat_of_lt (by omega)] <;> omega
  · intro i
    apply fixed (r.fixed.leaf i) <;>
      rw [Combine.slot, bv_ofNat_toNat_of_lt (by omega)] <;> omega
  · intro i
    have addr : (Combine.slot 0x5000 i.val).toNat = 20480 + 32*i.val :=
      bv_ofNat_toNat_of_lt (by omega)
    obtain ⟨l,h⟩ := readSlot (p := Combine.slot 0x5000 i.val)
      (by omega) (by omega) (by decide) path
    exact ⟨l.trans (r.path i).1,h.trans (r.path i).2⟩

theorem Records.keep (r : Records s sig)
    (same : ∀ q : Word, 8192 ≤ q.toNat → q.toNat < 21632 → t.getMem q = s.getMem q) :
    Records t sig :=
  r.keep_regions (fun q lo hi => same q lo (by omega))
    (fun q lo hi => same q (by omega) hi)

/-- The unpacker carries all the inputs to the row calculation. -/
theorem RingEntry.forward (r : RingEntry z y input a w) (c : Forward.Caps z) :
    Forward.Inputs y a := by
  obtain ⟨u,v,post,keep⟩ := r.ring
  apply Forward.Inputs.of_unpack post
  · exact c.keep fun p lo _ _ => r.data p (by unfold base; omega)
  · intro p hp
    apply keep
    rcases hp with rfl|rfl|h <;> first | decide | omega

/-- The packed coordinate word is independent of the original memory. -/
def tag (a : Accepted) : Word :=
  (RingDigits.metadata (fun _ => 0) a 4320 <<< (8 : Nat)) ||| 231#64

theorem RingEntry.header (r : RingEntry z y input a w) : Forward.header y = tag a := by
  obtain ⟨u,v,post,keep⟩ := r.ring
  rw [Forward.header,keep 4320 (by decide),post.header 4320 (by decide)]
  rfl

def node (v : Nat) : Unary.Node :=
  ⟨BitVec.ofNat 64 v,BitVec.ofNat 64 (v/2^64),BitVec.ofNat 64 (v/2^128)⟩

theorem RingEntry.node (r : RingEntry z y input a w) : Unary.seed y = node w.guard.val := by
  obtain ⟨lo,mid,hi⟩ := r.records.fixed.guard.words
  have l : y.getMem 8192 = BitVec.ofNat 64 w.guard.val := BitVec.eq_of_toNat_eq lo
  have m : y.getMem 8200 = BitVec.ofNat 64 (w.guard.val / 2^64) := BitVec.eq_of_toNat_eq mid
  have h : y.getMem 8208 = BitVec.ofNat 64 (w.guard.val / 2^128) := by
    rw [← hi,BitVec.ofNat_toNat]; rfl
  rw [Unary.seed,l,m,h]
  rfl

def lane (a : Accepted) (d : Nat) : Word :=
  BitVec.ofNat 64 (Forward.address 45 (Forward.column (Forward.seed a) (Forward.route a) 46) d)

def initialQuery (a : Accepted) (v : Nat) :=
  Unary.query (tag a) (lane a (Forward.value a 46 + 12)) (node v)

theorem RingEntry.query (r : RingEntry z y input a w) (p : Forward.Inputs y a) :
    Forward.firstQuery y = initialQuery a w.guard.val := by
  have i : Forward.firstSerial y = lane a (Forward.value a 46 + 12) := by
    rw [lane,← p.first_serial,BitVec.ofNat_toNat]; rfl
  rw [← Unary.first_query,r.header,i,r.node]
  rfl

/-- The first call can use radix 135. Every later call uses 131. -/
def guardResult (a : Accepted) (v : Nat) (h : Hash) :=
  Unary.ordinary h (tag a) (lane a 0) (Forward.value a 46 + 12)
    (Unary.decode (h (initialQuery a v)) (if Forward.value a 46 = 22 then 135 else 131))

theorem RingEntry.result (r : RingEntry z y input a w) (p : Forward.Inputs y a) (h : Hash) :
    Unary.result h y = guardResult a w.guard.val h := by
  have ser : Forward.serial y = lane a 0 := by
    rw [lane,← p.serial_nat,BitVec.ofNat_toNat]; rfl
  have d : Unary.digit y = Forward.value a 46 := p.digits 46 (by decide)
  have rad : y.getByte 5166 = 22 ↔ Forward.value a 46 = 22 := by
    rw [← d]
    exact ⟨fun e => congrArg BitVec.toNat e,fun e => BitVec.eq_of_toNat_eq e⟩
  rw [Unary.result,r.header,ser,d,r.query p]
  simp only [Forward.firstRadix,rad,guardResult]

end Alias29.U2752.Verifier.Unpack

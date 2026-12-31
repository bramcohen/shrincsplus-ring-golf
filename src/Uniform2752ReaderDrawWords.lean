import Uniform2752MaskClasses

/-! ReaderShortListsLog2752 §1. Judge payloads use four little-endian
words. Comparing the reconstructed packet checks the entire header,
padding and block count as well as the payload. -/
namespace Uniform2752.Reuse.Mask.LogRows
open ShrincsGolf Alias29.U2752.OfferClass
open ShrincsGolfCandidate.S2795.Wire (unpackWord query_word)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1500000

abbrev Index := Fin (2^256)

def payloadWords (i : Index) (k : Fin 4) : BitVec 64 :=
  BitVec.ofNat 64 (i.val / 2^(64*k.val))

def readFour (a b c d : BitVec 64) : Index :=
  ⟨a.toNat + 2^64 * (b.toNat + 2^64 * (c.toNat + 2^64 * d.toNat)), by
    have ha := a.isLt
    have hb := b.isLt
    have hc := c.isLt
    have hd := d.isLt
    omega⟩

theorem read_payload (i : Index) :
    readFour (payloadWords i 0) (payloadWords i 1) (payloadWords i 2) (payloadWords i 3) = i := by
  apply Fin.ext
  simp only [readFour, payloadWords, BitVec.toNat_ofNat, Fin.val_zero, Nat.mul_zero, pow_zero, Nat.div_one]
  change i.val % 2^64 + 2^64 * (i.val / 2^64 % 2^64 + 2^64 *
    (i.val / 2^128 % 2^64 + 2^64 * (i.val / 2^192 % 2^64))) = i.val
  have hi := i.isLt
  omega

def q_draw (l leaf parent : ℕ) (i : Index) := packet l leaf parent (payloadWords i)

def readIndex (q : Query) : Index :=
  readFour (unpackWord q.2 2) (unpackWord q.2 3) (unpackWord q.2 4) (unpackWord q.2 5)

theorem read_draw (l leaf parent : ℕ) (i : Index) :
    readIndex (q_draw l leaf parent i) = i := by
  unfold readIndex q_draw packet
  rw [query_word _ _ _ (by decide : 2 < 8*1), query_word _ _ _ (by decide : 3 < 8*1),
      query_word _ _ _ (by decide : 4 < 8*1), query_word _ _ _ (by decide : 5 < 8*1)]
  exact read_payload i

def drawIdx (l leaf parent : ℕ) (q : Query) : Option Index :=
  if q_draw l leaf parent (readIndex q) = q then some (readIndex q) else none

theorem drawIdx_iff (l leaf parent : ℕ) (q : Query) (i : Index) :
    drawIdx l leaf parent q = some i ↔ q_draw l leaf parent i = q := by
  constructor
  · unfold drawIdx
    split
    · intro h
      rw [← Option.some.inj h]
      assumption
    · intro h
      contradiction
  · rintro rfl
    rw [drawIdx, read_draw, if_pos rfl]

end
end Uniform2752.Reuse.Mask.LogRows

/-! ReaderShortListsLog2752 §1. Map each judge header back to the
address of the row that owns the associated tree. -/
namespace Uniform2752.Reuse.Mask.LogRows
open Alias29.U2752.OfferClass Alias29.U2752.MaskClasses
open Short2755.Primary.RootGame.FitsCert
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1100000

def tailNumber (s : Tail) := s.1.val + 512 * s.2.val
def branchNumber (b : Branch) := b.1.val + 1024 * tailNumber b.2

theorem branch_addr (b : Branch) : treeAddr 0 (branchNumber b) = some (.branch b) := by
  obtain ⟨b,c,d⟩ := b
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  have h : (b.val + 1024 * (c.val + 512 * d.val)) % 1024 < 992 ∧
      (b.val + 1024 * (c.val + 512 * d.val)) / 1024 < 512 * 412 := by omega
  change treeAddr 0 (b.val + 1024 * (c.val + 512 * d.val)) = _
  simp only [treeAddr, show (0:ℕ) ≠ 2 by decide,
    show (0:ℕ) ≠ 1 by decide, if_false, if_true]
  rw [dif_pos h]
  refine congrArg (fun x => some (Addr.branch x))
    (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))) <;> simp <;> omega

theorem leaf_addr (p : P) : posAddr (p.1.val + 512 * branchNumber p.2) = some (.leaf p) := by
  obtain ⟨a,b,c,d⟩ := p
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  let n := a.val + 512 * (b.val + 1024 * (c.val + 512 * d.val))
  have h : n / 2^9 % 1024 < 992 ∧ n / 2^28 < 412 := by unfold n; omega
  change posAddr n = _
  rw [posAddr, dif_pos h]
  refine congrArg (fun x => some (Addr.leaf x))
    (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))) <;>
    simp [n] <;> omega

structure Header (a : Addr) where
  layer : ℕ
  leaf : ℕ
  parent : ℕ
  hl : layer < 4
  hi : leaf < 2^52
  hp : parent < 2^64
  row : judgeAddr2752 ⟨layer,leaf,parent⟩ = some a

def header : ∀ a, Header a
  | .top d => ⟨3, d.val, 0, by decide, by omega, by decide, by
      change treeAddr 2 (d.val + 512 * 0) = _
      simpa using treeAddr_top d⟩
  | .suffix s => ⟨2, s.1.val, s.2.val, by decide, by omega, by omega, treeAddr_suffix s⟩
  | .branch b => ⟨1, b.1.val, tailNumber b.2, by decide, by omega,
      by unfold tailNumber; omega, branch_addr b⟩
  | .leaf p => ⟨0, p.1.val, branchNumber p.2, by decide, by omega,
      by unfold branchNumber tailNumber; omega, by
      change posAddr (p.1.val % 512 + 512 * branchNumber p.2) = _
      rw [Nat.mod_eq_of_lt p.1.isLt]
      exact leaf_addr p⟩

end
end Uniform2752.Reuse.Mask.LogRows

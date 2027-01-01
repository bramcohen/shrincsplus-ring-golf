import ReaderOwnerPackets2752
import SignMenuMiss2752

/-! Binary and unary owner reads at the same atom embedding. See ReaderOwnerPackets2752.md. -/
namespace Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.MenuChain (Triple absorb walk pairTag serial)
open Alias29.Shortage (Ans)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option exponentiation.threshold 640
set_option maxHeartbeats 2400000

def ReadsAtoms (p : Place) (f : Hash) (a : Atom → Ans) : Prop :=
  ∀ u : Atom, f (u.query p) = a u

def siteBase (row : Fin 2) (site : Fin 256) : ℕ :=
  256 + site.val * 2^14 + row.val * 2^26

def tagNat (row : Fin 2) (site : Fin 256) (d : Fin 8) (n : Fin 5) : ℕ :=
  (d.val+1) * 2^8 + site.val * 2^14 + row.val * 2^26 + n.val * 2^32

variable {p : Place} {f : Hash} {a : Atom → Ans} {s : MachineState}
    {l r : Triple} {x y : Endpoint} {base : ℕ} {row : Fin 2} {site : Fin 256}

theorem menuHeader (pos : (s.getMem 4320).toNat = Alias29.U2752.SignerLog.Keys.pos p) :
    (Alias29.U2752.Signer.MenuMiss.header s).toNat = 231 + Alias29.U2752.SignerLog.Keys.pos p * 2^8 := by
  have bound := Alias29.U2752.SignerLog.Keys.pos_lt p
  rw [Alias29.U2752.Signer.MenuMiss.header,BitVec.toNat_or,BitVec.toNat_shiftLeft,pos,
    Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
  change (Alias29.U2752.SignerLog.Keys.pos p * 2^8 ||| 231) = _
  rw [← Nat.shiftLeft_eq,← Nat.shiftLeft_add_eq_or_of_lt (show 231 < 2^8 by decide)]
  rw [Nat.shiftLeft_eq]
  omega

theorem firstTag (b : base = siteBase row site) (n : Fin 5) :
    (pairTag base n.val).toNat = tagNat row site 7 n := by
  rw [b,pairTag,Alias29.U2752.Signer.MenuChain.w,BitVec.toNat_ofNat]
  have := site.isLt
  have := row.isLt
  have := n.isLt
  unfold siteBase tagNat
  change _ = (7+1) * 2^8 + site.val * 2^14 + row.val * 2^26 + n.val * 2^32
  omega

theorem linkTag (b : base = siteBase row site) (d : Fin 8) :
    (serial base d.val).toNat = tagNat row site d 0 := by
  rw [b,serial,Alias29.U2752.Signer.MenuChain.w,BitVec.toNat_ofNat]
  have := site.isLt
  have := row.isLt
  have := d.isLt
  unfold siteBase tagNat
  change _ = (d.val+1) * 2^8 + site.val * 2^14 + row.val * 2^26 + 0 * 2^32
  omega

theorem ringQuery (pos : (s.getMem 4320).toNat = Alias29.U2752.SignerLog.Keys.pos p)
    (left : Represents l x) (right : Represents r y) {tag : Word} {d : Fin 8} {n : Fin 5}
    (t : tag.toNat = tagNat row site d n) :
    Alias29.U2752.Signer.MenuChain.query (Alias29.U2752.Signer.MenuMiss.header s) tag l r = (Atom.ring row site d n x y).query p := by
  apply queryOfEight
  rw [ringEight _ _ left right,menuHeader pos,t] <;> rfl

theorem absorbRep (read : ReadsAtoms p f a) (pos : (s.getMem 4320).toNat = Alias29.U2752.SignerLog.Keys.pos p)
    (left : Represents l x) (right : Represents r y) {tag : Word} {d : Fin 8} {n : Fin 5}
    (t : tag.toNat = tagNat row site d n) :
    Represents (absorb f (Alias29.U2752.Signer.MenuMiss.header s) tag l r) (menuDec (a (.ring row site d n x y))) := by
  rw [absorb,ringQuery pos left right t,read _]
  exact unpackRep _

def linkPrefix (a : Atom → Ans) (row : Fin 2) (site : Fin 256) : ℕ → Endpoint → Endpoint
  | 0, x => x
  | k+1, x => linkPrefix a row site k
      (menuDec (a (.ring row site ⟨k%8,by omega⟩ 0 x 0)))

theorem walkRep (read : ReadsAtoms p f a) (pos : (s.getMem 4320).toNat = Alias29.U2752.SignerLog.Keys.pos p)
    (b : base = siteBase row site) (capture k : ℕ) (small : k ≤ 7) (start : Represents l x) :
    Represents (walk f (Alias29.U2752.Signer.MenuMiss.header s) base capture k l).1 (linkPrefix a row site k x) := by
  induction k generalizing l x with
  | zero => exact start
  | succ k ih =>
    have bound : k < 8 := by omega
    have step := absorbRep read pos start zeroRep (linkTag b ⟨k,bound⟩)
    rw [walk,linkPrefix]
    have ix : (⟨k%8,by omega⟩ : Fin 8) = ⟨k,bound⟩ := Fin.ext (Nat.mod_eq_of_lt bound)
    rw [ix]
    exact ih (by omega) step

theorem chainRep (read : ReadsAtoms p f a) (pos : (s.getMem 4320).toNat = Alias29.U2752.SignerLog.Keys.pos p)
    (b : base = siteBase row site) (capture : ℕ) (n : Fin 5)
    (left : Represents l x) (right : Represents r y) :
    Represents (walk f (Alias29.U2752.Signer.MenuMiss.header s) base capture 7
      (absorb f (Alias29.U2752.Signer.MenuMiss.header s) (pairTag base n.val) l r)).1
      (linkEnd a row site (menuDec (a (.ring row site 7 n x y)))) :=
  walkRep read pos b capture 7 le_rfl (absorbRep read pos left right (firstTag b n))

#print axioms menuHeader
#print axioms firstTag
#print axioms linkTag
#print axioms ringQuery
#print axioms absorbRep
#print axioms walkRep
#print axioms chainRep
end Uniform2752.GiveUp.LogRows.Orders.OwnerModel

import SignLogCapChildCache2752

/-! See docs/reduction/SignLogCapChildMenu2752.md, "Cache and packet". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.MenuChain (Triple load)
open Signer.MenuMiss (quarter half menu row serial degree header nonce)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1200000

inductive Key where
  | quarterKey (o : Fin 64) (b e : Fin 2) (n : Fin 5)
  | halfKey (o : Fin 64) (b : Fin 2) (k : Fin 25)

namespace Key

def owner : Key → Nat
  | .quarterKey o _ _ _ => o.val
  | .halfKey o _ _ => o.val

def active (entry : MachineState) (key : Key) := key.owner < 2^(entry.getMem 4376).toNat

def addr : Key → Word
  | .quarterKey o b e n => quarter o b e n
  | .halfKey o b k => half o b k

def number : Key → Nat
  | .quarterKey o b e n => 128*o.val + 5*(2*b.val+e.val)+n.val
  | .halfKey o b k => 128*o.val + 20 + 25*b.val+k.val

theorem slot (key : Key) : CacheSlot key.addr := by
  cases key with
  | quarterKey o b e n => exact quarter_slot o.isLt b.isLt e.isLt n.isLt
  | halfKey o b k => exact half_slot o.isLt b.isLt k.isLt

theorem addr_nat (key : Key) : key.addr.toNat = 0x80000 + 64*key.number := by
  cases key <;> simp only [addr,number,quarter,half,Signer.MenuMiss.w,menu,BitVec.toNat_ofNat] <;>
    rw [Nat.mod_eq_of_lt (by omega : _ < 2^64)] <;> omega

theorem unique {x y : Key} (eq : x.addr = y.addr) : x = y := by
  have same := congrArg BitVec.toNat eq
  rw [addr_nat,addr_nat] at same
  cases x <;> cases y <;> simp only [number] at same
  · rename_i o b e n u c j m
    have a : o.val = u.val := by omega
    have f : b.val = c.val := by omega
    have g : e.val = j.val := by omega
    congr 1 <;> apply Fin.ext <;> omega
  · rename_i o b e n u c k
    have a : o.val = u.val := by omega
    omega
  · rename_i o b k u c e n
    have a : o.val = u.val := by omega
    omega
  · rename_i o b k u c m
    have a : o.val = u.val := by omega
    have f : b.val = c.val := by omega
    congr 1 <;> apply Fin.ext <;> omega

def value (q : Hash) (entry : MachineState) : Key → Triple × Triple
  | .quarterKey o b e n =>
    chain q (header entry) (serial o b e) (degree entry 1) n
      (load entry (row o b e)) (load entry (row o b e + 32))
  | .halfKey o b k => halfValue q entry o b k

def linked (entry s : MachineState) : Key → Prop
  | .quarterKey o b e n =>
    extractWord32 (s.getMem (quarter o b e n + 48)) 0 = (Signer.MenuMiss.w n).truncate 32
  | .halfKey o b k =>
    Signer.MenuMiss.Points o b k s (Signer.MenuMiss.left entry o b k)
      (Signer.MenuMiss.right entry o b k) ∧
    ∀ e : Fin 2, nonce entry k e < 5 ∧
      s.getMem (quarter o b e (nonce entry k e) + 56) ≠ 0

def live (s : MachineState) (key : Key) := s.getMem (key.addr+56) ≠ 0

def valid (q : Hash) (entry s : MachineState) (key : Key) :=
  Certified s key.addr (key.value q entry) (s.getMem (key.addr+48)) ∧ key.linked entry s

end Key

def CacheOK (q : Hash) (entry s : MachineState) :=
  ∀ key : Key, key.active entry → key.live s → key.valid q entry s

theorem emptyCache (q : Hash) (entry s : MachineState)
    (zero : ∀ key : Key, key.active entry → s.getMem (key.addr+56) = 0) : CacheOK q entry s :=
  fun key act live => absurd (zero key act) live

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert

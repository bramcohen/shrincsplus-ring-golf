import Uniform2752NonceMachineAddress

/-! Discharge the physical unary and pair addresses of a menu fill. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000


open ShrincsGolf _root_.Alias29.U2754.Images
open Uniform2752.Reader.PM
open Uniform2754.Calls.Wire (Ring)
open Short2755.Primary.RootGame.FitsCert (P)
attribute [local irreducible] Bank.book
open Uniform2754.Calls.Wire (Label widen unary half)
open Physical (packed owners owner_cases)
open MenuRisk (Width)

open _root_.Alias29.U2752.Signer.MenuChain (Triple unpack absorb)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (Fill)
open _root_.Alias29.Images.FieldTree (or57')

open _root_.Alias29.U2752.Signer.MenuChain (zero serial pairTag w)
open Uniform2754.Calls.Wire (quarter)

def baseCode (r : Fin 2) (s : Fin 256) := 256 + s.val * 2^14 + r.val * 2^26

structure AtSite (f : Fill) (p : P) (r : Fin 2) (s : Fin 256) : Prop where
  header : f.header.toNat = 231 + (widen (packed p)).val * 2^8
  base : f.base = baseCode r s

variable {q : Hash} {H : Ring → Word} {f : Fill} {p : P} {r : Fin 2} {s : Fin 256}

theorem unaryAddress (site : AtSite f p r s) (e : ℕ) (he : e < 7) :
    f.input q e = ringQuery (unary (widen (packed p)) r s ⟨e,he⟩ (f.label q (e+1))) := by
  rw [Fill.input,if_neg (Nat.ne_of_lt he)]
  refine address _ _ _ _ (by decide) _ site.header ?_ rfl rfl
  simp only [serial,w,site.base,baseCode,BitVec.toNat_ofNat,unary,Ring.serial,
    show (0 : Fin 5).val = 0 from rfl]
  omega

theorem machineAligned (table : ∀ u, q (ringQuery u) = H u) (site : AtSite f p r s) :
    aligned q H f p r s := by
  intro e he
  rw [unaryAddress site e he,table]

theorem pairAddress (site : AtSite f p r s) (n : Fin 5) (nonce : f.nonce = n.val)
    (small : f.right.hi.toNat < 2) :
    f.input q 7 = ringQuery ⟨widen (packed p),r,s,7,n,
      projectTriple f.left,projectTriple f.right⟩ := by
  rw [Fill.input,if_pos rfl]
  refine address _ _ _ _ small _ site.header ?_ rfl rfl
  simp only [pairTag,w,site.base,nonce,baseCode,BitVec.toNat_ofNat,Ring.serial,
    show (7 : Fin 8).val = 7 from rfl]
  omega

theorem highBound (q : Hash) (f : Fill) : (f.node q 0).hi.toNat < 2 := by
  rw [Fill.node_next q f (by decide : 0 < 7)]
  simp only [absorb,unpack,w,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat]
  omega

theorem quarterAnswer (table : ∀ u, q (ringQuery u) = H u)
    (site : AtSite f p 1 s) (n : Fin 5) (nonce : f.nonce = n.val)
    (small : f.right.hi.toNat < 2) :
    q (f.input q 7) = H (quarter (widen (packed p)) s n
      (projectTriple f.left) (projectTriple f.right)) := by
  rw [pairAddress site n nonce small,table]
  rfl

theorem halfAnswer (table : ∀ u, q (ringQuery u) = H u)
    {t : Fin 128} (site : AtSite f p 0 (halfSite t)) (nonce : f.nonce = 0)
    (x y : Fill) (left : f.left = x.node q 0) (right : f.right = y.node q 0) :
    q (f.input q 7) = H (half (widen (packed p)) t (x.label q 0) (y.label q 0)) := by
  have small : f.right.hi.toNat < 2 := right.symm ▸ highBound q y
  rw [pairAddress site 0 nonce small,table,left,right]
  rfl

#print axioms unaryAddress
#print axioms machineAligned
#print axioms pairAddress
#print axioms highBound
#print axioms quarterAnswer
#print axioms halfAnswer
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count

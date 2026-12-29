import SignHT3RouteCompare
import SignHT3FirstSalt

/-! Apply the finite route comparison to a matched root of the signer.
If a salt is selected, identify the opening at the HT2 call from the
original source pair. Keep the exhausted-salt execution as well. -/
namespace Alias29.U2752.Signer.Scan.HT3.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place)
open Uniform2752.Visit.HT3 (OpenScan Opened open3 route)
open Alias29.Images.FieldTree.Sr (VT)
open Alias29.U2752.Top (Top2752)
open Alias29.U2752.HT3.Root (Accepted Workspace successCost)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {s : MachineState} {m n i j : Nat} {c : VT × VT}
  {input : ShrincsGolf.Input legacy2752.sizes .sign}

def RouteFields (c : VT × VT) (p : Place) (o : Opened) : Prop :=
  let (side,bs) := route p.2.2.2.val
  (o.siblings,o.nonce) = (if side then c.2 else c.1).path bs ∧
    o.other = (if side then c.1 else c.2).val

private theorem fields_of_open {S : OpenScan} {t : Top2752 S.toScan} {p : Place} {o : Opened}
    (found : open3 S t p = some o) : RouteFields (S.chosen t.out) p o := by
  unfold open3 at found
  rw [if_pos p.2.2.2.isLt] at found
  cases Option.some.inj found
  exact ⟨rfl,rfl⟩

/-- The caller compares two values and 412 routes. No abstract shape,
salt index or digest decision is an additional input. -/
theorem Roots.from_routes (roots : Roots (Alias29.U2752.HT3.Root.chosen s i j) c)
    (S : OpenScan) (t : Top2752 S.toScan)
    (values : (c.1.val,c.2.val) = S.pair t.out) (paths : SameRoutes c (S.chosen t.out))
    (ready : Alias29.U2752.HT3.Root.Ready s 0x5808 0x1010 m n)
    (hit : TopCombine.First (TopBatch.prepared s) m n i j)
    (space : Workspace (initialState legacy2752 .sign input) s) (h : Hash) :
    let z := initialState legacy2752 .sign input
    let mark := TopTokens.mark (c.1.val,c.2.val)
    let cost := successCost n i j
    ∃ tree, Accepted s tree 0x1010 m n i j ∧ Roots tree c ∧
      ((∃ r p d v o k x, FirstSalt z h mark r p ∧
        Preserved s z tree v S t h (2^25 - (r+1)) 25 [] p ∧
        AtHT2 d v S t p o ∧ RouteFields c p o ∧
        k ≤ cost + 61341 + 249*(r+1) ∧ x ≤ cost + 61713 + 378*(r+1) ∧
        ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+k) s) =
          (evalWithAnswerFn h (Riscv.execute image fuel v)).charge x (r+2)) ∨
       ((∀ l, l < 2^25 → selection z h mark l = none) ∧
        ∃ last k x, last.pc = 0x136c ∧ k ≤ cost + 55511 + 249*2^25 ∧
          x ≤ cost + 55658 + 378*2^25 ∧
          ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+k) s) =
            ⟨.failure,halt last,x,1+2^25⟩)) := by
  have same := (roots.eq_iff_routes S t).mpr ⟨values,paths⟩
  subst c
  rw [← S.pair_chosen]
  obtain ⟨tree,out,data,result⟩ := roots.from_root_total ready hit space h
  refine ⟨tree,out,data,?_⟩
  rcases result with ⟨r,p,v,k,x,first,done,hk,hx,run⟩|failure
  · obtain ⟨_,_,_,d,o,_,entry,_⟩ := done.admitted
    exact .inl ⟨r,p,d,v,o,k,x,first,done,entry,fields_of_open entry.opened.found,hk,hx,run⟩
  exact .inr failure

#print axioms Roots.from_routes
end Alias29.U2752.Signer.Scan.HT3.Opening

import Alias29RingRoot
import Alias29ColumnFamilySource
import Alias29ColumnFamilyProduce
namespace Alias29.Shortage.Keys.Family.Fts
open ShrincsGolf OracleComp OracleSpec Alias29.Images Alias29.Images.Ring Alias29.Images.FieldTree
open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Machine.Base
open Short2755.Primary.RootGame.FitsCert
noncomputable section
set_option exponentiation.threshold 10000
set_option maxHeartbeats 500000
set_option maxRecDepth 3500
section
section
section
def SameAt (h g : Hash) (hdr : Word) := ∀ r x y, h (ringQ hdr r x y) = g (ringQ hdr r x y)
theorem low (w : Word) : (header w).toNat % 256 = 231 := by
  have z : (header w).extractLsb' 0 8 = 231#8 := by
    ext i hi
    interval_cases i <;> simp [header,BitVec.getLsbD_shiftLeft]
  exact (by simpa [BitVec.extractLsb'_toNat,Nat.shiftRight_zero] using congrArg BitVec.toNat z)
theorem tableAgrees {D : Finset Query} {x y : D → Ans} (a : Agrees 0 x y) (w : Word) :
    SameAt (Final.table x) (Final.table y) (header w) := by
  intro r u v
  let q := ringQ (header w) r u v
  have h : qLow q % 256 = 231 := by
    unfold q ringQ
    rw [qLow_one,packet, Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 65536)]
    exact low _
  have no : ¬region 0 q := by
    simp only [region,ite_true]
    omega
  change Final.table x q = Final.table y q
  unfold Final.table Alias29.Contest.extend
  by_cases hv : q ∈ D
  · rw [dif_pos hv,dif_pos hv,a ⟨q,hv⟩ no (show qLow q ≠ 2 by omega)]
  · rw [dif_neg hv,dif_neg hv]

variable {h g : Hash} {p q : Info} (e : SameAt h g p.hdr) (hd : p.hdr = q.hdr) (b : p.base = q.base)
include e hd b in
theorem chainEq (n : Nat) (w : Bool) (x : Node) :
    (evalWithAnswerFn h (chain p n w x)).final = (evalWithAnswerFn g (chain q n w x)).final := by
  induction n generalizing w x with
  | zero => simp only [chain,evalWithAnswerFn_pure,takeLast]
  | succ n ih =>
    simp only [chain,evalWithAnswerFn_bind,evalWithAnswerFn_map,takeLast]
    have u : evalWithAnswerFn h (action p w n x) = evalWithAnswerFn g (action q w n x) := by
      simp only [action,absorb,evalWithAnswerFn_map,evalWithAnswerFn_hQuery,e _ _ _,← hd,Info.serial,b]
    rw [u];exact ih _ _
include e hd b in
theorem bodyEq (x : Begin) :
    (evalWithAnswerFn h (Body p x)).final = (evalWithAnswerFn g (Body q x)).final := by
  have t : evalWithAnswerFn h (x.start p) = evalWithAnswerFn g (x.start q) := by
    cases x <;> simp only [Begin.start,absorb,evalWithAnswerFn_map,evalWithAnswerFn_hQuery,e _ _ _,← hd,Info.serial,b]
  rw [Ring.Body,Ring.Body,evalWithAnswerFn_bind,evalWithAnswerFn_bind,t]
  exact chainEq e hd b _ _ _
#print axioms bodyEq
end

variable {h g : Hash} {p q : Plan} (e : SameAt h g p.hdr) (hd : p.hdr = q.hdr)
  (k : p.key = q.key) (z : p.h = q.h)
theorem sweep {a b : Batch} (eh : SameAt h g a.hdr) (hd : a.hdr = b.hdr)
    (eb : a.base = b.base) (ei : a.input = b.input) (n i : Nat) :
    (evalWithAnswerFn h (a.sweep n i)).data = (evalWithAnswerFn g (b.sweep n i)).data := by
  induction n generalizing i with
  | zero => simp only [Batch.sweep,evalWithAnswerFn_pure]
  | succ n ih =>
    have u := bodyEq (p := a.spec i) (q := b.spec i) eh hd
      (show a.base + (i%2049)*2^14 = b.base + (i%2049)*2^14 by rw [eb]) (b.input i)
    simp only [Batch.sweep,evalWithAnswerFn_bind,evalWithAnswerFn_map,Batch.extend,ei,u,ih]
include e hd k z in
theorem stage (d : Nat → Node) (j : Nat) (hj : j ≤ 45) :
    (evalWithAnswerFn h (p.stage j d).work).data = (evalWithAnswerFn g (q.stage j d).work).data := by
  have ew : (p.stage j d).width = (q.stage j d).width := by simp only [Plan.stage,z]
  rw [Batch.work,Batch.work,ew]
  refine sweep (a:=p.stage j d) (b:=q.stage j d) e hd rfl ?_ _ _
  funext i
  unfold Batch.input
  by_cases u : j < 45
  · simp only [Plan.guardEq u, if_true]; rfl
  · have v : j = 45 := by omega
    subst j
    simp only [if_neg Plan.guardNe]
    change Begin.seed (seedIn p.key) = Begin.seed (seedIn q.key)
    rw [k]
include e hd k z in
theorem rounds (j : Nat) (hj : j ≤ 45) (d : Nat → Node) :
    ((evalWithAnswerFn h (p.rounds j d)) 0).data = ((evalWithAnswerFn g (q.rounds j d)) 0).data := by
  induction j generalizing d with
  | zero =>
    simp only [Plan.rounds,evalWithAnswerFn_map]
    exact stage e hd k z d _ hj
  | succ j ih =>
    simp only [Plan.rounds,evalWithAnswerFn_bind,evalWithAnswerFn_map,Plan.replace,
      Nat.zero_ne_add_one,if_false,stage e hd k z d _ hj]
    exact ih (by omega) _
#print axioms rounds
end

section
open Alias29.Digest
attribute [local irreducible] Plan.rounds Alias29.Digest.layout
def point (a : P) : Physical := ⟨a,(0,⟨0,by unfold multiplicity;split_ifs <;> decide⟩),(0,0),0,0,0⟩
def rep (a : P) := layout.symm (point a)
theorem coord (a : P) : Fields.coord (rep a) = a := by
  exact congrArg Sigma.fst (layout.apply_symm_apply (point a))
attribute [local irreducible] rep
theorem height_pos (x : Accepted) :
    height x = l0.profile (Fields.coord x) ∧ Pre.position x = l0.pos (Fields.coord x) := by
  constructor
  · simp only [height,Fields.height,l0,cls,kind]
    split_ifs <;> rfl
  · simp only [Pre.position,l0,ftsID,branchID,tailID];omega

#print axioms height_pos
end

open Alias29.Digest
attribute [local irreducible] Plan.rounds Alias29.Digest.layout
def extract (pos depth : Nat) (u : Nat → Node) : Leaves :=
  (Sr.ftsCtx pos ((List.range (2^depth)).map fun i => (u (2*i),u (2*i+1)))).lv
def raw (key : BitVec 128) (x : Accepted) (h : Hash) : Leaves :=
  extract (Pre.position x) (height x) ((evalWithAnswerFn h (Ring.program key x)) 0).data
attribute [local irreducible] extract
theorem value {x y : Accepted} {key : BitVec 128} {h g : Hash}
    (same : Fields.coord x = Fields.coord y)
    (hs : SameAt h g (header (BitVec.ofNat 64 (Pre.position x)))) :
    raw key x h = raw key y g := by
  have eq : Pre.position x = Pre.position y := by simp only [Pre.position,same]
  have ht : height x = height y := by simp only [height,same]
  have b : (logical key x).hdr = (logical key y).hdr := by
    change header (BitVec.ofNat 64 (Pre.position x)) = header (BitVec.ofNat 64 (Pre.position y))
    rw [eq]
  have r := rounds (p:=logical key x) (q:=logical key y) hs b rfl ht 45 le_rfl (fun _ => 0)
  have v := congr (congr (congrArg extract eq) ht) r
  exact v

#print axioms value
end

open Alias29.Digest
attribute [local irreducible] Plan.rounds Alias29.Digest.layout
variable {D : Finset Query}
def tips (key : BitVec 128) (a : P) (x : D → Ans) : Leaves :=
  raw key (rep a) (Final.table x)
theorem exactTips (key : BitVec 128) (a : Accepted) (x : D → Ans) :
    tips key (Fields.coord a) x = raw key a (Final.table x) :=
  value (coord _) (fun _ _ _ => rfl)
def data (D : Finset Query) : Data D :=
  sources tips fun _ _ _ _ u => value rfl (tableAgrees u _)
def layers (cap : OpenSpace D) := make cap (data D)
#print axioms layers
#print axioms exactTips
end
end Alias29.Shortage.Keys.Family.Fts

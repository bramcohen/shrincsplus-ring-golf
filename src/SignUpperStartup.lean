import SignUpperCounts
import SignOfferUpper

/-! Carry the two ordinary count tables and the first-width-42 row
from the actual selected signer startup into scan entries and retries. -/
namespace Alias29.U2752.Signer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open Alias29.Images.Dp (DpInMem cntW cnt_lt64)
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Uniform2754.Calls.Digest (Stage)
open OfferUpper (Level)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1300000

attribute [local irreducible] SaltWire.index SaltWire.hide

namespace Scan

variable {entry s t u v : MachineState} {h : Hash} {mark : Mark}
  {n k : Nat} {st : St} {p : Place} {f : Stage}

/-- The computed width-54 table is also the table for HT2. The
width-43 table and the additional row supply both odd levels. -/
theorem allCounts.from_rows (counts : Counts.Done s t) (row : Narrow.Done t u)
    (frame : ∀ a : Word, 0x10000 ≤ a.toNat → v.getMem a = u.getMem a) :
    allCounts (Bitmap.mem v) := by
  have ht0 := HalfDecode.from_counts (row.tables counts.ht3 counts.ht0).2
  have ht3 := UpperDecode.from_rows counts row
  exact ⟨ht0.preserve (t:=v) (fun a ha => frame a (by have := ha.bounds; omega)),
    u,ht3,fun a ha => frame _ ha.bounds.1⟩

theorem Live.failed_allCounts
    (live : Live entry h mark (withAllCounts entry h) (n+1) (k+1) st s)
    (site : FailureAt t p f) (base : t.getReg .x2 = 0x18d0)
    (paid : (t.getMem 0x18d8).toNat + k = 26)
    (ix : 0 < k → t.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n))
    (keep : ∀ a, RetryWord a ∨ Bitmap.Region a ∨ CountCell a → t.getMem a = s.getMem a) :
    let a := h (SaltWire.index entry h (2^25 - (n+1)))
    let next : St := ((p,f)::st.1, Function.update st.2 (Refresh.pos (2^25) n) a)
    Piece image h (after entry h mark (withAllCounts entry h) n k (.retry next)) t 0 :=
  Live.failed_memory live stable_allCounts site base paid ix keep

/-- The two counting calls and narrowing require no oracle query.
The charge includes one seed query and the resume path. -/
theorem Chosen.execute_allCounts {input : ShrincsGolf.Input legacy2752.sizes .sign}
    (d : Chosen (initialState legacy2752 .sign input) mark s) (h : Hash) :
    let z := initialState legacy2752 .sign input
    ∃ v j c, j ≤ 55507 ∧ c ≤ 55654 ∧
      (∀ i, 2 ≤ i → i < 824 → SaveTop.Saved (s.setPC 0x1018) v (SaveTop.source s) i) ∧
      Live z h mark (withAllCounts z h) (2^25) 26 ([],fun _ => 0) v ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + j) (s.setPC 0x1018)) =
        (evalWithAnswerFn h (Riscv.execute image fuel v)).charge c 1 := by
  obtain ⟨u,j,c,hj,hc,run,⟨_,counts⟩,saved,counted⟩ := d.run_counts
  obtain ⟨t,v,row,frame,live,cost⟩ := counted.execute_rows (BeforeSeed.initial input) h
  refine ⟨v,3647+j,c+3776,by omega,by omega,?_,
    live.add_memory (allCounts.from_rows counts row frame),fun fuel => ?_⟩
  · intro i lo hi
    exact saved_preserve lo hi (saved i lo hi)
      (fun a ha _ => (frame _ (by omega)).trans (row.frame a (by omega)))
  · rw [← Nat.add_assoc,run.execute,evalWithAnswerFn_map,cost,charge_charge]

/-- A frame from admission to the post-HASH PC suffices to supply the
gate's state pointer and the split's table from the same paid visit. -/
theorem Paying.gate {i : Nat} {a : BitVec 256} {l : Level}
    (pay : Paying s t i a p)
    (live : Live entry h mark (withAllCounts entry h) n k st s)
    (pc : u.pc = l.entry) (src : u.getReg .x12 = 0x4040)
    (state : u.getReg .x2 = t.getReg .x2)
    (mem : ∀ b, CountCell b → u.getMem b = t.getMem b) :
    ∃ z d c, Steps image u d c z ∧ d ≤ c ∧ c ≤ 76 ∧ OfferZero.Saved u z ∧
      z.getReg .x2 = 0x18d0 ∧ allCounts (Bitmap.mem z) ∧
      ((¬ OfferUpper.Match l u ∧ c ≤ 73 ∧ z.pc = u.getReg .x1 &&& ~~~1#64 ∧
        z.getReg .x10 = 0 ∧ z.getReg .x31 = u.getReg .x31) ∨
       (OfferUpper.Match l u ∧ OfferUpper.Split l u z ∧ UpperDecode.Table l z ∧
        OfferUpper.rank l u < CountScreen.newNX l.idx)) := by
  obtain ⟨x2,tab⟩ := pay.counts live
  have base := state.trans x2
  obtain ⟨z,d,c,e,dc,le,f,out⟩ := OfferUpper.run pc src base
  have tables := allCounts.preserve (t:=z) (allCounts.preserve tab mem) (fun b _ => f.mem b)
  refine ⟨_,_,_,e,dc,le,f,f.frame.trans base,tables,?_⟩
  rcases out with ⟨bad,cost,_,ret,zero,caller⟩ | ⟨yes,_,split⟩
  · exact .inl ⟨bad,cost,ret,zero,caller⟩
  · exact .inr ⟨yes,split,allCounts.tables tables l,OfferUpper.rank_lt l u⟩

/-- The setup side of the paid-only bound provides all four tables.
The top tree, setup budget and admitted visits remain hypotheses. -/
theorem Chosen.cost_allCounts {Out : Type} {T : Tariff}
    {visit : SaltWire.Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)}
    {blocks : Nat}
    (sk : SecretKey) (m : Message) (h : Hash) (fee : T.skip = 1)
    (tree : let z := initialState legacy2752 .sign (sk,m)
            ∀ u, Entry.Invocation sk m z u →
              Piece image h (fun t => t.pc = 0x1010 ∧ (t.getReg .x10 ≠ 0 → Chosen z mark t))
                u blocks)
    (fits : blocks + 1 ≤ T.setup)
    (paid : let z := initialState legacy2752 .sign (sk,m)
            PaidOnly z h mark (withAllCounts z h) (bridge2 T mark visit m z (SaltWire.hide z h))) :
    let z := initialState legacy2752 .sign (sk,m)
    (evalWithAnswerFn h (legacy2752.run .sign (sk,m))).compressions ≤
      PaidSign.count z h (2^25) 26 (bridge2 T mark visit m z (SaltWire.hide z h)) := by
  apply PaidOnly.cost sk m h fee (records_allCounts _ _) _ paid
  refine Entry.startup sk m tree ?_ fits
  intro s _ _ chosen
  obtain ⟨u,j,c,_,_,run,⟨_,counts⟩,_,ok⟩ := chosen.run_counts
  refine ⟨_,.steps run (ok.first_of_rows (BeforeSeed.initial (sk,m)) h ?_)⟩
  intro t v row frame live
  exact live.add_memory (allCounts.from_rows counts row frame)

#print axioms allCounts.from_rows
#print axioms Paying.gate
#print axioms Live.failed_allCounts
#print axioms Chosen.execute_allCounts
#print axioms Chosen.cost_allCounts

end Scan
end Alias29.U2752.Signer

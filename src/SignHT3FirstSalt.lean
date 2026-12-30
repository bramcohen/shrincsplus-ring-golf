import SignSaltExhausted
import SignHT3SavedRoot

/-! From a matched root, derive the first admitted salt or pay the
complete failure path. No salt index or digest outcome is supplied. -/
namespace Alias29.U2752.Signer.Scan.HT3.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1200000
attribute [local irreducible] SaltWire.index SaltWire.hide
open Uniform2752.Visit.HT3 (OpenScan)
open Alias29.U2752.Top (Top2752)
open Alias29.U2752.HT3.Root (Accepted Readable Workspace accept aligned successCost)

variable {s tree : MachineState} {S : OpenScan} {t : Top2752 S.toScan}
  {h : Hash} {m n i j : ℕ} {input : ShrincsGolf.Input legacy2752.sizes .sign}

/-- Include the seed query, all digest queries, and the final reject. -/
theorem Roots.skipped (roots : Roots tree (S.chosen t.out))
    (state : tree.getReg .x2 = 0x18d0)
    (frame : ∀ a, StartupWord a ∨ (0x10000 ≤ a.toNat ∧ a.toNat < 0x40000) →
      tree.getMem a = (initialState legacy2752 .sign input).getMem a)
    (skip : ∀ l, l < 2^25 → selection (initialState legacy2752 .sign input) h
      (TopTokens.mark (S.pair t.out)) l = none) :
    ∃ last k c, last.pc = 0x136c ∧ k ≤ 55507 + 249*2^25 + 3 ∧ c ≤ 55654 + 378*2^25 + 3 ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+k) (tree.setPC 0x1018)) =
        ⟨.failure,halt last,c,1+2^25⟩ := by
  unfold selection at skip
  obtain ⟨v,u,y,hu,hy,live,_,start⟩ := roots.start_high state frame h
  obtain ⟨last,k,c,pc,hk,hc,done⟩ :=
    live.exhausted (n := 2^25-1) (k := 25) (records_withMemory _ _ _)
      (fun d _ => skip (2^25 - (d+1)) (by omega))
  refine ⟨last,k+u,y+c,pc,by omega,by omega,fun fuel => ?_⟩
  rw [← Nat.add_assoc, start, done]
  rfl

/-- A successful root match either reaches HT2 at the least selected
index or exhausts all the salts and returns failure. Both branches
start at the root scan and use the same fixed HASH. -/
theorem Roots.from_root_total (roots : Roots (Alias29.U2752.HT3.Root.chosen s i j) (S.chosen t.out))
    (ready : Alias29.U2752.HT3.Root.Ready s 0x5808 0x1010 m n)
    (first : TopCombine.First (TopBatch.prepared s) m n i j)
    (space : Workspace (initialState legacy2752 .sign input) s) (h : Hash) :
    let z := initialState legacy2752 .sign input
    let mark := TopTokens.mark (S.pair t.out)
    let cost := successCost n i j
    ∃ tree, Accepted s tree 0x1010 m n i j ∧ Roots tree (S.chosen t.out) ∧
      ((∃ r p v k c, FirstSalt z h mark r p ∧
        Preserved s z tree v S t h (2^25 - (r+1)) 25 [] p ∧
        k ≤ cost + 61341 + 249*(r+1) ∧ c ≤ cost + 61713 + 378*(r+1) ∧
        ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+k) s) =
          (evalWithAnswerFn h (Riscv.execute image fuel v)).charge c (r+2)) ∨
       ((∀ l, l < 2^25 → selection z h mark l = none) ∧
        ∃ last k c, last.pc = 0x136c ∧ k ≤ cost + 55511 + 249*2^25 ∧
          c ≤ cost + 55658 + 378*2^25 ∧
          ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+k) s) =
            ⟨.failure,halt last,c,1+2^25⟩)) := by
  rcases first_or_none (initialState legacy2752 .sign input) h (TopTokens.mark (S.pair t.out))
      with ⟨r,p,found⟩ | skipped
  · obtain ⟨tree,v,k,c,out,data,done,hk,hc,path⟩ :=
      roots.from_root_preserved (h := h) ready first space found.limit found.skip found.hit
    exact ⟨tree,out,data,.inl ⟨r,p,v,k,c,found,done,hk,hc,path⟩⟩
  · have safe : Readable s i j := roots.selected.valid
    obtain ⟨tree,run,out⟩ := accept TopBatch.signer_batch TopCall.signer ready first (aligned safe)
    have next := Entry.selected (t := tree) out.pc (by rw [out.flag]; decide)
    have d := out.chosen safe space
    have data := roots.accepted out
    obtain ⟨last,k,c,pc,hk,hc,path⟩ := data.skipped d.state d.frame skipped
    refine ⟨tree,out,data,.inr ⟨skipped,last,k+(successCost n i j+1),successCost n i j+1+c,
      pc,by omega,by omega,fun fuel => ?_⟩⟩
    rw [← Nat.add_assoc, (run.trans next).execute, evalWithAnswerFn_map, path]
    simp only [Execution.charge, Nat.zero_add]

#print axioms Roots.skipped
#print axioms Roots.from_root_total
end Alias29.U2752.Signer.Scan.HT3.Opening

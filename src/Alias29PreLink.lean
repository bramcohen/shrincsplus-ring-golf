import Alias29PreInput
namespace Alias29.Images.FieldTree.Pre
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Digest Loop Retry
set_option maxRecDepth 4600
noncomputable section

variable {A : Type}
abbrev Remainder (A : Type) := Word → Accepted → List Nat × Node → OracleComp HashSpec (Option A)

def stage (seed : BitVec 128) (rem : Remainder A) (i : Word) (x : Accepted) :=
  Work seed (position x) (first x) >>= rem i x

def Remaining (rem : Remainder A) (P : Guard) (q : Word → Query)
    (prepared : Word → Accepted → A → MachineState → Prop) :=
  ∀ s n k i x t, Start P q s n k i x t →
    ∀ v y d, Prepared (st240 t) (position x) (first x) v y d →
      SimRun Sign.image v (rem i x y) (preFuel - 269000)
        (fun u a c => Cost c 206312741 1632230 ∧ match a with
          | none => ResultOf P q s n k i x u (.miss .leaf)
          | some b => u.pc = 5060#64 ∧ u.getReg .x16 = 1#64 ∧
            State q s (n+1) (k+1) i (treeEntry u) ∧ prepared i x b (treeEntry u))

theorem link {rem : Remainder A} {P q prepared seed}
    (g : ∀ u, P u → Inputs seed u) (r : Remaining rem P q prepared)
    {tree : Word → Accepted → A → OracleComp HashSpec Status} {pack}
    (second : ∀ s n k i x t a u, Start P q s n k i x t →
    prepared i x a u → u.pc = Sign.PC_CODE_ht_sign → u.getReg .x1 = 5068#64 →
    State q s (n+1) (k+1) i u →
    SimRun Sign.image u (tree i x a) treeFuel
      (fun z b c => TreeCost c ∧ TreeResult P q s n k i x pack z b))
    (last : PackOk pack) : Contracts (stage seed rem) tree q P prepared pack := by
  refine ⟨?_, second,last⟩
  intro s n k i x t h
  unfold stage
  refine SimRun.bind_flat (m₂ := preFuel-269000) (start h g) ?_
  intro v y d hd _
  refine (r s n k i x t h v y d hd).conseq le_rfl ?_
  rintro u a c ⟨hc,e⟩ _
  refine ⟨?_,e⟩
  have hh := hd.cost
  unfold Cost ORACLE_QUERY_RISCV_CYCLES at hh hc
  simp only [PreCost,ExecCost.add]
  omega

#print axioms link
end
end Alias29.Images.FieldTree.Pre

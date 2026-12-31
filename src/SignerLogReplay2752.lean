import SignLogCode2752
import Mathlib.Tactic.Eval

namespace Alias29.U2752.SignerLog
set_option autoImplicit false
set_option maxRecDepth 30000

def patchRows (ix repl : List Nat) : List Nat :=
  let orig := Signer.code.map fun x => x.toNat
  let base := (ix.zip repl).foldl (fun xs e => xs.set e.1 e.2) orig
  let words := base ++ repl.drop ix.length
  (List.range 126).map fun j =>
    ((words.drop (64*j)).take 64).foldr (fun x a => x + (a <<< 32)) 0

def edits : List Nat := (changed.map fun i => (code.getD i 0).toNat) ++
  ((code.drop 7964).map fun x => x.toNat)

private def replayBlocks (w n : Nat) (xs : List Nat) : List (BitVec w) :=
  xs.flatMap fun x => List.ofFn fun i : Fin n => BitVec.ofNat w (x >>> (w*i.val))

theorem replay_eq : code =
    replayBlocks 32 64 (eval% ((patchRows changed edits).take 125)) ++
    replayBlocks 32 6 (eval% ((patchRows changed edits).drop 125)) := by
  rfl

#print axioms patchRows
#print axioms edits
#print axioms replay_eq
end Alias29.U2752.SignerLog

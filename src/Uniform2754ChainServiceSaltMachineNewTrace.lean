import Uniform2754ChainServiceGroupNewSrModel
import Uniform2754ChainServiceGroupNewPopulate
import Uniform2753TopStorage

namespace Uniform2753.Service.Crown
open ShrincsGolf ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Images.FieldTree.Sr (PEnt PSt HalfP Tr VT)
open Alias29.Shortage Alias29.U2753 OracleComp OracleSpec Alias29.Contest
open Uniform2753.Top (label bucketCount)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option pp.maxSteps 500

def ctx (f : ℕ → List Node) : Alias29.Images.FieldTree.Sr.Next.Ctx where
  lv := zeros
  ask k i _ a b := (parent ⟨k,i,0,a,b⟩).query
  tip k i n := Leaf.tip 3 0 (if k=1 then i else 156+i) n (f (if k=1 then i else 156+i))

def toTr : Shp → Tr
  | .tip r => .tip r
  | .join b n l r => .join (bucketCount b) n (toTr l) (toTr r)

variable (seed : BitVec 128)
open Alias29.Images.FieldTree.Sr (VT)
abbrev BufferData := List ℕ × Cache × (ℕ → Leaf.Chains)
abbrev Report := Option (VT × VT) × BufferData

def buffer (seed : BitVec 128) : ℕ → Leaf.Effect BufferData
  | 0 => pure ([],(fun _ => []),(fun _ => []))
  | n+1 => do
    let b ← buffer seed n
    let cs ← load seed b.1 n
    let e ← Leaf.bundle 3 0 n cs
    return (cs,Function.update b.2.1 n e.1,Function.update b.2.2 n e.2)

def eraseBuffer (b : BufferData) : List ℕ × Cache := (b.1,b.2.1)

def signTrace : Leaf.Effect Report := do
  let b ← buffer seed 412
  let p ← Alias29.Images.FieldTree.Sr.Next.searchP (ctx b.2.1) (toTr Uniform2753.Top.root) 10
  return (p,b)

#print axioms signTrace
end
end Uniform2753.Service.Crown

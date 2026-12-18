import Uniform2754ImagesSweep
import Uniform2754ImagesTarget
namespace Alias29.U2754.Images.Bank
open ShrincsGolf OracleComp OracleSpec
open Uniform2754.Calls (Width)
open Alias29.Images.Ring
open Alias29.Images.FieldTree (Node)
open Alias29.Shortage.Final (table)
open Alias29.U2754.Digest (Place)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6500
set_option exponentiation.threshold 600
attribute [local irreducible] book table initialData

def ht : Width → ℕ
  | .w16 => 4
  | .w32 => 5
  | .w64 => 6
def profile (s : Place) := ht (Uniform2754.Calls.Digest.width s)

def batch (key : BitVec 128) (s : Place) (j : Fin 46) (d : ℕ → Node) : Batch where
  hdr := BitVec.ofNat 64 (231 + (owner s).val*256)
  want := 0
  guard := if j.val = 45 then 1 else 0
  slot := pos j.val
  layer := j.val
  cap := cap j.val
  dst := buffer j.val
  src := buffer (j.val+1)
  width := width (profile s) j.val
  data := d
  key := key
  hl := j.isLt
  hc := capBound _
  hw := widthMax _ _
  good := slotOk j.isLt
  lo := (bufferBound j.val).1
  al := (bufferBound j.val).2.1
  upper := by have := (bufferBound j.val).2.2;have := widthMax (profile s) j.val;omega
  seed := by split;next he => rw [he];decide
             next => intro h;exact (h rfl).elim

variable (key : BitVec 128) (s : Place) (c : Context)
def applyRow (j : Fin 46) (d : ℕ → Node) :=
  (evalWithAnswerFn (table c) (batch key s j d).work).data

theorem row_eq (j : Fin 46) (hj : 2 ≤ j.val) (d : ℕ → Node) :
    applyRow key s (initialData c) j d = applyRow key s c j d := by
  let p := batch key s j d
  have tag : p.hdr.toNat % 256 = 231 := by
    change (BitVec.ofNat 64 (231 + (owner s).val*256)).toNat % 256 = 231
    rw [BitVec.toNat_ofNat]
    omega
  exact congrArg Batch.Values.data (sweepSame p (priorEq p hj tag c) p.width 0)

def down : Fin 44 → ℕ → Node
  | ⟨0,_⟩ => applyRow key s c 45 (fun _ => 0)
  | ⟨n+1,h⟩ => applyRow key s c ⟨44-n,by omega⟩ (down ⟨n,by omega⟩)
termination_by i => i.val

theorem down_eq (i : Fin 44) : down key s (initialData c) i = down key s c i := by
  rcases i with ⟨i,h⟩
  induction i with
  | zero => rw [down,down,row_eq _ _ _ _ (by decide)]
  | succ n ih =>
    rw [down,down,ih,row_eq _ _ _ _ (by simp;omega)]
#print axioms down_eq
end
end Alias29.U2754.Images.Bank

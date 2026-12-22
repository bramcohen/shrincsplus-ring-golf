import Uniform2754ChainOrderedProofNativeFlash
import Uniform2754ChainOrderedProofNativePageLiteral
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Third.Flat
open Contacts Paths Finset Batch
open _root_.Alias29 _root_.Alias29.CDF RapidRank
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option maxHeartbeats 200000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1000000
set_option Elab.async false

def pairCode (p : Coeff) := p.1 + (p.2 <<< 20)
def code : Atom → ℕ := fun (w,s,A,B,u,v,h) =>
  ((((((pairCode h <<< 40) + pairCode v) <<< 40) + pairCode u) <<< 40) + pairCode B) * 2^100 +
    (pairCode A <<< 60) + (pairCode s <<< 20) + w.toNat
def pack (v : List Atom) :=
  v.length + (v.foldr (fun p n => code p + (n <<< 260)) 0 <<< 16)
def readPair (u : ℕ) : Coeff := (u%1048576, (u >>> 20)%1048576)
def readAtom (u : ℕ) : Atom :=
  ((u%1048576:ℕ),readPair (u >>> 20),readPair (u >>> 60),readPair (u >>> 100),
    readPair (u >>> 140),readPair (u >>> 180),readPair (u >>> 220))
def readBank (V : ℕ) := (List.range (V%65536)).map fun j =>
  readAtom ((V >>> (16+j*260))%2^260)

structure Store (i a j n : Bool) where
  rows : List Atom
  saved : rows = atoms i a j n

macro "saveThird " i:term:arg a:term:arg j:term:arg n:term:arg : term =>
  `((Store.mk (readBank (pageLiteral (pack (atoms $i $a $j $n)))) (by decide +kernel) :
    Store $i $a $j $n))

def pilot : Store false false false false := saveThird false false false false
#print axioms pilot
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Third.Flat

-- LowDeck
import Uniform2754ChainPrefixProofMatRow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Block0N3
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 500000
set_option maxRecDepth 32000
set_option Elab.async false
def row0x0 (i o : Bool) (t : ℕ) : ℕ × ℕ :=
  if i=false ∧ o=false ∧ t=0 then (0x85eb49767c81,0x41133aa0ae8dfd7849c001f1938580a650c6b7649a8c7e1e56c0a28946963f4a49cee12f9450f1c830f638f0a81b4172d138705b5c4c63bf5882949929866b9e7c33ebde381f5d849347629325238e9ec013c5e60e6bd2c8b9414a1c80) else
  if i=false ∧ o=true ∧ t=0 then (0xee317f6f2a81,0x382b1fdb032386d46c121f1a443c5b28cb96a12f7e202083661cb19d03307b1d11b126845b4c7d72ca96e6a18e722461ab378c039193059694c77e50b222a29abda195b8e2d12ac732ae5ef6678d99647686057f188122a27da1783f8ea80) else
  (1,0)
def row0x1 (i o : Bool) (t : ℕ) : ℕ × ℕ :=
  (1,0)
def row0x2 (i o : Bool) (t : ℕ) : ℕ × ℕ :=
  (1,0)
def row0x3 (i o : Bool) (t : ℕ) : ℕ × ℕ :=
  (1,0)
def row1x0 (i o : Bool) (t : ℕ) : ℕ × ℕ :=
  (1,0)
def row1x1 (i o : Bool) (t : ℕ) : ℕ × ℕ :=
  (1,0)
def row1x2 (i o : Bool) (t : ℕ) : ℕ × ℕ :=
  (1,0)
def row2x0 (i o : Bool) (t : ℕ) : ℕ × ℕ :=
  (1,0)
def row2x1 (i o : Bool) (t : ℕ) : ℕ × ℕ :=
  (1,0)
def row3x0 (i o : Bool) (t : ℕ) : ℕ × ℕ :=
  (1,0)
def table : Deck := fun e l i o t =>
  if e=0 ∧ l=0 then row0x0 i o t else
  if e=0 ∧ l=1 then row0x1 i o t else
  if e=0 ∧ l=2 then row0x2 i o t else
  if e=0 ∧ l=3 then row0x3 i o t else
  if e=1 ∧ l=0 then row1x0 i o t else
  if e=1 ∧ l=1 then row1x1 i o t else
  if e=1 ∧ l=2 then row1x2 i o t else
  if e=2 ∧ l=0 then row2x0 i o t else
  if e=2 ∧ l=1 then row2x1 i o t else
  if e=3 ∧ l=0 then row3x0 i o t else
  (1,0)
def Correct (e l : ℕ) := ∀ (i o : Bool) (t : Fin 3),
  table e l i o t.val =
    (radixFor 16 0 e l (3-(e+l)) i o t, slab 16 0 e l (3-(e+l)) i o t)
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Block0N3

import Uniform2754ChainFootprintUniversalPart0
import Uniform2754ChainFootprintUniversalPart1
import Uniform2754ChainFootprintUniversalPart2
import Uniform2754ChainFootprintUniversalPart3
import Uniform2754ChainFootprintUniversalPart4
import Uniform2754ChainFootprintUniversalPart5
import Uniform2754ChainFootprintUniversalPart6
import Uniform2754ChainFootprintUniversalPart7
import Uniform2754ChainFootprintUniversalPart8
import Uniform2754ChainFootprintUniversalPart9
import Uniform2754ChainFootprintUniversalPart10
import Uniform2754ChainFootprintUniversalPart11
import Uniform2754ChainFootprintUniversalPart12
import Uniform2754ChainFootprintUniversalPart13
import Uniform2754ChainFootprintUniversalPart14
import Uniform2754ChainFootprintUniversalPart15
import Uniform2754ChainFootprintUniversalPart16
import Uniform2754ChainFootprintUniversalPart17
import Uniform2754ChainFootprintUniversalPart18
import Uniform2754ChainFootprintUniversalPart19
import Uniform2754ChainFootprintUniversalPart20
import Uniform2754ChainFootprintUniversalPart21
import Uniform2754ChainFootprintUniversalPart22
import Uniform2754ChainFootprintUniversalPart23
import Uniform2754ChainFootprintUniversalPart24
import Uniform2754ChainFootprintUniversalPart25
import Uniform2754ChainFootprintUniversalPart26
import Uniform2754ChainFootprintUniversalPart27
import Uniform2754ChainFootprintUniversalPart28
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Gather.Universal.Late
open Sparse
set_option maxHeartbeats 600000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 20000000
set_option Elab.async false

noncomputable section

def lookup (d : ℕ) (hd : d ≤ 28) : Record d :=
  match d, hd with
  | 0, _ => row0
  | 1, _ => row1
  | 2, _ => row2
  | 3, _ => row3
  | 4, _ => row4
  | 5, _ => row5
  | 6, _ => row6
  | 7, _ => row7
  | 8, _ => row8
  | 9, _ => row9
  | 10, _ => row10
  | 11, _ => row11
  | 12, _ => row12
  | 13, _ => row13
  | 14, _ => row14
  | 15, _ => row15
  | 16, _ => row16
  | 17, _ => row17
  | 18, _ => row18
  | 19, _ => row19
  | 20, _ => row20
  | 21, _ => row21
  | 22, _ => row22
  | 23, _ => row23
  | 24, _ => row24
  | 25, _ => row25
  | 26, _ => row26
  | 27, _ => row27
  | 28, _ => row28
  | _+29, h => False.elim (by omega)

def book (d : ℕ) := if h : d ≤ 28 then (lookup d h).1 else row0.1

theorem checked : Complete 28 16 8 width book := by
  intro d hd
  rw [book,dif_pos hd]
  exact (lookup d hd).2

def pool := cache 28 width book

def fourth := finalRates (Port.physical 28 16 8) 28 width book

theorem pool_valid {D : Deck} {n : ℕ} (a : Agrees D n 16 8) (h : n ≤ 28) :
    Port.Valid D n pool := transfer checked a h

theorem fourth_valid {D : Deck} {n : ℕ} (a : Agrees D n 16 8) (h : n ≤ 28) :
    Fourth.Direct D n fourth := transfer_final checked a h

#print axioms checked
#print axioms pool_valid
#print axioms fourth_valid
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Gather.Universal.Late

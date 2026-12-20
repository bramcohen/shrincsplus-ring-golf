import Uniform2754HighSourceOrderedEventOrdMultiHelper

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

open Paths

abbrev WordIndex (b : Fin 11) := Fin (radix b.val)

variable (b : Fin 11)

def readWord (y : Ticket) : WordIndex b := (splitRanks y.2).1 b

def wordDigits (u : WordIndex b) (d : Fin 4) := digitAt b.val u (4*b.val + d.val)

theorem read_digit (y : Ticket) (d : Fin 4) :
    Event.digits y (4*b.val + d.val) = wordDigits b (readWord b y) d :=
  ordinaryAt _ _ b (by omega)

def writeWord (y : Ticket) (u : WordIndex b) : Ticket :=
  (y.1,splitRanks.symm (Function.update (splitRanks y.2).1 b u,(splitRanks y.2).2))

theorem read_write (y : Ticket) (u : WordIndex b) :
    readWord b (writeWord b y u) = u := by
  simp [readWord,writeWord]

theorem write_twice (y : Ticket) (u : WordIndex b) :
    writeWord b (writeWord b y u) (readWord b y) = y := by
  simp [writeWord,readWord]

def swapWord (v : Ticket × WordIndex b) : Ticket × WordIndex b :=
  (writeWord b v.1 v.2,readWord b v.1)

theorem swap_twice : Function.Involutive (swapWord b) := by
  rintro ⟨y,u⟩
  simp only [swapWord,read_write,write_twice]

#print axioms swap_twice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

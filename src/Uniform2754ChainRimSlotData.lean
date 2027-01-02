import Uniform2754ChainWarmProofTraceGenerate

/-! Rank witnesses from Alias29Alphabet for the eleven catalogues in
generators/Uniform2754ChainRimBatch.py. Each pair holds the packed index of
every word in alphabet order and the rows, frequencies and distinct row count.
The slot modules check the indices with fastRank and the frequencies with spectrum. -/
namespace WarmCore
set_option maxHeartbeats 10000000

abbrev RimSlots := Fin 16 → Nat × Bin

def slotsU16B0N0 : RimSlots := Generate.rimSlotsOfList (eval% Generate.generateList 16 0 0 true)
def slotsU16B0N2 : RimSlots := Generate.rimSlotsOfList (eval% Generate.generateList 16 0 2 true)
def slotsU16B1N0 : RimSlots := Generate.rimSlotsOfList (eval% Generate.generateList 16 1 0 true)
def slotsU16B1N2 : RimSlots := Generate.rimSlotsOfList (eval% Generate.generateList 16 1 2 true)
def slotsU32B1N0 : RimSlots := Generate.rimSlotsOfList (eval% Generate.generateList 32 1 0 true)
def slotsU32B1N2 : RimSlots := Generate.rimSlotsOfList (eval% Generate.generateList 32 1 2 true)
def slotsU64B1N0 : RimSlots := Generate.rimSlotsOfList (eval% Generate.generateList 64 1 0 true)
def slotsU64B1N2 : RimSlots := Generate.rimSlotsOfList (eval% Generate.generateList 64 1 2 true)
def slotsU16B7N0 : RimSlots := Generate.rimSlotsOfList (eval% Generate.generateList 16 7 0 true)
def slotsU16B7N2 : RimSlots := Generate.rimSlotsOfList (eval% Generate.generateList 16 7 2 true)
def slotsU16B8N1 : RimSlots := Generate.rimSlotsOfList (eval% Generate.generateList 16 8 1 true)

end WarmCore

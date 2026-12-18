import Uniform2754ChainRadiusProofJointFast22
namespace RadiusMini.Trial
def sums (f : Fin 16 → Nat) := ((List.finRange 16).map f).sum
theorem sumsEq (f : Fin 16 → Nat) :
    sums f = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + (0)))))))))))))))) := by rfl
end RadiusMini.Trial

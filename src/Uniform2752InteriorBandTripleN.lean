import Uniform2752InteriorBandChunks

/-! The four products are independent of the block mask. See InteriorTransportPrimitive2752.md. -/
namespace Uniform2752InteriorBandRates.Cache
open Uniform2752InteriorBandLane Uniform2752InteriorBandTransport
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def input (v : Donors) (s n : Nat) := sel (source v s n)

def combinedBest (s a b c d : Nat) (x y : Bool) :=
  shortBest (Nat.add (if pick s 10 x y then a else 0)
    (Nat.add (if pick s 11 x y then b else 0)
      (Nat.add (if pick s 12 x y then c else 0) (if pick s 13 x y then d else 0))))

theorem four_eq_chunks (v : Donors) (s : Nat) (x y : Bool) :
    four v s x y =
      choose (pick s 10 x y) (input v s 10) ++
      (choose (pick s 11 x y) (input v s 11) ++
      (choose (pick s 12 x y) (input v s 12) ++
      (choose (pick s 13 x y) (input v s 13) ++ []))) := by
  have e (r : Bool) (a : List Nat) :
      sel (if r then a else zero10) = choose r (sel a) := by cases r <;> rfl
  simp only [four,e]
  rfl

def tripleN (I : Inputs) (v : Donors) (s : Nat) :=
  let r := input v s
  if okRow (r 10) && okRow (r 11) && okRow (r 12) && okRow (r 13) then
    let k := combinedBest s (dotN (r 10) (chunk 0)) (dotN (r 11) (chunk 1))
      (dotN (r 12) (chunk 2)) (dotN (r 13) (chunk 3))
    (k true false,k false true,k true true)
  else triple I v s

theorem tripleN_eq (I : Inputs) (v : Donors) (s : Nat) : tripleN I v s = triple I v s := by
  unfold tripleN
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h
    have e (x y : Bool) : run 6 32 (I.tables false).joint colN (four v s x y) =
        combinedBest s (dotN (input v s 10) (chunk 0)) (dotN (input v s 11) (chunk 1))
          (dotN (input v s 12) (chunk 2)) (dotN (input v s 13) (chunk 3)) x y := by
      rw [four_eq_chunks,fourRun _ (choose_ok a _) (choose_ok b _) (choose_ok c _) (choose_ok d _)]
      simp only [choose_dot]
      rfl
    simp only [triple,e]
  · rfl

#print axioms tripleN_eq
end Uniform2752InteriorBandRates.Cache

import Uniform2754HighSourceOrderedEventOrdChainCoord
import Uniform2754HighSourceOrderedEventPairCount

/-! A complete turn in the sh coordinate, starting at the forbidden
root. The scan reads the successors and ends at that root. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

def walk (x : Site) (n : ℕ) : List Site :=
  List.ofFn fun i : Fin n => sh^[i.val] x

theorem walk_succ (x : Site) (n : ℕ) :
    walk x (n+1) = x :: walk (sh x) n := by
  rw [walk,List.ofFn_succ,walk]
  rfl

theorem walk_cc (x : Site) (n : ℕ) :
    cc (sh^[n] x) = cc x + (n : ZMod 2049) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', cc_sh, ih, Nat.cast_succ, add_assoc]

theorem walk_end (x : Site) : sh^[2049] x = x := by
  apply cc_inj
  rw [walk_cc, ZMod.natCast_self, add_zero]

theorem walk_bijective (x : Site) :
    Function.Bijective (fun i : Site => sh^[i.val] x) := by
  apply Finite.injective_iff_bijective.mp
  intro i j h
  have he := congrArg cc h
  rw [walk_cc,walk_cc] at he
  have h' := add_left_cancel he
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at h'
  exact Fin.ext h'

theorem walk_prod (x : Site) (f : Site → ℝ) :
    ((walk x 2049).map f).prod = ∏ y : Site, f y := by
  rw [walk,List.map_ofFn,List.prod_ofFn]
  exact Fintype.prod_bijective _ (walk_bijective x) _ _ (fun _ => rfl)

theorem read_all (x y : Site) : y ∈ (walk x 2049).map sh := by
  obtain ⟨z,rfl⟩ := (Finite.injective_iff_bijective.mp sh_inj).2 y
  obtain ⟨i,hi⟩ := (walk_bijective x).2 z
  apply List.mem_map.mpr
  refine ⟨z, ?_, rfl⟩
  rw [walk,List.mem_ofFn]
  exact ⟨i,hi⟩

#print axioms walk_prod
#print axioms read_all
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early

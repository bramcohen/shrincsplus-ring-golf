import Uniform2754TransportBottomDriverUntouched
namespace Uniform2754.Compiler.Tape
open ShrincsGolf
open Uniform2754.Menu (Answer Label Half)
open Uniform2754.Menu.Transport
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
variable {sz : Sizes} {K A B : Type} [Fintype K] [DecidableEq K] (w : Layout K)
    (a c : K → Accepted) (u : Setup K A) (v : Setup K B)
    (m : MatchSlots a c)
    (sel : original (w.build c v) = original (w.build a u))
    (T U : Table)

omit [Fintype K] [DecidableEq K] in
theorem unfilled (q : Query) (k : Cell) (use : selectedRegion w q) (key : one q = some k) :
    vacant w a u k ↔ ∀ o, ¬Matches w a u (original (w.build a u)) q o := by
  constructor
  · intro empty o h
    have eq : addr q = k.val := by
      unfold one at key
      split at key
      · exact congrArg Fin.val (Option.some.inj key)
      contradiction
    exact empty.2 _ (.inl ⟨o,h.1,rfl⟩) (Fin.ext (h.2.2.symm.trans eq))
  intro h
  obtain ⟨j,hj,vj⟩ := empty_key w a u q use h
  rw [Option.some.inj (key.symm.trans hj)]
  exact vj

include m sel
theorem test_same (q : Query) (use : selectedRegion w q) :
    eligible (vacant w a u) q = eligible (vacant w c v) q := by
  unfold eligible
  cases e : one q with
  | none => rfl
  | some k =>
    have t (o : Layout.Output K) : Matches w a u (original (w.build a u)) q o ↔
        Matches w c v (original (w.build c v)) q o := by
      unfold Matches
      rw [←examined_same a c m o,sel]
      refine and_congr_right fun seen => and_congr_right fun mid => ?_
      rw [mid_keys w a c u v m _ o seen mid]
    have eq : vacant w a u k ↔ vacant w c v k := by
      rw [unfilled w a u q k use e,unfilled w c v q k use e]
      exact forall_congr' fun o => not_congr (t o)
    by_cases h : vacant w a u k
    · simp [Option.filter,h,eq.mp h]
    simp [Option.filter,h,mt eq.mpr h]

theorem same_at (state : Session sz × (K × Coord → Bool)) :
    atStep w a u (gate w) (vacant w a u) state =
    atStep w c v (gate w) (vacant w c v) state := by
  rcases state with ⟨⟨r,es⟩,z⟩
  cases r with
  | done | sign => rfl
  | ask q k =>
    by_cases h : selectedRegion w q
    · by_cases fresh : cached q es = none
      · simpa only [atStep,observation,fresh,gate,h,decide_true,eq_self_iff_true,and_self,
          if_true,Option.bind_some] using test_same w a c u v m sel q h
      simp [atStep,observation,fresh]
    simp [atStep,observation,gate,h]

theorem same_walk (safe : AgreesOff w T U a u) (s : Service sz (K × Coord))
    (pg : Raw sz Bool) {n : ℕ} (d : Tape n) (j : ℕ) :
    walk w a u (physicalDraw w a u T) s pg (gate w) d j =
    walk w c v (physicalDraw w c v U) s pg (gate w) d j := by
  have ret : Retained w c v U (physicalDraw w a u T) := by
    intro o ho mid
    have seen := (examined_same a c m o).mpr ho
    have eq : (w.build c v).cell (original (w.build c v)) (w.read o) =
        (w.build a u).cell (original (w.build a u)) (w.read o) := by
      rw [sel]
      exact Fin.ext (mid_keys w a c u v m _ o seen mid).symm
    rw [eq,safe _ (fun h => h.2 _ (.inl ⟨o,seen,rfl⟩) rfl)]
    rfl
  unfold walk
  have he := retained_run w c v U _ (taped s (gate w) d) pg ret j
  dsimp only at he
  rw [← he,sel,install_same w a c u v m]

#print axioms same_walk
end
end Uniform2754.Compiler.Tape


import Uniform2754CompleteProfile
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 1000000

namespace Coins.Density

variable {s : ℕ} {S : Finset Seed} {d : ℚ}

/-- Group the last two directions separately. No rotation stability
is required in this direction. -/
theorem bounded.point (h : bounded s S d) (hs : s ≤ 36) : pointwise s S (d * 2^46) := by
  intro y T sub same
  have nn : 0 ≤ d * 2^s :=
    (Nat.cast_nonneg _).trans (h (y,fun _ => false))
  have cnt : (T.card : ℚ) * 2^(44-s) ≤
      (Fintype.card Coins.Pair : ℚ) * (d * 2^s * 2^(44-s)) := by
    rw [← card_univ]
    refine groupCount (fun x : Seed => taps x.2) T univ (fun _ _ => mem_univ _) _ _ ?_
    intro V l bits
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    by_cases ne : V.Nonempty
    · obtain ⟨a,ha⟩ := ne
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h (key s a))
      intro x hx
      refine mem_filter.mpr ⟨(mem_filter.mp (sub (l hx))).1,Prod.ext
        ((mem_filter.mp (sub (l hx))).2.trans (mem_filter.mp (sub (l ha))).2.symm) ?_⟩
      funext i
      have e := bits x hx a ha
      change x.2 ⟨i.val,_⟩ = a.2 ⟨i.val,_⟩
      by_cases h0 : i.val = 0
      · have k : (⟨i.val,by omega⟩ : Fin 46) = 0 := Fin.ext h0
        rw [k]
        exact congrArg Prod.snd e
      by_cases h1 : i.val = 1
      · have k : (⟨i.val,by omega⟩ : Fin 46) = 1 := Fin.ext h1
        rw [k]
        exact congrArg Prod.fst e
      rw [←bitRound _ x.2,←bitRound _ a.2]
      exact (same x (l hx) a (l ha)).2 (45-i.val) (by omega) (by omega)
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
    exact nn
  rw [show Fintype.card Coins.Pair = 4 by decide,Nat.cast_ofNat,mul_assoc d,←pow_add,
    show s+(44-s)=44 by omega] at cnt
  exact cnt.trans_eq (by ring)

#print axioms bounded.point
end Coins.Density
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

import Uniform2754CompleteTranslate
import Uniform2754CompleteEnlarge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000

namespace Coins.Density
open Coins.Account Paired Wide.Repair.Hybrid
open PhysicalRanks
variable {n s : ℕ} {z : Site} {a b : Fin n → Contacts.Path} {w w' : Contacts.Path}
  {T K : Finset (Fin n)} {v : DrawRanks n} {l : Rows (Fin n)} {f : Fin 4 → Fin n}

theorem finishTranslated (hs : s ≤ 36) (hw : Translated s z w w')
    (h : ∀ i ∈ T, Translated s z (a i) (b i)) (p : Finish w a v T l f) :
    Finish w' b v T l f := by
  have eq (i : Fin n) (hi : i ∈ T) (d : Fin 8) :
      Reentry.event (b i) w' (36+d.val) = Reentry.event (a i) w (36+d.val) :=
    copies.event (by omega : s ≤ 36+d.val) (h i hi _ (by omega)) (hw _ (by omega))
  refine ⟨p.layout,p.keys,?_,?_,p.marked,?_,?_⟩
  · intro d
    rw [p.gaps d]
    unfold heard
    apply exists_congr
    intro i
    apply and_congr_right
    intro hi
    simp only [sends,eq i hi]
  · intro d m hm
    obtain ⟨lo,hi,mark⟩ := p.markers d m hm
    have e := (h m.key (p.marked d m hm) (36+d.val+1+m.i) (by omega)).1
    exact ⟨lo,hi,mark.1,mark.2.1,((hw (36+d.val) (by omega)).siteRelative (by omega) e _).mpr mark.2.2⟩
  · intro i hi
    simpa only [awake,eq i hi] using p.active i hi
  intro d
  have lo : s ≤ 44 := by omega
  exact ⟨(p.team d).1,(endMatch lo (h (f d) (p.team d).1 45 (by omega)) (hw 44 lo)
    (hw 45 (by omega)) (copies.event lo (h (f d) (p.team d).1 44 lo) (hw 44 lo)) _ _ d).mpr (p.team d).2⟩

theorem endsTranslated {x y : Fin n → Seed} (hs : s ≤ 36)
    (hw : Translated s z w w') (h : ∀ i ∈ T, Translated s z (play (x i)) (play (y i)))
    (p : ends w v T K x) : ends w' v T K y := by
  obtain ⟨e,l,f,r⟩ := p
  refine ⟨e.trans ?_,l,f,finishTranslated hs hw (a:=play ∘ x) (b:=play ∘ y) h r⟩
  ext i
  by_cases hi : i ∈ T
  · simp only [central,mem_filter,Function.comp_apply,(h i hi 36 hs).1,(hw 36 hs).1,normalEq]
  simp [central,hi]

#print axioms endsTranslated
end Coins.Density
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

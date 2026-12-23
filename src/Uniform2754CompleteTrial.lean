import Uniform2754CompleteAgree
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
variable {n s B : ℕ} {a b : Fin n → Contacts.Path} {w : Contacts.Path}
  {T K : Finset (Fin n)} {v : DrawRanks n} {l : Rows (Fin n)} {f : Fin 4 → Fin n}

theorem finishAfter (hs : s ≤ 36) (h : ∀ i, Agree s (a i) (b i))
    (p : Finish w a v T l f) : Finish w b v T l f := by
  have eq (i : Fin n) (d : Fin 8) :
      Reentry.event (a i) w (36+d.val) = Reentry.event (b i) w (36+d.val) :=
    (h i).emits (by omega)
  refine ⟨p.layout,p.keys,?_,?_,p.marked,?_,?_⟩
  · intro d
    rw [p.gaps d]
    simp only [heard,sends,eq]
  · intro d m hm
    obtain ⟨l,u,mark⟩ := p.markers d m hm
    refine ⟨l,u,?_⟩
    unfold markAt FrameOf.marker at mark ⊢
    simp only [unitTape] at mark ⊢
    rw [← (h m.key).site (36+d.val+1+m.i) (by omega)]
    exact mark
  · intro i hi
    simpa only [awake,eq] using p.active i hi
  intro d
  have e : endAt (a (f d)) (column (v.2 (f d))) = endAt (b (f d)) (column (v.2 (f d))) := by
    rw [endAt,endAt,(h _).site 44 (by omega),(h _).dir 44 (by omega),(h _).dir 45 (by omega)]
  rw [←e]
  exact p.team d

theorem endsAfter {x y : Fin n → Seed} (hs : s ≤ 36)
    (h : ∀ i, Agree s (play (x i)) (play (y i))) (p : ends w v T K x) :
    ends w v T K y := by
  obtain ⟨e,l,f,r⟩ := p
  refine ⟨e.trans ?_,l,f,finishAfter hs (a:=play ∘ x) (b:=play ∘ y) h r⟩
  ext i
  simp only [central,mem_filter,Function.comp_apply,(h i).site 36 hs]

theorem trialAfter {x y : Fin n → Seed} (hs : s ≤ 36) (h : keys s x = keys s y)
    (t : Tape) (u : Bonus n) :
    terminalTrial B T K v t u.1 x u.2 ↔ terminalTrial B T K v t u.1 y u.2 := by
  have eq (i : Fin n) : key s (shifts u x i) = key s (shifts u y i) :=
    rotateKey hs (congrFun h i) _
  exact ⟨endsAfter (x:=shifts u x) (y:=shifts u y) hs (fun i => agree hs (eq i)),
    endsAfter (x:=shifts u y) (y:=shifts u x) hs (fun i => agree hs (eq i).symm)⟩

#print axioms trialAfter
end Coins.Density
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

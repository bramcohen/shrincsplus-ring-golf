import Uniform2754IncompleteRankSplit
import Uniform2754HighSourceOrbitFirstRoleBeam
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
variable {B : ℕ} {k : Fin 3} {U : Finset (Fin n)} {e : Shape n}

private theorem chain {d : ℕ} {x y z : Rank} (a : sameLate d x y) (b : sameLate d y z) :
    sameLate d x z := ⟨a.1.trans b.1,fun i h => (a.2 i h).trans (b.2 i h)⟩

private theorem back {d : ℕ} {x y : Rank} (a : sameLate d x y) :
    sameLate d y x := ⟨a.1.symm,fun i h => (a.2 i h).symm⟩

theorem earliestFree (k : Fin 3) (B : ℕ) (U : Finset (Fin n)) (e : Shape n) :
    futureOnly (B/4) (fun v => earliest k B U v e) := by
  have go (u v : DrawRanks n) (x : sameLate (B/4) u.1 v.1)
      (b : ∀ i, sameLate (B/4) (u.2 i) (v.2 i)) :
      earliest k B U u e → earliest k B U v e := by
    rintro ⟨r,a,h,z,q,g,c⟩
    exact ⟨r,a,h,chain z x,q,fun i hi => ⟨chain (g i hi).1 (b i),(g i hi).2⟩,c⟩
  exact fun u v x b => ⟨go u v x b,go v u (back x) (fun i => back (b i))⟩

def atom (k : Fin 3) (t B : ℕ) (Q : Ticket → Prop) (A : Family n)
    (U : Finset (Fin n)) (e : Shape n) (z : Bucket n × Ticket) :=
  ((passed k z.1 Q t B z.2 ∧ turns z.2 B e.1) ∧
    joint k B false A U e.2 ((Event.path k z.2).site B) z.1) ∧
      earliest k B U (ranksOf (z.2,z.1)) e

theorem selectAtom (stop : B ≤ 44) {Q : Ticket → Prop} {A : Family n}
    {z : Bucket n × Ticket} (ok : Event.regular k z.1 z.2) (q : Q z.2) (a : history A z.1) :
    ∃ U : Finset (Fin n), U.Nonempty ∧ ∃ e ∈ inventory B U, atom k t B Q A U e z := by
  obtain ⟨S,v,ne,ess,contacts⟩ := roles stop ok
  have pick (i : Fin n) : ∃ w, (i∈S → firstContact k B z.2 (z.1 i) w) ∧
      (i∉S → w=⟨0,0,[]⟩) := by
    by_cases m : i∈S
    · obtain ⟨w,h⟩ := chooseFirst (v:=v i) (k:=k) (B:=B) (r:=z.2) (x:=z.1 i) (contacts i m)
      exact ⟨w,fun _ => h,fun p => (p m).elim⟩
    exact ⟨⟨0,0,[]⟩,fun h => (m h).elim,fun _ => rfl⟩
  choose w hw using pick
  let e : Shape n := (readBits z.2 B (46-B),w)
  have same (x : Rank) : sameLate (B/4) x x := ⟨rfl,fun _ _ => rfl⟩
  have ear : earliest k B S (ranksOf (z.2,z.1)) e :=
    ⟨z.2,z.1,ess,same _,rfl,fun i h => ⟨same _,(hw i).1 h⟩,fun i => (hw i).2⟩
  exact ⟨S,ne,e,inInventory ear,⟨⟨⟨q,fun i _ h => ok.1 i (by omega)⟩,
    (readBitsOk _ _ _).2⟩,a,fun i h => ((hw i).1 h).1.2⟩,ear⟩

theorem inventoryCover (stop : B ≤ 44) (Q : Ticket → Prop) (A : Family n) :
    probability (fun z : Bucket n × Ticket => Event.regular k z.1 z.2 ∧ Q z.2 ∧ history A z.1) ≤
    ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.Nonempty),
      ∑ e ∈ inventory B S, probability (atom k t B Q A S e) := by
  refine bucketUnion _ _ (fun S z => ∃ e ∈ inventory B S, atom k t B Q A S e z) _ ?_ ?_
  · rintro z ⟨ok,q,a⟩
    obtain ⟨S,ne,m⟩ := selectAtom (t:=t) stop ok q a
    exact ⟨S,mem_filter.mpr ⟨mem_univ _,ne⟩,m⟩
  intro S _
  exact bucketUnion _ _ (atom k t B Q A S) _ (fun _ h => h) (fun _ _ => le_rfl)

#print axioms earliestFree
#print axioms inventoryCover
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

import Uniform2754IncompleteTerminalSelect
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

/-- The two ordinary end cuts use only the retained outer halves.
The other cuts still use the full set of private probes. -/
def criterion (B : ℕ) (k : Fin 3) (r : Ticket) (b : Bucket n) (s : Finset (Fin n)) :=
  if B = 36 ∨ B = 40 then Terminal.needed B k r b s else essential B k r b s

def selected (k : Fin 3) (B : ℕ) (U : Finset (Fin n)) (d : DrawRanks n) (e : Shape n) :=
  ∃ (x : Ticket) (b : Bucket n), criterion B k x b U ∧
    sameLate (B/4) x.2 d.1 ∧ e.1 = readBits x B (46-B) ∧
    (∀ i ∈ U, sameLate (B/4) (b i).2 (d.2 i) ∧ firstContact k B x (b i) (e.2 i)) ∧
    ∀ i ∉ U, e.2 i = ⟨0,0,[]⟩

theorem selected44 (k : Fin 3) (s : Finset (Fin n)) (d : DrawRanks n) (e : Shape n) :
    selected k 44 s d e = earliest k 44 s d e := by
  simp only [selected,criterion,earliest,show ¬(44 = 36 ∨ 44 = 40) by decide,if_false]

theorem selectedMem {d : DrawRanks n} (m : selected k B U d e) : e ∈ inventory B U := by
  obtain ⟨x,b,_,_,p,a,c⟩ := m
  apply mem_product.mpr
  refine ⟨wordsMem (by rw [p,(readBitsOk x B (46-B)).1]),Fintype.mem_piFinset.mpr ?_⟩
  intro i
  by_cases h : i ∈ U
  · rw [if_pos h]
    exact inFrontier (a i h).2
  rw [if_neg h,mem_singleton]
  exact c i h

theorem selectOwners {z : Bucket n × Ticket} (stop : B ≤ 44) (ok : Event.regular k z.1 z.2) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ criterion B k z.2 z.1 S ∧
      ∀ i ∈ S, ∃ w, firstContact k B z.2 (z.1 i) w := by
  by_cases late : B = 36 ∨ B = 40
  · simp only [criterion,if_pos late]
    exact Terminal.select stop ok
  obtain ⟨S,v,ne,ess,contacts⟩ := roles stop ok
  simp only [criterion,if_neg late]
  exact ⟨S,ne,ess,fun i m => chooseFirst (v:=v i) (contacts i m)⟩

theorem selectedFree (k : Fin 3) (B : ℕ) (U : Finset (Fin n)) (e : Shape n) :
    futureOnly (B/4) (fun v => selected k B U v e) := by
  have go (u v : DrawRanks n) (x : sameLate (B/4) u.1 v.1)
      (b : ∀ i, sameLate (B/4) (u.2 i) (v.2 i)) :
      selected k B U u e → selected k B U v e := by
    rintro ⟨r,a,h,z,q,g,c⟩
    exact ⟨r,a,h,chain z x,q,fun i hi => ⟨chain (g i hi).1 (b i),(g i hi).2⟩,c⟩
  exact fun u v x b => ⟨go u v x b,go v u (back x) (fun i => back (b i))⟩

def atom (k : Fin 3) (t B : ℕ) (Q : Ticket → Prop) (A : Family n)
    (U : Finset (Fin n)) (e : Shape n) (z : Bucket n × Ticket) :=
  ((passed k z.1 Q t B z.2 ∧ turns z.2 B e.1) ∧
    joint k B false A U e.2 ((Event.path k z.2).site B) z.1) ∧
      selected k B U (ranksOf (z.2,z.1)) e

theorem selectAtom (stop : B ≤ 44) {Q : Ticket → Prop} {A : Family n}
    {z : Bucket n × Ticket} (ok : Event.regular k z.1 z.2) (q : Q z.2) (a : history A z.1) :
    ∃ U : Finset (Fin n), U.Nonempty ∧ ∃ e ∈ inventory B U, atom k t B Q A U e z := by
  obtain ⟨S,ne,ess,contacts⟩ := selectOwners (z:=z) stop ok
  have pick (i : Fin n) : ∃ w, (i∈S → firstContact k B z.2 (z.1 i) w) ∧
      (i∉S → w=⟨0,0,[]⟩) := by
    by_cases m : i∈S
    · obtain ⟨w,h⟩ := contacts i m
      exact ⟨w,fun _ => h,fun p => (p m).elim⟩
    exact ⟨⟨0,0,[]⟩,fun h => (m h).elim,fun _ => rfl⟩
  choose w hw using pick
  let e : Shape n := (readBits z.2 B (46-B),w)
  have same (x : Rank) : sameLate (B/4) x x := ⟨rfl,fun _ _ => rfl⟩
  have ear : selected k B S (ranksOf (z.2,z.1)) e :=
    ⟨z.2,z.1,ess,same _,rfl,fun i h => ⟨same _,(hw i).1 h⟩,fun i => (hw i).2⟩
  exact ⟨S,ne,e,selectedMem ear,⟨⟨⟨q,fun i _ h => ok.1 i (by omega)⟩,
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

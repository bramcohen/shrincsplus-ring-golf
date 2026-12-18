import Uniform2754HighSourceOrbitFirstRoleSource
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

def claims (k : Fin 3) (r : Ticket) (b : Bucket n) (S : Finset (Fin n)) :=
  ∀ q,Seam.required q → ∃ i∈S,probe k 36 r (b i) q

theorem claimsAll {b : Bucket n} (h : Event.regular k b r) : claims k r b univ := by
  intro q e
  have d : collect k 36 r b q := by
    cases q with
    | early | cover => exact False.elim e
    | last i => exact (Masks.splitGuard _ _).mp h.2 i
    | later t ys =>
      obtain ⟨lo,hi,l⟩ := e
      exact (laterSome k 36 r b lo hi).mpr (h.1 _ hi) ys l
  obtain ⟨i,p⟩ := d
  exact ⟨i,mem_univ _,p⟩

def essential (k : Fin 3) (r : Ticket) (b : Bucket n) (S : Finset (Fin n)) :=
  claims k r b S ∧ ∀ i∈S,∃ q,Seam.required q ∧ probe k 36 r (b i) q ∧
      ∀ j∈S,probe k 36 r (b j) q → j=i

theorem minimal {b : Bucket n} (h : Event.regular k b r) :
    ∃ S : Finset (Fin n),S.Nonempty ∧ essential k r b S := by
  let C := univ.filter (claims k r b)
  have e : C.Nonempty := ⟨univ,mem_filter.mpr ⟨mem_univ _,claimsAll h⟩⟩
  obtain ⟨S,p,least⟩ := exists_min_image C Finset.card e
  have u := (mem_filter.mp p).2
  obtain ⟨i,d,_⟩ := u (.last 0) trivial
  refine ⟨S,⟨i,d⟩,u,?_⟩
  intro j m
  have missing : ¬claims k r b (S.erase j) := by
    intro z
    exact (not_le.mpr (card_erase_lt_of_mem m)) (least _ (mem_filter.mpr ⟨mem_univ _,z⟩))
  unfold claims at missing
  push Not at missing
  obtain ⟨q,hq,z⟩ := missing
  have one (l : Fin n) (a : l∈S) (f : probe k 36 r (b l) q) : l=j := by
    by_contra bad
    exact z _ (mem_erase.mpr ⟨bad,a⟩) f
  obtain ⟨l,a,f⟩ := u q hq
  exact ⟨q,hq,one l a f ▸ f,one⟩

theorem roles {b : Bucket n} (h : Event.regular k b r) :
    ∃ (S : Finset (Fin n)) (v : Fin n → Role),S.Nonempty ∧ essential k r b S ∧
      ∀ i∈S,legal (v i) ∧ attends k r (b i) (v i) := by
  obtain ⟨S,m,e⟩ := minimal h
  have w (i : Fin n) : ∃ v,i∈S → legal v ∧ attends k r (b i) v := by
    by_cases a : i∈S
    · obtain ⟨q,u,p,_⟩ := e.2 i a
      obtain ⟨v,s⟩ := fromProbe u p
      exact ⟨v,fun _ => s⟩
    exact ⟨⟨0,0,[]⟩,fun z => (a z).elim⟩
  choose v hv using w
  exact ⟨S,v,m,e,hv⟩
#print axioms roles
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

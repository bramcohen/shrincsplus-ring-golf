import Uniform2754HighSourceOrbitFirstRoleAll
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

namespace AnyCut
variable {B : ℕ}
def requiredAt (B : ℕ) : Probe → Prop
  | .last _ => True
  | .later t ys => B≤t ∧ t<44 ∧ ys.length=45-t
  | _ => False

theorem convert {q : Probe} (h : requiredAt B q) : service B q := by
  cases q with
  | early | cover => exact False.elim h
  | last => trivial
  | later => exact h.1

def claims (B : ℕ) (k : Fin 3) (r : Ticket) (b : Bucket n) (S : Finset (Fin n)) :=
  ∀ q,requiredAt B q → ∃ i∈S,probe k B r (b i) q

theorem claimsAll {b : Bucket n} (h : Event.regular k b r) : claims B k r b univ := by
  intro q e
  have d : collect k B r b q := by
    cases q with
    | early | cover => exact False.elim e
    | last i => exact (Masks.splitGuard _ _).mp h.2 i
    | later t ys =>
      obtain ⟨lo,hi,l⟩ := e
      exact (laterSome k B r b lo hi).mpr (h.1 _ hi) ys l
  obtain ⟨i,p⟩ := d
  exact ⟨i,mem_univ _,p⟩

def essential (B : ℕ) (k : Fin 3) (r : Ticket) (b : Bucket n) (S : Finset (Fin n)) :=
  claims B k r b S ∧ ∀ i∈S,∃ q,requiredAt B q ∧ probe k B r (b i) q ∧
      ∀ j∈S,probe k B r (b j) q → j=i

theorem minimal {b : Bucket n} (h : Event.regular k b r) :
    ∃ S : Finset (Fin n),S.Nonempty ∧ essential B k r b S := by
  let C := univ.filter (claims B k r b)
  have e : C.Nonempty := ⟨univ,mem_filter.mpr ⟨mem_univ _,claimsAll h⟩⟩
  obtain ⟨S,p,least⟩ := exists_min_image C Finset.card e
  have u := (mem_filter.mp p).2
  obtain ⟨i,d,_⟩ := u (.last 0) trivial
  refine ⟨S,⟨i,d⟩,u,?_⟩
  intro j m
  have missing : ¬claims B k r b (S.erase j) := by
    intro z
    exact (not_le.mpr (card_erase_lt_of_mem m)) (least _ (mem_filter.mpr ⟨mem_univ _,z⟩))
  unfold claims at missing
  push Not at missing
  obtain ⟨q,hq,z⟩ := missing
  have one (l : Fin n) (a : l∈S) (f : probe k B r (b l) q) : l=j := by
    by_contra bad
    exact z _ (mem_erase.mpr ⟨bad,a⟩) f
  obtain ⟨l,a,f⟩ := u q hq
  exact ⟨q,hq,one l a f ▸ f,one⟩

theorem roles (l : B≤44) {b : Bucket n} (h : Event.regular k b r) :
    ∃ (S : Finset (Fin n)) (v : Fin n → Role),S.Nonempty ∧ essential B k r b S ∧
      ∀ i∈S,allowed B (v i) ∧ visit k B ⟨(Event.path k r).site B,false⟩ (v i) (b i) := by
  obtain ⟨S,m,e⟩ := minimal (B:=B) h
  have w (i : Fin n) : ∃ v,i∈S → allowed B v ∧ visit k B ⟨(Event.path k r).site B,false⟩ v (b i) := by
    by_cases a : i∈S
    · obtain ⟨q,u,p,_⟩ := e.2 i a
      obtain ⟨v,s⟩ := read l (byProbe l (convert u) p)
      exact ⟨v,fun _ => s⟩
    exact ⟨⟨0,0,[]⟩,fun z => (a z).elim⟩
  choose v hv using w
  exact ⟨S,v,m,e,hv⟩
#print axioms roles
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

import Uniform2754ChainRepairPhysicalSketch
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {H : Type} [DecidableEq H] {V A : Finset H} {t : H → Ticket}
variable {s q z : ℕ} {w : Contacts.Path}
variable {d : Fin 4} {j r g : ℕ} {a : H → Contacts.Path}

variable {p p' : Policy} {b h l g' : ℕ} {D D' : Finset H}

theorem route_unique {ys : List (Finset H)} (m : route q s d p j r g A ys b h l D)
    (k : route q s d p' j r g' A ys b h l D') : D=D' := by
  induction ys generalizing A j r g g' with
  | nil => exact m.2.2.2.2.trans k.2.2.2.2.symm
  | cons U ys ih => exact ih m.2.2.2.2.2 k.2.2.2.2.2

theorem record_unique {u v : Record H}
    (m : u.fits p r q s d A g) (k : v.fits p' r q s d A g')
    (e : sketch u=sketch v) (f : labels u=labels v) : u=v := by
  cases u <;> cases v <;> simp only [sketch,Option.some.injEq,Prod.mk.injEq] at e
  · simpa [labels] using f
  · contradiction
  · contradiction
  obtain ⟨t,rfl,rfl,rfl,grades⟩ := e
  obtain ⟨rfl,hx⟩ := cutLists t f
  have a := route_unique m.1 k.1
  have b := packet_inj grades hx
  rw [a,b]

theorem schema_unique {P Q : Menu} {ds : List (Fin 4)} {us vs : List (Record H)}
    (m : schema P r q z s ds A us) (k : schema Q r q z s ds A vs)
    (e : us.map sketch=vs.map sketch)
    (f : (stamps s r ds us).map Prod.snd=(stamps s r ds vs).map Prod.snd) :
    us=vs := by
  induction ds generalizing us vs A with
  | nil => cases us <;> cases vs <;> simp_all [schema]
  | cons d ds ih =>
    cases us with
    | nil => exact False.elim m
    | cons u us =>
      cases vs with
      | nil => exact False.elim k
      | cons v vs =>
        simp only [List.map_cons,List.cons.injEq] at e
        simp only [stamps,List.map_append,record_labels] at f
        obtain ⟨h,l⟩ := cutLists (by rw [←sketch_size,←sketch_size,e.1]) f
        have w := record_unique m.1 k.1 e.1 h
        subst v
        exact congrArg (List.cons u) (ih m.2 k.2 e.2 l)
#print axioms schema_unique
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid

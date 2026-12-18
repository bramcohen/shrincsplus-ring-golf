import Uniform2754ChainPrefixProofOpenHits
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
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass
variable {S : Finset Spot}

variable {X : Type} [DecidableEq X]


variable {S : Finset Spot} {f : FrameOf} {t : ℕ} {g : ℤ}

theorem separateOwners (D : Finset (Fin n)) (b : Bucket n)
    (u : Finset Spot) (sub : u ⊆ S) (paid : licensed f (Event.tapes k b) t g u) :
    ∃ O ⊆ D, ∃ V ⊆ S, u.card ≤ O.card + V.card ∧
      (∀ i∈O, anyHit f t g S k (b i)) ∧
      restricted f (Event.tapes k b) t g (univ \ D) V := by
  obtain ⟨a,ha⟩ := paid
  let old := univ.filter (fun z : ↥u => a z ∈ D)
  let fresh := univ.filter (fun z : ↥u => a z ∉ D)
  let out := fresh.image Subtype.val
  have inv (z : ↥out) : z.val ∈ u := by
    obtain ⟨q,_,e⟩ := mem_image.mp z.property
    rw [←e]
    exact q.property
  let link : ↥out ↪ ↥u := ⟨fun z => ⟨z.val,inv z⟩,
    fun x y e => Subtype.ext (congrArg (fun q : ↥u => q.val) e)⟩
  refine ⟨old.map a,?_,out,?_,?_,?_,link.trans a,?_⟩
  · intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hi
    exact (mem_filter.mp hz).2
  · intro v hv
    obtain ⟨z,_,rfl⟩ := mem_image.mp hv
    exact sub z.property
  · unfold out
    rw [card_map,card_image_of_injective _ Subtype.val_injective]
    have eq : old.card + fresh.card = u.card := by
      simpa [old,fresh] using (card_filter_add_card_filter_not (s:=univ) (fun z : ↥u => a z ∈ D))
    exact eq.ge
  · intro i hi
    obtain ⟨z,_,rfl⟩ := mem_map.mp hi
    exact ⟨z.val,sub z.property,ha z⟩
  intro z
  refine ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,ha (link z)⟩
  obtain ⟨q,hq,eq⟩ := mem_image.mp z.property
  have h : link z = q := Subtype.ext eq.symm
  change a (link z) ∉ D
  rw [h]
  exact (mem_filter.mp hq).2

theorem restrictSmaller {F : Finset (Fin n)} {u v : Finset Spot} {p : Tapes (Fin n)}
    (e : restricted f p t g F u) (h : v ⊆ u) : restricted f p t g F v := by
  obtain ⟨a,w⟩ := e
  let link : ↥v ↪ ↥u := ⟨fun z => ⟨z.val,h z.property⟩,
    fun _ _ eq => Subtype.ext (congrArg (fun z : ↥u => z.val) eq)⟩
  exact ⟨link.trans a,fun z => w (link z)⟩
#print axioms separateOwners
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

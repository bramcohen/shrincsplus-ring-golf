import Uniform2754HighSourceFirstCost
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
variable {n : ℕ}

def names (xs : List (Cover.Mark (Fin n))) := (xs.map Cover.Mark.key).reverse.dedup.reverse
def links (xs : List (Cover.Mark (Fin n))) :=
  (xs.map Cover.Mark.key).map (fun a => (names xs).idxOf a)

theorem nameMembership (xs : List (Cover.Mark (Fin n))) (a : Fin n) :
    a ∈ names xs ↔ a ∈ owners xs := by simp [names,owners]

theorem nameLength (xs : List (Cover.Mark (Fin n))) :
    (owners xs).card = (names xs).length := by
  have eq : (names xs).toFinset=owners xs := by ext a;exact List.mem_toFinset.trans (nameMembership xs a)
  rw [←eq]
  exact List.toFinset_card_of_nodup (by simp [names,List.nodup_dedup])

theorem nameKeys (xs : List (Cover.Mark (Fin n))) {j : ℕ} (count : (owners xs).card=j) :
    ∃ σ : Equiv.Perm (Fin j), keys (owners xs) σ=names xs :=
  encodeKeys (names xs) (owners xs) (count.symm.trans (nameLength xs)) (nameMembership xs)
    (nameLength xs)

theorem decodeLinks (xs : List (Cover.Mark (Fin n))) :
    (links xs).map (fun i => (names xs)[i]?) = (xs.map Cover.Mark.key).map some := by
  rw [links,List.map_map]
  apply List.map_congr_left
  intro a h
  exact List.getElem?_idxOf (by simp [names,h])

theorem recover {xs ys : List (Cover.Mark (Fin n))}
    (g : xs.map Cover.forget=ys.map Cover.forget)
    (p : links xs=links ys) (labels : names xs=names ys) : xs=ys := by
  apply uniqueMarks g
  apply List.map_injective_iff.mpr (show Function.Injective (@some (Fin n)) from fun _ _ e => Option.some.inj e)
  rw [←decodeLinks,←decodeLinks,p,labels]

def extraBits (xs : List (Cover.Mark (Fin n))) :=
  ∑ a ∈ repeatedSet xs, (10-(heads xs a).i)

theorem bitsLimit {xs : List (Cover.Mark (Fin n))} {t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)}
    (e : Cover.Complete f p t h xs) (hh : h≤11) : extraBits xs ≤20 := by
  have u := returnCount e hh
  unfold extraBits
  refine le_trans (sum_le_sum (fun a (_ : a ∈ repeatedSet xs) => Nat.sub_le 10 (heads xs a).i)) ?_
  rw [sum_const,smul_eq_mul]
  omega

theorem bitsPrice (xs : List (Cover.Mark (Fin n))) :
    returnPrice xs=(1/2:ℚ)^extraBits xs := by
  rw [returnPrice,extraBits,←prod_pow_eq_pow_sum,repeatedSet,prod_filter]
  simp only [div_pow,one_pow]
#print axioms recover
#print axioms bitsPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

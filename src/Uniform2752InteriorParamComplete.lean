import Uniform2752InteriorParamSplit
import Uniform2752InteriorBandPolyCover

/-! The final resolution pass never drops a term of the tariff split. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.TariffKeys
open Uniform2752InteriorBandTariff Loop
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

def retain (x : Term) (acc : Terms × Option ℕ) : Terms × Option ℕ :=
  match acc.2 with
  | some k => if k = ticketKey x then (x :: acc.1.drop 1,some (ticketKey x))
      else (x :: acc.1,some (ticketKey x))
  | none => (x :: acc.1,some (ticketKey x))

theorem retainAll (xs : Terms) (ok : (xs.map ticketKey).Nodup) :
    xs.foldr retain ([],none) = (xs,(xs.map ticketKey).head?) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at ok
    rw [List.foldr_cons,ih ok.2]
    cases xs with
    | nil => rfl
    | cons y ys =>
      have ne : ticketKey y ≠ ticketKey x :=
        fun e => ok.1 (List.mem_cons.mpr (.inl e.symm))
      simp [retain,ne]

theorem sameLength (T : Terms) (ok : (T.map ticketKey).Nodup) :
    (resolve T).length = T.length := by
  let cmp := fun x y => decide (ticketKey x ≤ ticketKey y)
  let sorted := msort cmp 20 T
  have perm : sorted.Perm T := sort_perm cmp 20 T
  have nd := (perm.map ticketKey).nodup_iff.mpr ok
  change (sorted.foldr retain ([],none)).1.length = T.length
  rw [retainAll sorted nd]
  exact perm.length_eq

theorem completeEverywhere (K : Consts) (q left : ℕ) : Words.complete K q left = true :=
  beq_iff_eq.mpr (sameLength _ (allKeys K q left))

#print axioms retainAll
#print axioms sameLength
#print axioms completeEverywhere
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.TariffKeys

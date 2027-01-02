import Uniform2752InteriorBandSieveExtraGroup

/-! Partition complete keys while retaining repeated profiles at each leaf. -/
namespace Uniform2752FrontBuckets
open Uniform2752InteriorBandSieveGroup Uniform2752InteriorBandSieveExtraGroup
open Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveUpperRef
set_option autoImplicit false

variable {α β : Type} [BEq α] [LawfulBEq α]

def bucketSum (E : List (α × β)) (G : α → List β → Nat) : Nat :=
  ((keysOf E).map fun k => G k ((E.filter fun e => e.1 == k).map Prod.snd)).sum

def splitSum (p : Nat → α → Bool) (G : α → List β → Nat) :
    Nat → List (α × β) → Nat
  | 0, E => bucketSum E G
  | _+1, [] => 0
  | n+1, e :: es =>
      splitSum p G n ((e :: es).filter fun x => p n x.1) +
      splitSum p G n ((e :: es).filter fun x => !(p n x.1))

theorem retain (p : α → Bool) (k : α) (hk : p k = true) (E : List (α × β)) :
    (E.filter fun x => p x.1).filter (fun x => x.1 == k) =
      E.filter (fun x => x.1 == k) := by
  induction E with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.1 = k
    · simp [List.filter_cons, h, hk, ih]
    · cases hp : p e.1 <;> simp [List.filter_cons, hp, h, ih]

theorem bucket_filter (p : α → Bool) (G : α → List β → Nat) (E : List (α × β)) :
    bucketSum (E.filter fun e => p e.1) G =
      (((keysOf E).filter p).map fun k => G k ((E.filter fun e => e.1 == k).map Prod.snd)).sum := by
  have hm : ∀ k, k ∈ keysOf (E.filter fun e => p e.1) ↔ k ∈ (keysOf E).filter p := by
    intro k
    simp only [keysOf, mem_dedup, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨e, ⟨he, hp⟩, rfl⟩
      exact ⟨⟨e, he, rfl⟩, hp⟩
    · rintro ⟨⟨e, he, rfl⟩, hp⟩
      exact ⟨e, ⟨he, hp⟩, rfl⟩
  unfold bucketSum
  have keys_nodup (entries : List (α × β)) : (keysOf entries).Nodup := by
    unfold keysOf
    exact nodup_dedup _
  rw [sum_nodup_eq _ _ _ (keys_nodup _) (nodup_filter p _ (keys_nodup E)) hm]
  refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
  rw [retain p k (List.mem_filter.mp hk).2]

theorem partition_sum {δ : Type} (p : δ → Bool) (f : δ → Nat) (l : List δ) :
    ((l.filter p).map f).sum + ((l.filter fun x => !p x).map f).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p a <;> simp <;> omega

theorem splitSum_eq (p : Nat → α → Bool) (G : α → List β → Nat)
    (n : Nat) (E : List (α × β)) : splitSum p G n E = bucketSum E G := by
  induction n generalizing E with
  | zero => rfl
  | succ n ih =>
    cases E with
    | nil => rfl
    | cons e es =>
      rw [splitSum, ih, ih, bucket_filter (p n), bucket_filter (fun k => !p n k)]
      exact partition_sum (p n) _ _

theorem extra_buckets (p : Nat → BinKey → Bool) (n q r : Nat)
    (caps : List Nat) (i h col : Nat) :
    extraRef q r caps i h col =
      splitSum p (G q r caps i h) n (entriesAt col) := by
  rw [extra_split, splitSum_eq, bucketSum]
  refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
  exact G_congr q r caps i h k _ _ (fun x => mem_dedup x _)

#print axioms retain
#print axioms bucket_filter
#print axioms partition_sum
#print axioms splitSum_eq
#print axioms extra_buckets

end Uniform2752FrontBuckets

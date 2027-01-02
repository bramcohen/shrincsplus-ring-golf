import Uniform2752InteriorBandEmission
import Uniform2752InteriorBandPolyCover
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.TariffKeys
section
open Uniform2752InteriorBandTariff Uniform2752InteriorBandValue Loop
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

def number (xs : List ℕ) := keyOf (xs.map code)
def ticketKey (t : Term) := number t.1

def Below (T : Terms) (b : ℕ) :=
  (T.map ticketKey).Nodup ∧ ∀ v ∈ T.map ticketKey, v < b

theorem smallKeys : ∀ d : Fin 5, ((small d.val).map ticketKey).Nodup ∧
    ((small d.val).map ticketKey).all (· < 15625) = true := by decide +kernel

theorem Below.mono {T : Terms} {a b : ℕ} (ok : Below T a) (le : a ≤ b) : Below T b :=
  ⟨ok.1,fun v hv => (ok.2 v hv).trans_le le⟩

theorem Below.insert {T : Terms} {ks : List ℕ} {b : ℕ} (ok : Below T (number ks))
    (lt : number ks < b) (v : ℕ) : Below (tset T ks v) b := by
  change ((number ks :: T.map ticketKey).Nodup ∧ ∀ z ∈ number ks :: T.map ticketKey, z < b)
  refine ⟨List.nodup_cons.mpr ⟨fun h => (lt_irrefl _ (ok.2 _ h)),ok.1⟩,?_⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl|mem
  · exact lt
  · exact (ok.2 _ mem).trans lt

theorem foldNumber (xs : List ℕ) (b : ℕ) :
    xs.foldl (fun s c => s + 5^c) b = b + keyOf xs := by
  induction xs generalizing b with
  | nil => exact (Nat.add_zero b).symm
  | cons x xs ih =>
    unfold keyOf
    rw [List.foldl_cons,List.foldl_cons,ih,ih (0+5^x),zero_add,add_assoc]

theorem addNumber (xs ys : List ℕ) : number (xs ++ ys) = number xs + number ys := by
  unfold number keyOf
  rw [List.map_append,List.foldl_append,foldNumber]
  <;> rfl

theorem foldKeys (xs T : Terms) (f : Term → Term) :
    (xs.foldl (fun acc x => f x :: acc) T).map ticketKey =
      (xs.map (ticketKey ∘ f)).reverse ++ T.map ticketKey := by
  induction xs generalizing T with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih,List.map_cons,List.reverse_cons,List.append_assoc]
    <;> rfl

theorem leafKeys (K : Consts) (q : ℕ) (T : Terms) (ks : List ℕ) (left : ℕ)
    (ok : Below T (number ks)) :
    Below (leaf K q T ks left) (number ks + 15625) := by
  let d := choose K q left (ks.foldl max 0) (4-ks.length)
  have hd : d < 5 := Nat.lt_succ_of_le ((degree K q left (ks.foldl max 0) (4-ks.length)).trans (Nat.sub_le _ _))
  let f : Term → Term := fun x => (x.1 ++ ks, min K.weight (cdiv (x.2*K.weight) (left^d)))
  let shift := fun i => i + number ks
  have eq : ticketKey ∘ f = shift ∘ ticketKey := by
    funext x
    exact addNumber x.1 ks
  have inj : Function.Injective shift := fun _ _ e => Nat.add_right_cancel e
  obtain ⟨nd,cap⟩ := smallKeys ⟨d,hd⟩
  let prefixKeys := (((small d).map ticketKey).map shift).reverse
  have bounds (v : ℕ) (hv : v ∈ prefixKeys) : number ks ≤ v ∧ v < number ks + 15625 := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
    have lt : x < 15625 := of_decide_eq_true (List.all_eq_true.mp cap x hx)
    unfold shift
    omega
  have keys : (leaf K q T ks left).map ticketKey = prefixKeys ++ T.map ticketKey := by
    change ((small d).foldl (fun acc x => f x :: acc) T).map ticketKey = _
    rw [foldKeys,eq,← List.map_map]
    <;> rfl
  unfold Below
  rw [keys]
  refine ⟨List.nodup_append.mpr ⟨(nd.map inj).reverse,ok.1,?_⟩,?_⟩
  · intro x hx y hy e
    exact (not_lt_of_ge (bounds x hx).1) (e.symm ▸ ok.2 y hy)
  · intro x hx
    rcases List.mem_append.mp hx with mem|mem
    · exact (bounds x mem).2
    · exact (ok.2 x mem).trans (Nat.lt_add_of_pos_right (by decide))
end
section
open Uniform2752InteriorBandTariff
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

theorem copies (n w : ℕ) (ks : List ℕ) :
    number (List.replicate n w ++ ks) = number ks + n * 5^code w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    change number ([w] ++ (List.replicate n w ++ ks)) = _
    rw [addNumber,ih,Nat.succ_mul]
    have one : number [w] = 5^code w := by simp [number,keyOf]
    rw [one]
    omega

theorem branchRange (f : ℕ → Terms → Terms) (left w b s : ℕ) (T : Terms)
    (init : Below T b)
    (child : ∀ n A, Below A (b+n*s) → Below (f n A) (b+n*s+s)) (n : ℕ) :
    Below ((List.range n).foldl (Loop.step f left w) (T,false)).1 (b+n*s) := by
  induction n with
  | zero => simpa using init
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,Nat.succ_mul,
      ← Nat.add_assoc]
    rw [Loop.step]
    split
    · exact ih.mono (Nat.le_add_right _ _)
    · exact child n _ ih

def Stage (K : Consts) (q fuel w cap : ℕ) :=
  ∀ T ks left, Below T (number ks) →
    Below (Uniform2752InteriorBandTariff.split K q fuel T ks left w) (number ks + cap)

theorem lastStage (K : Consts) (q : ℕ) : Stage K q 1 32 15625 := by
  intro T ks left init
  rw [Uniform2752InteriorBandTariff.split]
  split
  · exact init.insert (Nat.lt_add_of_pos_right (by decide)) _
  · rw [if_pos (by decide : 32 < 64)]
    exact leafKeys K q T ks left init

theorem liftStage {K : Consts} {q fuel w : ℕ} (large : 64 ≤ w)
    (prev : Stage K q fuel (w/2) (5^code w)) :
    Stage K q (fuel+1) w (5 * 5^code w) := by
  intro T ks left init
  rw [Uniform2752InteriorBandTariff.split]
  split
  · exact init.insert (Nat.lt_add_of_pos_right (by positivity)) _
  rw [if_neg (not_lt.mpr large)]
  let f := fun n A => Uniform2752InteriorBandTariff.split K q fuel A
    (List.replicate n w ++ ks) (left-n*w) (w/2)
  have child (n : ℕ) (A : Terms) (h : Below A (number ks + n * 5^code w)) :
      Below (f n A) (number ks + n * 5^code w + 5^code w) := by
    rw [← copies] at h ⊢
    exact prev _ _ _ h
  exact (branchRange f left w (number ks) (5^code w) T init child
    (1 + min (W w) (4-ks.length))).mono
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)

theorem allKeys (K : Consts) (q left : ℕ) :
    ((Uniform2752InteriorBandTariff.split K q 3 [] [] left 128).map ticketKey).Nodup := by
  have middle : Stage K q 2 64 (5^code 128) :=
    liftStage (w := 64) (by decide) (lastStage K q)
  have root := liftStage (w := 128) (by decide) middle
  exact (root [] [] left (by simp [Below])).1
end
section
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
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.TariffKeys

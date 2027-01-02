import Uniform2752InteriorBandEmission

/-! Disjoint numerical key ranges for the actual tariff leaf. See InteriorSeeded2752. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.TariffKeys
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
    simp only [List.foldl_cons, ih, List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append, Function.comp_apply]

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
  refine ⟨List.nodup_append.mpr ⟨List.nodup_reverse.mpr (nd.map inj),ok.1,?_⟩,?_⟩
  · intro x hx y hy e
    exact (not_lt_of_ge (bounds x hx).1) (e.symm ▸ ok.2 y hy)
  · intro x hx
    rcases List.mem_append.mp hx with mem|mem
    · exact (bounds x mem).2
    · exact (ok.2 x mem).trans (Nat.lt_add_of_pos_right (by decide))

#print axioms smallKeys
#print axioms Below.mono
#print axioms Below.insert
#print axioms foldNumber
#print axioms addNumber
#print axioms foldKeys
#print axioms leafKeys
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.TariffKeys

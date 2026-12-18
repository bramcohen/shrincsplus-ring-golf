import Uniform2754ChainLateProofPrune
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
open Cover Finset Contacts
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {n : ℕ} {xs : List (Mark (Fin n))} {f : FrameOf} {p : Tapes (Fin n)} {t : ℕ}

def kept (m : ℕ) (ys : List (Mark (Fin n))) := (core ys).take (m-2)
def labels (m : ℕ) (g : List Tile) := (g.filter body).take (m-2)

theorem sameLabels (m : ℕ) (ys : List (Mark (Fin n))) :
    (kept m ys).map forget = labels m (ys.map forget) := by
  have eq : (core ys).map forget = (ys.map forget).filter body := by
    unfold core
    induction ys with
    | nil => rfl
    | cons a ys ih =>
      cases h : body (forget a) <;> simp [Function.comp,h,ih]
  unfold kept labels
  rw [List.map_take,eq]

theorem keptCode (e : Complete f p t 11 xs) (m : ℕ) (hm : xs.length=m) :
    owners (kept m xs) ∈ (univ : Finset (Fin n)).powersetCard (m-2) ∧
    ∃ σ : Equiv.Perm (Fin (m-2)), keys (owners (kept m xs)) σ=(kept m xs).map Mark.key := by
  have len : (kept m xs).length=m-2 := by
    rw [kept,List.length_take,min_eq_left (hm ▸ keepLength e)]
  have nd : ((kept m xs).map Mark.key).Nodup :=
    (keyList e).sublist ((List.take_sublist _ _).map _)
  have s : (owners (kept m xs)).card = m-2 := by
    rw [show owners (kept m xs) = ((kept m xs).map Mark.key).toFinset by ext a; simp [owners],List.toFinset_card_of_nodup nd,List.length_map,len]
  exact ⟨mem_powersetCard.mpr ⟨subset_univ _,s⟩,
    encodeKeys _ _ (by simp [len]) (fun a => by simp [owners]) (by simp [s,len])⟩

theorem member {a : Mark (Fin n)} {m : ℕ} (h : a ∈ kept m xs) : a ∈ xs :=
  (List.mem_filter.mp (List.mem_of_mem_take h)).1
#print axioms keptCode
#print axioms sameLabels
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount

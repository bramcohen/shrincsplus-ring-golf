import Uniform2754HighSourceRoles
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

variable (k : Fin 3) {n : ℕ} (x : Ticket) (i : ℕ)
theorem injectRoles {h : ℕ} (hh : h≤11) (b : Bucket n) (both : sides k x i b)
    (xs : List (Cover.Mark (Fin n))) (e : realization k x i h b xs)
    (short : xs.length≤11) :
    ∃ f : Fin (xs.map Cover.forget).length ↪ Fin n,
      fixedRole k x i (xs.map Cover.forget) f b := by
  let c : Fin (xs.map Cover.forget).length ≃ Fin xs.length := finCongr (List.length_map _)
  let f : Fin xs.length ↪ Fin n := ⟨_,Cover.distinct e hh short⟩
  refine ⟨c.toEmbedding.trans f,both,?_⟩
  intro j
  let z := xs.get (c j)
  have a : (xs.map Cover.forget).get j = Cover.forget z := by simp [List.get_eq_getElem,z,c]
  rw [a]
  exact (Cover.Band.Trail.after _ e _ (List.get_mem xs (c j))).1.2.2.2

def roleQuote (n : ℕ) (hi : i<44) (g : List Cover.Tile) :=
  if h : g.length≤n then
    (n.descFactorial g.length:ℚ) *
      priceBoxes (roleRule k x i g hi (Fin.castLEEmb h)).yes
  else 0

theorem roleCeiling (hi : i<44) (g : List Cover.Tile) :
    probability (fun b : Bucket n => ∃ f : Fin g.length ↪ Fin n, fixedRole k x i g f b) ≤
      roleQuote k x i n hi g := by
  unfold roleQuote
  split
  next h => exact assignmentCost k x i g hi (Fin.castLEEmb h)
  next h =>
    have empty (f : Fin g.length ↪ Fin n) : False :=
      h (by simpa using Fintype.card_le_of_injective f f.injective)
    have no (b : Bucket n) : ¬∃ f : Fin g.length ↪ Fin n, fixedRole k x i g f b :=
      fun ⟨f,_⟩ => empty f
    simp [probability,Masks.ind,no,avgConst]

theorem canonicalThree (hi : i<44) {h : ℕ} (hh : h≤11) (lo : 2≤h) :
    occurrenceCost (selectedThree i h hh) k n ≤ Load.unitCap k *
      avg (fun y => ∑ g ∈ Cover.triples.toFinset, roleQuote k y i n hi g) := by
  refine casesCost k n _ (fun _ => Cover.triples.toFinset)
    (fun y g b => ∃ f : Fin g.length ↪ Fin n, fixedRole k y i g f b)
    (fun y => roleQuote k y i n hi) ?_ (fun y g _ => roleCeiling k y i hi g)
  intro y b e
  have len := e.2
  rw [selected,dif_pos e.1] at len
  obtain ⟨w,_,_⟩ := (physicalShapes k n i h y b e.1 hh).choose_spec
  exact ⟨_,List.mem_toFinset.mpr (Cover.triple w hh lo len),
    injectRoles k y i hh b ⟨e.1.1.2, fun t _ u => e.1.1.1.1 t u,e.1.1.1.2⟩ _ w (by omega)⟩
#print axioms canonicalThree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

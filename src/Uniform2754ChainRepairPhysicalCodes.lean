import Uniform2754ChainRepairPhysicalKeys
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


namespace Forest.Physical
variable (k : Fin 3) {n : ℕ} (x : Ticket) (j : ℕ) (g : List Tile)
variable (r : Fin g.length → Fin g.length)

def constrained (v : ↥(imageOf r) ↪ Fin n) (b : Bucket n) :=
  HighSource.sides k x j b ∧ ∀ i,HighSource.occupied k x j (g.get i) (b (v (ref r i)))

theorem translate (v f : ↥(imageOf r) ↪ Fin n) :
    probability (constrained k x j g r v) ≤ probability (constrained k x j g r f) := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair f v f.injective v.injective
  have eq : probability (constrained k x j g r f) =
      probability (fun b => constrained k x j g r f (b ∘ σ)) := by
    unfold probability avg
    congr 1
    exact (Equiv.sum_comp (shiftBucket σ) (fun b => Masks.ind (constrained k x j g r f b))).symm
  rw [eq]
  apply probMono
  rintro b ⟨p,d⟩
  exact ⟨shiftSides k x j σ b p,fun i => by rw [Function.comp_apply,hσ];exact d i⟩

def codeRule (hi : j<44) (v : ↥(imageOf r) ↪ Fin n) : Rule (constrained k x j g r v) :=
  ((firstRule k n x j hi).both (suffixRule k n x j)).both
    ((Rule.every univ.toList (fun i b => HighSource.occupied k x j (g.get i) (b (v (ref r i))))
      (fun i => atLabel (v (ref r i)) (HighSource.occupied k x j (g.get i)))).applyIff (by simp))

def inject (u : (imageOf r).card ≤ n) : ↥(imageOf r) ↪ Fin n :=
  (imageOf r).equivFin.toEmbedding.trans (Fin.castLEEmb u)

def codeFee (n : ℕ) (hi : j<44) :=
  if h : (imageOf r).card ≤ n then
    (n.descFactorial (imageOf r).card : ℚ) * priceBoxes (codeRule k x j g r hi (inject g r h)).yes
  else 0

theorem fixedFee (n : ℕ) (hi : j<44) :
    probability (fun b : Bucket n => ∃ v,constrained k x j g r v b) ≤
      codeFee k x j g r n hi := by
  unfold codeFee
  split
  next h =>
    let f := inject g r h
    refine le_trans (bucketUnion _ univ (constrained k x j g r)
      (fun _ => probability (constrained k x j g r f)) (fun _ ⟨v,a⟩ => ⟨v,mem_univ _,a⟩)
      (fun v _ => translate k x j g r v f)) ?_
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_embedding_eq,
      Fintype.card_fin,Fintype.card_coe,(codeRule k x j g r hi f).pass.total]
  next h =>
    have none (v : ↥(imageOf r) ↪ Fin n) : False :=
      h (by simpa using Fintype.card_le_of_embedding v)
    have no (b : Bucket n) : ¬ ∃ v,constrained k x j g r v b := fun a => none a.choose
    simp [probability,Masks.ind,no,avgConst]

#print axioms fixedFee
end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut


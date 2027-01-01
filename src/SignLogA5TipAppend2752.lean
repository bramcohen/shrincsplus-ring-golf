import SignLogA5TipPrefix2752

/-! See SignLogA5TipAppend2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Append
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.OwnerTip
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

variable {s t u v : MachineState} {p lo hi : Word} {a b n k f : Nat} {im : Image}

open Alias29.U2752.Signer.Scan.Stores
open Alias29.U2752.Signer.OwnerMenu
open Cache (Slot Paired addrOf credit)
open Uniform2752.Digest (Place)
variable {q : Hash} {h : Owner.Height} {L M : Finset (Slot h)} {d : Place}
  {s' t' u' v' : MachineState}

theorem extendOld (row : Row L s t b) (sub : L ⊆ M) {m : Option ℕ}
    (x : Prior s s' b m) (y : Prior t t' b m) : Row M s' t' b := by
  refine ⟨y.low.trans (row.low.trans x.low.symm),y.high.trans (row.high.trans x.high.symm),
    y.label.trans (row.label.trans x.label.symm),by rw [y.flag,x.flag,row.flag],?_⟩
  intro j hj
  obtain ⟨z,hz,half,l,r⟩ := row.links j hj
  exact ⟨z,sub hz,half,(x.links j hj).trans l,(y.links j hj).trans r⟩

theorem linkAt (e : Entry s p f a n) (j : ℕ) (hj : j < 2) :
    (args s f a n).link j = w (a+32*n+4*j+16) := by
  have := e.room
  apply BitVec.eq_of_toNat_eq
  rw [e.valid.link_nat hj,small (by omega)]
  have dst : (args s f a n).dest.toNat = a+32*n := small (by omega)
  rw [dst]

theorem appendNew {z : Hash} (e : Entry s p f a n) (e' : Entry t p f a n)
    (out : Alias29.U2752.Signer.OwnerMenu.Result q s u s' p f a n) (out' : Alias29.U2752.Signer.OwnerMenu.Result z t v t' p f a n)
    (eq : reply z t v f a n = reply q s u f a n)
    (plans : plan z t v f a n = plan q s u f a n)
    (pair : Sides.ResultPairFor q z M s t u' v' p f a n) : Row M s' t' (a+32*n) := by
  have a₁ : (args s f a n).dest = w (a+32*n) := rfl
  have a₂ : (args t f a n).dest = w (a+32*n) := rfl
  have b₁ := out.root.first
  have b₂ := out'.root.first
  have h₁ := out.root.second
  have h₂ := out'.root.second
  rw [a₁] at b₁ h₁
  rw [a₂,eq] at b₂ h₂
  refine ⟨b₂.trans b₁.symm,?_,by rw [out.label,out'.label,eq],by rw [out.twin,out'.twin,plans],?_⟩
  · rw [show w (a+32*n+8) = w (a+32*n)+8 by unfold w; rw [BitVec.ofNat_add]; rfl]
    exact h₂.trans h₁.symm
  obtain ⟨x,xm,y,ym,hx,hy,x₁,x₂,y₁,y₂⟩ := pair.links
  intro j hj
  rw [← linkAt e j hj]
  have same : (args s f a n).link j = (args t f a n).link j := rfl
  rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
  · exact ⟨x,xm,hx,by rw [out.left,x₁],by rw [same,out'.left,x₂]⟩
  · exact ⟨y,ym,hy,by rw [out.right,y₁],by rw [same,out'.right,y₂]⟩

structure ExtendedFor (q z : Hash) (L : Finset (Slot h)) (s t s' t' : MachineState)
    (p : Word) (f a n : ℕ) : Prop where
  cache : Paired L s' t'
  rows : Rows L s' t' a (n+1)
  left : s'.pc = resumePC p
  right : t'.pc = resumePC p
  flag : t'.getReg .x26 = s'.getReg .x26
  history : ∃ u v, Alias29.U2752.Signer.OwnerMenu.Back q s u v p f a n ∧ Alias29.U2752.Signer.OwnerTip.Done v s' p f a n ∧
    Alias29.U2752.Signer.OwnerMenu.Result q s u s' p f a n
  calls : ∃ u v, Alias29.U2752.Signer.OwnerMenu.Result q s u s' p f a n ∧ Alias29.U2752.Signer.OwnerMenu.Result z t v t' p f a n ∧
    reply z t v f a n = reply q s u f a n ∧ plan z t v f a n = plan q s u f a n

abbrev Extended (q : Hash) := ExtendedFor (h := h) q q

theorem commitPair (e : Entry s p f a n) (e' : Entry t p f a n)
    (rows : Rows L s t a n) (sub : L ⊆ M)
    (pass : s.getReg .x7 = 0) (pass' : t.getReg .x7 = 0)
    (twins : t.getReg .x26 = s.getReg .x26)
    (pair : Sides.ResultPair q M s t u' v' p f a n) (d : Place) :
    ∃ x y m, good q Issue.ownerStop (.leaf d) u' x m ∧ good q Issue.ownerStop (.leaf d) v' y m ∧
      Extended q M s t x y p f a n ∧ m ≤ 7*n+9 := by
  obtain ⟨u,v,l,r,eq⟩ := pair.calls
  have same := samePlan rows eq
  obtain ⟨x,run,dx,X,xpc⟩ := resume (d := d) e l pass
  obtain ⟨y,run',dy,Y,ypc⟩ := resume (d := d) e' r pass'
  have len : cost v' a n = cost u' a n := by
    rw [cost,cost,l.lookup_eq e,r.lookup_eq e',same,exitCost,exitCost,
      l.saved .x7 (by decide),r.saved .x7 (by decide),pass,pass']
  rw [len] at run'
  refine ⟨x,y,_,run,run',⟨pair.cache.move (keep e l dx M) (keep e' r dy M),
    ?_,xpc,ypc,?_,⟨u,_,l,dx,X⟩,u,v,X,Y,eq,same⟩,cost_bound⟩
  · intro k hk
    by_cases lt : k < n
    · have old := prior e' r dy Y k lt
      rw [same] at old
      exact extendOld (rows k lt) sub (prior e l dx X k lt) old
    · rw [show k = n by omega]
      exact appendNew e e' X Y eq same pair
  · rw [Y.twins,X.twins,same]
    cases (plan q s u f a n).found with
    | none => exact twins
    | some _ => rfl

theorem run (q : Hash) (data : MenuData h s t) (cache : Paired L s t)
    (la : OfferAt d s) (lb : OfferAt d t) (e : Entry s p f a n) (e' : Entry t p f a n)
    (same : args t f a n = args s f a n) {o : Fin h.count}
    (owner : (args s f a n).owner.toNat = o.val)
    (rows : Rows L s t a n) (pass : s.getReg .x7 = 0) (pass' : t.getReg .x7 = 0)
    (twins : t.getReg .x26 = s.getReg .x26) :
    ∃ x y len M, good q Issue.ownerStop (.leaf d) s x len ∧ good q Issue.ownerStop (.leaf d) t y len ∧
      Extended q M s t x y p f a n ∧ L ⊆ M ∧ len + credit M ≤ 264 + 7*n + credit L := by
  obtain ⟨u,v,m,M,first,second,pair,sub,price⟩ := Sides.run q data cache la lb e e' same owner
  obtain ⟨x,y,k,l,r,out,bound⟩ := commitPair e e' rows sub pass pass' twins pair d
  exact ⟨x,y,m+k,M,goodTrans _ _ _ _ _ _ _ _ first l,goodTrans _ _ _ _ _ _ _ _ second r,
    out,sub,by omega⟩

#print axioms extendOld
#print axioms linkAt
#print axioms appendNew
#print axioms commitPair
#print axioms run
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Append

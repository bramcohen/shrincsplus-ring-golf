import ReaderOwnerRootAt2752
import ReaderOwnerSides2752
import SignLogA5MenuPair2752

/-! See ReaderOwnerCache2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Sides
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Alias29.U2752.Signer.Scan.Stores.Cached (Args Valid ptr Side WalkRegs)
open Uniform2752.Digest (Place)
open Issue (ownerStop)
open Cache (Slot Paired Hot addrOf halfSlot halfAddr credit)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000

variable {h : Height} {L : Finset (Slot h)} {s t u v : MachineState} {g : Args} {p : Place}
  {o : Fin h.count} {i : Fin 2} {k : Fin 25}

variable {tip : Word} {f a n : ℕ}

private theorem spillCopy (x : Probe.Spill s t) : KeptCopy s t :=
  ⟨fun z hz => x z (by omega),fun z _ _ => x z (.inr (by omega))⟩

def RootAnswers (q z : Hash) (p : Place) :=
  ∀ {s : MachineState}, OfferAt p s → ∀ (g : Cached.Args) (l r : Word),
    z (Cached.query s g l r) = q (Cached.query s g l r)

def Joint (q oracle : Hash) (p : Place) (L M : Finset (Cache.Slot h)) (s t u v : MachineState)
    (tip : Word) (f a n : ℕ) :=
  ∃ z w, Alias29.U2752.Signer.OwnerMenu.Back q s z u tip f a n ∧ Alias29.U2752.Signer.OwnerMenu.Back oracle t w v tip f a n ∧
    Alias29.U2752.Signer.OwnerMenu.reply oracle t w f a n = Alias29.U2752.Signer.OwnerMenu.reply q s z f a n ∧
    Cache.Growth q p L M s z ∧ Cache.RootQuery M s z u f a n ∧
    ∀ x ∈ M, Cache.Unchanged z u x

theorem runBorn (q : Hash) {oracle : Hash}
    (data : ProbeReads q oracle p (Alias29.U2752.Signer.OwnerMenu.args s f a n) o L s t)
    (answers : RootAnswers q oracle p) (cache : Paired L s t)
    (la : OfferAt p s) (lb : OfferAt p t) (e : Alias29.U2752.Signer.OwnerMenu.Entry s tip f a n)
    (e' : Alias29.U2752.Signer.OwnerMenu.Entry t tip f a n)
    (same : Alias29.U2752.Signer.OwnerMenu.args t f a n = Alias29.U2752.Signer.OwnerMenu.args s f a n)
    (owner : (Alias29.U2752.Signer.OwnerMenu.args s f a n).owner.toNat = o.val) :
    ∃ u v len M, good q ownerStop (.leaf p) s u len ∧ good oracle ownerStop (.leaf p) t v len ∧
      ResultPairFor q oracle M s t u v tip f a n ∧ Joint q oracle p L M s t u v tip f a n ∧ L ⊆ M ∧ len + credit M ≤ 255 + credit L := by
  obtain ⟨a₀,start,A⟩ := Probe.setup e
  obtain ⟨b₀,start',B⟩ := Probe.setup e'
  have first := quiet q p start (by rw [A.pc]; decide)
  have second := quiet oracle p start' (by rw [B.pc]; decide)
  have ac := spillCopy A.spill
  have bc := spillCopy B.spill
  have pair := cache.move
    (Cache.Keep.region L (t := a₀) (fun z lo _ => A.spill z (.inr (by omega))))
    (Cache.Keep.region L (t := b₀) (fun z lo _ => B.spill z (.inr (by omega))))
  have side := B.side
  rw [same] at side
  have g0 : Cache.Growth q p L L s a₀ := Cache.Growth.stay ac
    (Cache.Keep.region L (t := a₀) (fun z lo _ => A.spill z (.inr (by omega)))).body
  have size := bounds ac e.valid (e.table.bounds e.valid e.degree)
  obtain ⟨l,r,m,M,left,right,post,g1,sub,cost,k,j,x,hx,y,hy,ex,ey,dx,dy,hl,hr,U,V⟩ :=
    bothBorn q e.valid owner (data.move ac bc g0) pair size (la.move ac.inputs) (lb.move bc.inputs)
      A.pc B.pc A.side side
  have leftPos := (la.move ac.inputs).move U.copy.inputs
  have rightPos := (lb.move bc.inputs).move V.copy.inputs
  have req := common leftPos rightPos post hx hy (Alias29.U2752.Signer.OwnerMenu.args s f a n)
  rw [← same] at V
  obtain ⟨u,one,X⟩ := root q e.valid leftPos U.pc U.ready hl hr U.left U.right (exit e A U)
  obtain ⟨v,two,Y⟩ := root oracle e'.valid rightPos V.pc V.ready hl hr V.left V.right (exit e' B V)
  obtain ⟨x₁,y₁⟩ := selectors e A U
  obtain ⟨x₂,y₂⟩ := selectors e' B V
  have eq : Alias29.U2752.Signer.OwnerMenu.reply oracle t r f a n = Alias29.U2752.Signer.OwnerMenu.reply q s l f a n := by
    unfold Alias29.U2752.Signer.OwnerMenu.reply Alias29.U2752.Signer.Scan.Stores.Menu.rootRequest
    rw [x₁,y₁,x₂,y₂,same,req]
    exact answers leftPos _ _ _
  have kept := (X.keep e.valid M).body
  have rootRead : Cache.RootQuery M s l u f a n := by
    refine ⟨(U.copy.inputs 4320 (by decide)).trans (ac.inputs 4320 (by decide)),?_⟩
    intro i
    subst x
    subst y
    have casesTwo : i = 0 ∨ i = 1 := by omega
    rcases casesTwo with rfl|rfl
    · exact ⟨o,k,owner.symm,hx,x₁,(kept _ hx).root.symm⟩
    · exact ⟨o,j,owner.symm,hy,y₁,(kept _ hy).root.symm⟩
  refine ⟨u,v,29+m+50,M,goodTrans _ _ _ _ _ _ _ _ (goodTrans _ _ _ _ _ _ _ _ first.goodPath left) one.goodPath,
    goodTrans _ _ _ _ _ _ _ _ (goodTrans _ _ _ _ _ _ _ _ second.goodPath right) two.goodPath,
    ⟨post.move (X.keep e.valid M) (Y.keep e'.valid M),
      ⟨l,r,back e A U X,back e' B V Y,eq⟩,x,hx,y,hy,dx,dy,x₁,x₂,y₁,y₂⟩,
    ⟨l,r,back e A U X,back e' B V Y,eq,g0.trans g1,rootRead,kept⟩,sub,by omega⟩

#print axioms runBorn
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Sides

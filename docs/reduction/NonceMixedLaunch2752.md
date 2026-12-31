# Closing the synthetic seek induction

Use ReaderPhysicalSynthetic2752 and ReaderPhysicalTraversal2752.
The stronger target before projecting out the reached observation is

~~~lean
theorem mixedLaunch {x : Paid} {g : Hash} {a b b₀ d w y z : MachineState} {target : ℕ}
    (f : Front x d w target y z a b₀) (launch : Launch x d w) (rows : OrdinaryRows x a)
    (start : LocalSeek x.p target b)
    {input : ShrincsGolf.Input legacy2752.sizes .sign}
    (high : Stores.Menu.High (initialState legacy2752 .sign input) b)
    (same : vectorAt x.p (physicalZeros x.sk x.h x.p) x.h =
      vectorAt x.p (Ordered.canonical x.p) g)
    (agree : ∀ Q, Ordered.publicAt x.p Q → g Q = x.h Q) :
    AcrossBudget x g a b a b 666311421 666311421
~~~

Apply acrossInitial and acrossProgress. For AcrossMatch use
publicJoin and the case split on j. At least four uses acrossDeep.
The remaining indices are two or three. With K the incoming rank
minus forty, take R = K - 2613 + 40*slots s. The rank floor
covers the subtraction and the four units required at rejection.
Use acrossIndexed with this allowance.

On acceptance pop the waiting frame and use the two updates in
returnTo and supplied. The parent is one. Retain the left origin
by Origins.indexed with the pending, terminal and linked witnesses.
IndexedRow.root gives the two root inputs. Apply rootPair with
the two hashes for the ordinary fifteen steps, moving D by off.
Take the common bucket and its evidence. AcrossBucket applies to
the moved origins. The empty continuation combines the root updates
by rootTrans, then uses RootExit.seek with the given D to return
to the original strong induction. The rank is unchanged by this
root update. By chargeIndexed the new root rank plus 33 is at
most K minus 2613, hence the recursive call is strictly below
the original B. The 33 covers both entry and bucket overhead.
The slot count is preserved at entry and at acceptance. Thus
the resulting budget fits R plus each side's own credit.

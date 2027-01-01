# Callback budget arithmetic (R.5.4.3.3.7)

For TrackOffer the same two arithmetic facts account for both callbacks.
If i ≤ 12265 ≤ c and k ≤ L then i+k ≤ L+c by commuting the sum on the
left and adding the bounds. On a miss use 4 ≤ 84845 ≤ L. On a hit use
84845 ≤ L directly. For a resumed callback, i+d ≤ c gives
i+(L+d) ≤ L+c by commuting the first two summands and adding L on the
left. The strict decrease in slots is exactly Nat.lt_of_succ_le applied
to the slot decrement equality as a weak bound. No constants change.

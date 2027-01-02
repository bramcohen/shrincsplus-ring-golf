# The failed top branch and the common key test

In sign_full keep the zero flag for a none result. In the proof
using sign_terminal and liveCall.finish, substitute none in out.flag.
The simulation still ends at returnedPC, so silentSim and
restrictedTrace apply. Prepend beforeTipList. If root evaluates to
none, fullPass returns none because the last map preserves some.
The result PC is therefore 0x1010 with x10 zero. The list before
that point equals the calls of root by exactly the bind and map
calculation in installed_top_list.

A key query on the signer trace would recur from tailEntry.
Pass through enter_quiet and this prefix, whose list excludes all
keys by top_safe. With x10 zero the branch falls through to 0x1014
and the unconditional jump goes to 0x136c, as in LogCap.top_exit.
Apply no_reject after those two ordinary steps. This excludes keys
on failure. On success apply signer_no_key.

For an internal key call apply signer_only to erase the top
alternative and the preceding exclusion to erase the signer
alternative. Thus internalKey is impossible. Retain the three
stage arguments of key_partition, replacing exteriorL and the
final mixed order step with inverseL and inverse_key. The canonical
merge is unchanged and the two canonical repeat addresses agree
by inverse_keys. Therefore an observed matching key triple gives
the selected pair or three strictly ordered exterior reads on
the same event as selected_order.

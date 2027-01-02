# Stored root-child payloads identify their ranks

At a root child (frame 2 or 3), reconstruct the stored payload as
`lo.toNat + 2^64 * hi.toNat`. For a newly accepted pair reply `v`, its
low 120 bits are exactly `v.toNat % 2^120`. The low limb contains the
bottom 64 bits and `TopHash.high` adds the radix-131 digit above the low
56 bits in the high limb. In particular the tag stored with the pair is
a function of the two stored limbs: reduce the reconstructed low 120
bits modulo the root modulus. Both records which have the same two
limbs must therefore have the same tag.

Maintain that every occupied root-child slot has this tag and that
limb pairs are injective in each root-child prefix. Both properties
hold on the empty heap. The only transition that adds a record at these
frames is the accepted low match. It uses the root modulus since the
active index is 2 or 3. The append changes at most the link of one old
record and writes the new pair record. New-versus-old payload equality
would give equality of their tags, contradicting the `Fresh` test on
that old slot. All other phases keep these two record lists. A declined
judge callback resumes with the same logical heap.

Each of these transitions also preserves every old rank with its old
payload. Thus equality of payloads at an earlier and a later root hit
identifies the earlier and later ranks: transport the old slot into the
later prefix, then use injectivity there. This comparison does not require
any condition on payloads in deeper frames.

The one-block offer packet stores its two ordered child payloads in words
2 through 5. Equal offer queries give four word equalities by unpacking.
The exact slot identities at the two hits and the physical `Realizes`
relations turn those word equalities into two rank equalities. The strict
root progress argument rules out that common ordered rank pair at distinct
offers in the same continuation.

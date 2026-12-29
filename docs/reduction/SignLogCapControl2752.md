# Owner control at a bucket boundary

Keep the frame pointer, callback state and link, table, decoded coordinates,
carry, remaining positive count and clear twin register. On reload only
the current entry and the partner list need new validity proofs. At an
empty bucket the only modified memory word is the packed index and cursor.
The next control uses the final callback count, so this argument does
not assert that slots survive an actual callback unchanged.

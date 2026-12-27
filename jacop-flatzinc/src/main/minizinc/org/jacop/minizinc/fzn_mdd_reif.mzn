include "fzn_mdd_nondet_reif.mzn";

%-----------------------------------------------------------------------------%
% Reified mdd: fzn_mdd posts jacop_mdd on array1d(x), so level i reads the i-th
% variable of x whatever its index set. The standard predicate reads x[i] in
% the index set of x: b <-> mdd(array1d(0..0, [x]), 1, [1], 1, [1], [{1}], [0])
% gave b = false for every x while the constraint holds for x = 1. A
% deterministic diagram is a nondeterministic one, so the reified
% mdd_nondet of this library, which numbers x from 1, is used.
%-----------------------------------------------------------------------------%
predicate fzn_mdd_reif(array[int] of var int: x, int: N, array[int] of int: level,
                       int: E, array[int] of int: from,
                       array[int] of set of int: label, array[int] of int: to,
                       var bool: b) =
    fzn_mdd_nondet_reif(x, N, level, E, from, label, to, b);

%-----------------------------------------------------------------------------%
% Reified global_cardinality: b holds iff counts[i] variables of x take the
% value cover[i] for every i. The standard predicate adds the implied condition
% length(x) >= sum(counts), which is false when a value is repeated in cover
% (x = [0], cover = [0, 0], counts = [1, 1]), where JaCoP's positive constraint
% counts the value once.
%-----------------------------------------------------------------------------%
include "count.mzn";

predicate fzn_global_cardinality_reif(array[int] of var int: x,
                                      array[int] of int: cover,
                                      array[int] of var int: counts,
                                      var bool: b) =
    b <-> forall (i in index_set(cover)) (count(x, cover[i], counts[i]));

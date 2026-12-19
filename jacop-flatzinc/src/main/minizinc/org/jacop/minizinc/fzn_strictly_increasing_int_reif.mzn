%-----------------------------------------------------------------------------%
% Reified: b holds iff the array 'x' is in strictly increasing order.
% fzn_strictly_increasing_int is a JaCoP built-in, so a reified use takes this predicate; the
% standard one takes min(index_set(x)), which is undefined (false) for an empty
% array, while an empty array is in order.
%-----------------------------------------------------------------------------%
predicate fzn_strictly_increasing_int_reif(array[int] of var int: x, var bool: b) =
    b <-> forall (i in index_set(x) where i > min(index_set(x))) (x[i - 1] < x[i]);

%-----------------------------------------------------------------------------%
% Reified: b holds iff the array 'x' is in increasing order.
% fzn_increasing_bool is a JaCoP built-in, so a reified use takes this predicate; the
% standard one takes min(index_set(x)), which is undefined (false) for an empty
% array, while an empty array is in order.
%-----------------------------------------------------------------------------%
predicate fzn_increasing_bool_reif(array[int] of var bool: x, var bool: b) =
    b <-> forall (i in index_set(x) where i > min(index_set(x))) (x[i - 1] <= x[i]);

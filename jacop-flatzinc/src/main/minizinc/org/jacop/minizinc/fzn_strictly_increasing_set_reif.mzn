%-----------------------------------------------------------------------------%
% Reified: b holds iff the array 'x' is in strictly increasing order. The standard predicate
% takes min(index_set(x)), which is undefined (false) for an empty array,
% while an empty array is in order.
%-----------------------------------------------------------------------------%
predicate fzn_strictly_increasing_set_reif(array[int] of var set of int: x, var bool: b) =
    b <-> forall (i in index_set(x) where i > min(index_set(x))) (x[i - 1] < x[i]);
